//! Second red-team pass (targeted tests). Run:
//!   RT2=1 MAINNET_ELF=../farm/tests/fixtures/mainnet cargo run --release --offline
//! Every line printed is "ok"/"FAIL" of an assertion that states an observed FACT (not that the design is right).
//! Lines beginning "RT2-FINDING" assert a behaviour reported as a finding.

use super::*;
use super::vaults::{contribute, contribute_from, lean_wallet, canonical, post_canonical_sol_ix, refund_contribution_ix,
    refund_contribution_lean_ix, contribute_sol_ix, real_market, load_fixture, LEAN};

pub fn st(c: &Chain, b: &Address) -> u8 { let d = c.data(b); if d.len() > 8 { d[8] } else { 0 } }
pub fn exists(c: &Chain, a: &Address) -> bool { c.svm.get_account(a).map(|x| x.lamports > 0).unwrap_or(false) }

// ---------------------------------------------------------------- Token-2022 instructions
pub fn tok_init3(acct: &Address, mint: &Address, owner: &Address) -> Instruction {
    let mut d = vec![18u8];
    d.extend_from_slice(owner.as_ref());
    Instruction { program_id: TOKEN_2022, accounts: vec![meta(*acct, false, true), meta(*mint, false, false)], data: d }
}
/// SetAuthority: ty 2 = AccountOwner, 3 = CloseAccount.
pub fn set_auth(acct: &Address, cur: &Address, ty: u8, new: Option<&Address>) -> Instruction {
    let mut d = vec![6u8, ty];
    match new { Some(k) => { d.push(1); d.extend_from_slice(k.as_ref()); } None => d.push(0) }
    Instruction { program_id: TOKEN_2022, accounts: vec![meta(*acct, false, true), meta(*cur, true, false)], data: d }
}
pub fn approve(src: &Address, delegate: &Address, owner: &Address, amount: u64) -> Instruction {
    let mut d = vec![4u8];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: TOKEN_2022, accounts: vec![meta(*src, false, true), meta(*delegate, false, false), meta(*owner, true, false)], data: d }
}
pub fn tok_close(account: &Address, dest: &Address, owner: &Address) -> Instruction {
    Instruction { program_id: TOKEN_2022, accounts: vec![meta(*account, false, true), meta(*dest, false, true), meta(*owner, true, false)], data: vec![9] }
}
pub fn tok_burn(account: &Address, mint: &Address, auth: &Address, amount: u64) -> Instruction {
    let mut d = vec![8u8];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: TOKEN_2022, accounts: vec![meta(*account, false, true), meta(*mint, false, true), meta(*auth, true, false)], data: d }
}
/// Reallocate (29) for the extension types given: account (w), payer (w,s), system, owner (s).
pub fn tok_realloc(acct: &Address, payer: &Address, owner: &Address, exts: &[u16]) -> Instruction {
    let mut d = vec![29u8];
    for e in exts { d.extend_from_slice(&e.to_le_bytes()); }
    Instruction { program_id: TOKEN_2022, accounts: vec![meta(*acct, false, true), meta(*payer, true, true), meta(SYSTEM, false, false), meta(*owner, true, false)], data: d }
}
/// tag 30 = MemoTransfer, 34 = CpiGuard; sub 0 = enable.
pub fn tok_ext_enable(tag: u8, acct: &Address, owner: &Address) -> Instruction {
    Instruction { program_id: TOKEN_2022, accounts: vec![meta(*acct, false, true), meta(*owner, true, false)], data: vec![tag, 0] }
}
/// A plain (non-associated) Token-2022 account of `mint` owned by `owner`: anyone can make one for any owner key.
pub fn raw_token(c: &mut Chain, mint: &Address, owner: &Address) -> Result<Address, String> {
    let kp = Keypair::new();
    let ixs = [c.create_account(&c.payer.pubkey(), &kp.pubkey(), 165, &TOKEN_2022), tok_init3(&kp.pubkey(), mint, owner)];
    c.send(&ixs, &[&kp]).map(|_| kp.pubkey())
}

// ---------------------------------------------------------------- scenarios
/// A $LEAN bounty on `m` (works with the real mint: balances are set in place), `reward` from the sponsor.
pub fn lean_bounty(c: &mut Chain, m: &Market, expiry: u64, reward: u64) -> Bounty {
    let sponsor = c.wallet();
    let s = sponsor.pubkey();
    let src = c.ata(&TOKEN_2022, &m.mint, &s);
    c.give(&src, reward);
    let bounty = Keypair::new();
    let (vault_auth, bump) = Address::find_program_address(&[b"vlt1", bounty.pubkey().as_ref()], &c.market);
    let vault = Chain::ata_address(&TOKEN_2022, &m.mint, &vault_auth);
    let mut ixs = vec![c.create_account(&s, &bounty.pubkey(), BOUNTY, &c.market), c.create_ata(&TOKEN_2022, &m.mint, &vault_auth),
        post_lean_ix(c, &s, &bounty.pubkey(), &m.config, expiry, &s, &vault, &vault_auth, bump)];
    if reward > 0 { ixs.push(c.transfer_checked(&TOKEN_2022, &src, &m.mint, &vault, &s, reward, 6)); }
    c.send(&ixs, &[&sponsor, &bounty]).expect("lean bounty");
    Bounty { key: bounty.pubkey(), sponsor, vault, vault_auth, bump, refund_to: src, refund_owner: s }
}
/// Submit with payee = `winner`, Award, and move past the veto window.
pub fn win(c: &mut Chain, m: &Market, b: &Bounty, winner: &Address) -> Result<(), String> {
    let prover = c.wallet();
    submit(c, b, &prover, winner)?;
    let idx = c.u32_at(&b.key, 12) - 1;
    award(c, m, b, winner, idx)?;
    c.set_now(c.now() + DELAY + 1);
    Ok(())
}
pub fn release_lean_to(c: &Chain, b: &Bounty, to: &Address, mint: &Address) -> Instruction { release_lean_ix(c, b, to, mint) }

// =================================================================================================
// ITEM 1: the $LEAN payee is a wallet key; Release pays any $LEAN account "owned by" it.
// =================================================================================================
fn item1(r: &mut Report, c: &mut Chain, m: &Market) {
    println!("\n---- item 1: $LEAN Release destination (mainnet Token-2022 ELF, mainnet $LEAN mint bytes) ----");
    let t = c.now();
    // --- 1a: the attacker-prepared account: attacker is close authority and (was) delegate, owner then set to the winner
    let b = lean_bounty(c, m, t + 30 * DAY, 5_000_000);
    let (alice, _aa) = lean_wallet(c, m, 3_000_000);
    let _ra = contribute(c, m, &b, &alice, None, 2_000_000).unwrap();
    let winner = c.wallet();
    let w = winner.pubkey();
    win(c, m, &b, &w).unwrap();
    let attacker = c.wallet();
    let a = attacker.pubkey();
    let trap = Keypair::new();
    let ixs = [c.create_account(&a, &trap.pubkey(), 165, &TOKEN_2022), tok_init3(&trap.pubkey(), &m.mint, &a),
        set_auth(&trap.pubkey(), &a, 3, Some(&a)),            // close authority = attacker
        approve(&trap.pubkey(), &a, &a, u64::MAX),            // delegate = attacker, unlimited
        set_auth(&trap.pubkey(), &a, 2, Some(&w))];           // owner := the winner
    let res = c.send(&ixs, &[&attacker, &trap]);
    r.ok("1a setup: attacker makes a token account, sets itself close authority and delegate, then hands the owner field to the winner", res);
    let trap = trap.pubkey();
    let d = c.data(&trap);
    let delegate_set = u32::from_le_bytes(d[72..76].try_into().unwrap()) != 0;
    let close_set = u32::from_le_bytes(d[129..133].try_into().unwrap()) != 0;
    r.check("1a FACT: after the owner change Token-2022 (mainnet ELF) has CLEARED the delegate", !delegate_set, format!("delegate option={}", delegate_set));
    r.check("1a FACT: after the owner change the attacker REMAINS close authority (not reset for a non-native account)", close_set && d[133..165] == *a.as_ref(), format!("close option={}", close_set));
    let res = c.send(&[release_lean_to(c, &b, &trap, &m.mint)], &[]);
    r.check("1a Release (sent by the attacker) pays the whole vault into the attacker-prepared account", res.is_ok() && c.balance(&trap) == 7_000_000, format!("{res:?} bal={}", c.balance(&trap)));
    // attacker tries to take it
    let a_ata = c.ata(&TOKEN_2022, &m.mint, &a);
    r.refused("1a attacker as (former) delegate: TransferChecked out is refused", c.send(&[c.transfer_checked(&TOKEN_2022, &trap, &m.mint, &a_ata, &a, 7_000_000, 6)], &[&attacker]), "");
    r.refused("1a attacker as close authority: CloseAccount of the non-empty account is refused", c.send(&[tok_close(&trap, &a, &a)], &[&attacker]), "");
    r.refused("1a attacker: Burn as delegate is refused", c.send(&[tok_burn(&trap, &m.mint, &a, 1)], &[&attacker]), "");
    r.refused("1a attacker: SetAuthority(owner) back to itself is refused", c.send(&[set_auth(&trap, &a, 2, Some(&a))], &[&attacker]), "");
    r.refused("1a attacker: Approve itself again is refused", c.send(&[approve(&trap, &a, &a, 1)], &[&attacker]), "");
    let w_ata = c.ata(&TOKEN_2022, &m.mint, &w);
    let res = c.send(&[c.transfer_checked(&TOKEN_2022, &trap, &m.mint, &w_ata, &w, 7_000_000, 6)], &[&winner]);
    r.check("1a the winner moves the prize out of the trap account with its own signature", res.is_ok() && c.balance(&w_ata) == 7_000_000, format!("{res:?}"));
    let before = c.lamports(&a);
    let res = c.send(&[tok_close(&trap, &a, &a)], &[&attacker]);
    r.check("1a afterwards the attacker closes the emptied account and gets back only the rent it paid itself", res.is_ok() && c.lamports(&a) > before, format!("{res:?}"));

    // --- 1b: destinations that must be refused, and none of them bricks
    let b = lean_bounty(c, m, c.now() + 30 * DAY, 5_000_000);
    let winner = c.wallet();
    let w = winner.pubkey();
    win(c, m, &b, &w).unwrap();
    let w_ata = c.ata(&TOKEN_2022, &m.mint, &w);
    // (i) memo-required account handed to the winner
    let memo = Keypair::new();
    let ixs = [c.create_account(&a, &memo.pubkey(), 165, &TOKEN_2022), tok_init3(&memo.pubkey(), &m.mint, &a),
        tok_realloc(&memo.pubkey(), &a, &a, &[8]), tok_ext_enable(30, &memo.pubkey(), &a), set_auth(&memo.pubkey(), &a, 2, Some(&w))];
    let res = c.send(&ixs, &[&attacker, &memo]);
    r.ok("1b setup: attacker makes a memo-required token account and hands the owner field to the winner", res);
    let memo = memo.pubkey();
    let snap = c.svm.clone();
    let res = c.send(&[release_lean_to(c, &b, &memo, &m.mint)], &[]);
    r.check("1b Release into the memo-required account fails (one transaction only)", res.is_err() && st(c, &b.key) == 2, format!("{res:?}"));
    // (ii) CPI-guarded account: the owner change is blocked, so the attacker cannot hand one over
    let guard = Keypair::new();
    let ixs = [c.create_account(&a, &guard.pubkey(), 165, &TOKEN_2022), tok_init3(&guard.pubkey(), &m.mint, &a),
        tok_realloc(&guard.pubkey(), &a, &a, &[11]), tok_ext_enable(34, &guard.pubkey(), &a), set_auth(&guard.pubkey(), &a, 2, Some(&w))];
    r.refused("1b attacker cannot hand over a CPI-guarded account (owner change blocked by Token-2022)", c.send(&ixs, &[&attacker, &guard]), "");
    // the winner's own CPI-guarded + memo-less account does take the payout
    let wg = Keypair::new();
    let ixs = [c.create_account(&w, &wg.pubkey(), 165, &TOKEN_2022), tok_init3(&wg.pubkey(), &m.mint, &w),
        tok_realloc(&wg.pubkey(), &w, &w, &[11]), tok_ext_enable(34, &wg.pubkey(), &w)];
    c.send(&ixs, &[&winner, &wg]).unwrap();
    {
        let s2 = c.svm.clone();
        let res = c.send(&[release_lean_to(c, &b, &wg.pubkey(), &m.mint)], &[]);
        r.check("1b Release into the winner's own CPI-guarded account succeeds", res.is_ok() && c.balance(&wg.pubkey()) == 5_000_000, format!("{res:?}"));
        c.svm = s2;
    }
    // (iii) non-token accounts, wrong program, wrong mint, the vault, the mint, uninitialized, another owner
    let other_owner = c.ata(&TOKEN_2022, &m.mint, &a);
    let sys_acct = { let k = Address::new_unique(); c.fund(&k, SOL); k };
    // a legacy-Token-program account with identical bytes (mint bytes = $LEAN, owner = winner, initialized)
    let fake = Address::new_unique();
    let mut fd = vec![0u8; 165];
    fd[0..32].copy_from_slice(m.mint.as_ref());
    fd[32..64].copy_from_slice(w.as_ref());
    fd[108] = 1;
    c.svm.set_account(fake, Account { lamports: SOL, data: fd.clone(), owner: TOKEN, ..Default::default() }).unwrap();
    // the same bytes owned by the market program itself, and by the system program
    let fake_m = Address::new_unique();
    c.svm.set_account(fake_m, Account { lamports: SOL, data: fd.clone(), owner: c.market, ..Default::default() }).unwrap();
    // a Token-2022 account, owner = winner, but of another Token-2022 mint
    let other_mint = c.mint(&TOKEN_2022, 6, &c.payer.pubkey());
    let wrong_mint = raw_token(c, &other_mint, &w).unwrap();
    // an uninitialized Token-2022 account carrying the right bytes except the state
    let uninit = Address::new_unique();
    let mut ud = fd.clone();
    ud[108] = 0;
    c.svm.set_account(uninit, Account { lamports: SOL, data: ud, owner: TOKEN_2022, ..Default::default() }).unwrap();
    // a frozen one (state 2) -- cannot exist for the real mint (no freeze authority); bytes forced
    let frozen = Address::new_unique();
    let mut zd = fd.clone();
    zd[108] = 2;
    c.svm.set_account(frozen, Account { lamports: SOL, data: zd, owner: TOKEN_2022, ..Default::default() }).unwrap();
    for (name, dest, want) in [("an account of another owner (the attacker's own ATA)", other_owner, "Custom(7)"), ("a system account", sys_acct, "Custom(7)"),
        ("a legacy-Token-program account with the right bytes", fake, "Custom(7)"), ("a market-program-owned account with the right bytes", fake_m, "Custom(7)"),
        ("a Token-2022 account of another mint owned by the winner", wrong_mint, "Custom(7)"), ("an uninitialized Token-2022 account with the right bytes", uninit, "Custom(7)"),
        ("a frozen (state 2) account with the right bytes", frozen, "Custom(7)"), ("the mint itself", m.mint, ""), ("the vault itself", b.vault, ""),
        ("the vault authority", b.vault_auth, ""), ("the bounty", b.key, ""), ("the config", m.config, "Custom(7)"), ("the Token-2022 program", TOKEN_2022, "")] {
        let mut ix = release_lean_to(c, &b, &dest, &m.mint);
        ix.accounts[1] = meta(dest, false, true);
        let res = c.send(&[ix], &[]);
        r.refused(&format!("1b Release into {name} is refused"), res, want);
    }
    r.check("1b after every refused destination the bounty is still AWARDED with its vault intact (nothing bricked)", st(c, &b.key) == 2 && c.balance(&b.vault) == 5_000_000, String::new());
    let res = c.send(&[release_lean_to(c, &b, &w_ata, &m.mint)], &[]);
    r.check("1b then Release into the winner's associated account goes through", res.is_ok() && c.balance(&w_ata) == 5_000_000 && !exists(c, &b.key), format!("{res:?}"));
    let _ = snap;

    // --- 1c: a winner key that owns no token account, closes everything, and never signs: anyone makes one for it
    let b = lean_bounty(c, m, c.now() + 30 * DAY, 5_000_000);
    let ghost = Address::new_unique();
    win(c, m, &b, &ghost).unwrap();
    let made = raw_token(c, &m.mint, &ghost).unwrap();
    let res = c.send(&[release_lean_to(c, &b, &made, &m.mint)], &[]);
    r.check("1c a winner wallet with no token account at all: a stranger makes a plain account for it and Release pays there", res.is_ok() && c.balance(&made) == 5_000_000, format!("{res:?}"));
}

// =================================================================================================
// ITEM 2: winner keys that can never sign.
// =================================================================================================
fn item2(r: &mut Report, c: &mut Chain, m: &Market) {
    println!("\n---- item 2: junk winner wallet keys on a $LEAN bounty ----");
    let zero = Address::default();
    let cases: Vec<(&str, Box<dyn Fn(&Chain, &Bounty) -> Address>)> = vec![
        ("all zeros (= the System program id)", Box::new(move |_, _| zero)),
        ("the market program id", Box::new(|c, _| c.market)),
        ("the Token-2022 program id", Box::new(|_, _| TOKEN_2022)),
        ("the $LEAN mint", Box::new(|_, _| LEAN)),
        ("the bounty's own vault authority PDA", Box::new(|_, b| b.vault_auth)),
        ("the bounty's vault (a token account address)", Box::new(|_, b| b.vault)),
        ("the sponsor's token account (the OLD convention: payee = a token account)", Box::new(|_, b| b.refund_to)),
    ];
    for (name, f) in cases {
        let b = lean_bounty(c, m, c.now() + 30 * DAY, 5_000_000);
        let (alice, _aa) = lean_wallet(c, m, 3_000_000);
        let ra = contribute(c, m, &b, &alice, None, 2_000_000).unwrap();
        let key = f(c, &b);
        let prover = c.wallet();
        let s = submit(c, &b, &prover, &key);
        let aw = if s.is_ok() { award(c, m, &b, &key, 0) } else { Err("submit failed".into()) };
        if aw.is_err() {
            r.check(&format!("2 winner = {name}: Award REFUSED (the bounty stays OPEN, refundable at expiry)"), st(c, &b.key) == 1, format!("{s:?} {aw:?}"));
            continue;
        }
        c.set_now(c.now() + DELAY + 1);
        let made = raw_token(c, &m.mint, &key);
        let res = match &made { Ok(a) => c.send(&[release_lean_to(c, &b, a, &m.mint)], &[]), Err(e) => Err(format!("cannot make an account: {e}")) };
        let paid = res.is_ok() && made.as_ref().map(|a| c.balance(a) == 7_000_000).unwrap_or(false);
        r.check(&format!("2 winner = {name}: Award accepted; a stranger makes a token account 'owned' by it; Release pays there: NOT locked, prize unspendable (burnt)"),
            paid && st(c, &b.key) == 4, format!("{res:?}"));
        // the contributor's receipt rent still comes back, and the bounty closes
        let r1 = c.send(&[refund_contribution_ix(c, &b.key, &ra, &alice.pubkey())], &[]);
        let r2 = c.send(&[refund_lean_ix(c, &b, &m.mint, false)], &[]);
        r.check(&format!("2 winner = {name}: receipt rent returned and the bounty closed afterwards"), r1.is_ok() && r2.is_ok() && !exists(c, &b.key), format!("{r1:?} {r2:?}"));
    }
    // the bounty account / config / checker as $LEAN winner: Award itself refuses them (an account given twice)
    let b = lean_bounty(c, m, c.now() + 30 * DAY, 5_000_000);
    for (name, key) in [("the bounty account", b.key), ("the config", m.config), ("the checker", m.checker.pubkey())] {
        let prover = c.wallet();
        if let Err(e) = submit(c, &b, &prover, &key) { r.check(&format!("2 FACT: a submission whose payee is {name} is refused at Submit already"), true, e); continue; }
        let idx = c.u32_at(&b.key, 12) - 1;
        let res = award(c, m, &b, &key, idx);
        r.check(&format!("2 FACT: a submission whose payee is {name} can never be awarded (Award names the key twice): the checker must skip it"), res.is_err() && st(c, &b.key) == 1, format!("{res:?}"));
    }
}

// =================================================================================================
// ITEM 3: SOL payees and the fee vault at Release.
// =================================================================================================
fn sol_awarded(c: &mut Chain, m: &Market, reward: u64, payee: &Address, receipts: bool) -> Bounty {
    let sponsor = c.wallet();
    let b = post_sol(c, m, sponsor, c.now() + 30 * DAY, reward).unwrap();
    if receipts { let al = c.wallet(); contribute(c, m, &b, &al, None, MIN_SOL).unwrap(); }
    win(c, m, &b, payee).unwrap();
    b
}
fn item3(r: &mut Report, c: &mut Chain, m: &Market) {
    println!("\n---- item 3: SOL payees ----");
    let rent0 = c.svm.minimum_balance_for_rent_exemption(0);
    println!("     (this runtime's rent minimum of an empty account: {rent0} lamports; mainnet today: 890,880)");
    // executable payees
    for (name, key) in [("the Token-2022 program account (executable)", TOKEN_2022), ("the AMM program account (executable)", c.amm), ("the treasury program (executable)", c.treasury)] {
        let b = sol_awarded(c, m, SOL, &key, false);
        let before = c.lamports(&key);
        let res = c.send(&[release_sol_ix(c, &b.key, &key, &m.fee_vault, &b.sponsor.pubkey())], &[]);
        r.check(&format!("3 SOL payee = {name}: Release credits it"), res.is_ok() && c.lamports(&key) == before + SOL - SOL / 20, format!("{res:?}"));
    }
    // a payee that was a plain keypair account at Award and has become a program-owned data account / token account since
    let k = Keypair::new();
    c.fund(&k.pubkey(), SOL);
    let b = sol_awarded(c, m, SOL, &k.pubkey(), false);
    c.svm.set_account(k.pubkey(), Account { lamports: SOL, data: vec![7; 300], owner: c.amm, ..Default::default() }).unwrap();
    let res = c.send(&[release_sol_ix(c, &b.key, &k.pubkey(), &m.fee_vault, &b.sponsor.pubkey())], &[]);
    r.check("3 SOL payee that BECAME a program-owned data account after the Award: still credited", res.is_ok(), format!("{res:?}"));
    // payees the Award refuses
    let sponsor = c.wallet();
    let b = post_sol(c, m, sponsor, c.now() + 30 * DAY, SOL).unwrap();
    let sysvar_clock: Address = address!("SysvarC1ock11111111111111111111111111111111");
    for (name, key) in [("the System program (reserved)", SYSTEM), ("the Clock sysvar (reserved)", sysvar_clock), ("the market program itself", c.market),
        ("the bounty", b.key), ("the sponsor", b.sponsor.pubkey()), ("the fee vault", m.fee_vault), ("the config", m.config), ("the checker", m.checker.pubkey())] {
        let prover = c.wallet();
        if let Err(e) = submit(c, &b, &prover, &key) { r.check(&format!("3 FACT: a SOL submission whose payee is {name} is refused at Submit already"), true, e); continue; }
        let idx = c.u32_at(&b.key, 12) - 1;
        let res = award(c, m, &b, &key, idx);
        r.check(&format!("3 FACT: a SOL submission whose payee is {name} can never be awarded by a plain Award transaction"), res.is_err() && st(c, &b.key) == 1, format!("{res:?}"));
    }
    // below-rent payout to an empty payee
    let fresh = Address::new_unique();
    let sponsor = c.wallet();
    let b = post_sol(c, m, sponsor, c.now() + 30 * DAY, 0).unwrap();
    let al = c.wallet();
    // smallest escrow the program allows: zero reward + one min contribution; here go lower with a plain 1000-lamport transfer
    c.send(&[c.transfer(&al.pubkey(), &b.key, 1000)], &[&al]).unwrap();
    win(c, m, &b, &fresh).unwrap();
    let rel = release_sol_ix(c, &b.key, &fresh, &m.fee_vault, &b.sponsor.pubkey());
    let res = c.send(&[rel.clone()], &[]);
    r.check("3 FACT: a payout under the rent minimum to an empty payee fails (InsufficientFundsForRent)", res.as_ref().err().map(|e| e.contains("Rent")).unwrap_or(false), format!("{res:?}"));
    // the payee owner keeps it empty: the releaser tops up in the SAME transaction
    let res = c.send(&[c.transfer(&al.pubkey(), &fresh, rent0), rel], &[&al]);
    r.check("3 the releaser tops the payee up and releases in ONE transaction: cannot be delayed by the payee draining itself between two transactions",
        res.is_ok() && c.lamports(&fresh) == rent0 + 950, format!("{res:?} cost to releaser = {rent0} lamports (a gift to the payee)"));
    // post with zero reward: allowed?
    let sponsor = c.wallet();
    let z = post_sol(c, m, sponsor, c.now() + DAY, 0);
    r.check("3 FACT: a SOL bounty with a reward of ZERO lamports can be posted (no minimum on the sponsor's stake)", z.is_ok(), format!("{:?}", z.as_ref().err()));
    // empty fee vault + small fee
    let fv = Address::new_unique(); // empty, never funded
    let admin = c.wallet();
    let checker = c.wallet();
    let cfg = make_config(c, &admin, &checker.pubkey(), &fv, &m.mint).expect("config with an empty fee vault").pubkey();
    let m2 = Market { admin, checker, config: cfg, fee_vault: fv, mint: m.mint };
    let payee = c.wallet();
    let b = sol_awarded(c, &m2, MIN_SOL, &payee.pubkey(), false); // a = 0.01 SOL -> fee 500,000 < rent minimum
    let rel = release_sol_ix(c, &b.key, &payee.pubkey(), &fv, &b.sponsor.pubkey());
    let res = c.send(&[rel.clone()], &[]);
    r.check("3 FACT: with an EMPTY fee vault a fee under the rent minimum makes Release fail (any SOL vault under 20x rent minimum)", res.as_ref().err().map(|e| e.contains("Rent")).unwrap_or(false), format!("{res:?}"));
    let res = c.send(&[c.transfer(&al.pubkey(), &fv, rent0), rel], &[&al]);
    r.check("3 top-up of the fee vault + Release in one transaction goes through", res.is_ok(), format!("{res:?}"));

    // hostile admin: fee vault = the market program's own id (Init sent with the upgradeable loader named so the id stays writable)
    let loader: Address = address!("BPFLoaderUpgradeab1e11111111111111111111111");
    let admin = c.wallet();
    let checker = c.wallet();
    let config = Keypair::new();
    let create = c.create_account(&c.payer.pubkey(), &config.pubkey(), CONFIG, &c.market);
    let init = init_config_ix(c, &admin.pubkey(), &config.pubkey(), &checker.pubkey(), &c.market, &m.mint, DELAY, GRACE);
    let plain = c.send(&[create.clone(), init.clone()], &[&admin, &config]);
    r.check("3 InitConfig with fee_vault = the market program id, plain transaction: refused (the id is demoted to read-only)", plain.is_err(), format!("{plain:?}"));
    // a no-op instruction that only names the loader as an account
    let noop = Instruction { program_id: address!("ComputeBudget111111111111111111111111111111"), accounts: vec![meta(loader, false, false)], data: { let mut d = vec![2u8]; d.extend_from_slice(&400_000u32.to_le_bytes()); d } };
    let tricked = c.send(&[noop.clone(), create, init], &[&admin, &config]);
    if tricked.is_ok() {
        let m3 = Market { admin, checker, config: config.pubkey(), fee_vault: c.market, mint: m.mint };
        let payee = c.wallet();
        let b = sol_awarded(c, &m3, SOL, &payee.pubkey(), false);
        let rel = release_sol_ix(c, &b.key, &payee.pubkey(), &c.market, &b.sponsor.pubkey());
        let res = c.send(&[rel.clone()], &[]);
        let plain_fails = res.is_err();
        r.check("RT2-FINDING hostile admin: fee_vault = the market program id (config made with the loader named in the transaction): an ordinary Release FAILS", plain_fails, format!("{res:?}"));
        let res2 = c.send(&[noop, rel], &[]);
        r.check("RT2-FINDING ... and goes through only when the releaser also names the upgradeable loader in the transaction (a trick no client knows)", res2.is_ok(), format!("{res2:?}"));
    } else {
        r.check("3 InitConfig with fee_vault = the market program id is refused even with the loader named", true, format!("{tricked:?}"));
    }
}

// =================================================================================================
// ITEM 4: the other $LEAN destinations: sponsor refund, contributor refund; the close that needs an account.
// =================================================================================================
fn item4(r: &mut Report, c: &mut Chain, m: &Market) {
    println!("\n---- item 4: refund destinations ----");
    let t = c.now();
    let b = lean_bounty(c, m, t + DAY, 5_000_000);
    let (alice, aa) = lean_wallet(c, m, 3_000_000);
    let ra = contribute(c, m, &b, &alice, None, 2_000_000).unwrap();
    c.set_now(t + DAY + GRACE + 1);
    let attacker = c.wallet();
    let a = attacker.pubkey();
    // contributor refund into an attacker-prepared account (close authority = attacker; memo-required variant fails once)
    let memo = Keypair::new();
    let ixs = [c.create_account(&a, &memo.pubkey(), 165, &TOKEN_2022), tok_init3(&memo.pubkey(), &m.mint, &a),
        tok_realloc(&memo.pubkey(), &a, &a, &[8]), tok_ext_enable(30, &memo.pubkey(), &a), set_auth(&memo.pubkey(), &a, 2, Some(&alice.pubkey()))];
    c.send(&ixs, &[&attacker, &memo]).unwrap();
    let res = c.send(&[refund_contribution_lean_ix(c, &b, &ra, &alice.pubkey(), &memo.pubkey(), &m.mint)], &[]);
    r.check("4 RefundContribution into a memo-required account handed to the contributor: fails once, receipt intact", res.is_err() && c.u64_at(&ra, 72) == 2_000_000, format!("{res:?}"));
    let res = c.send(&[refund_contribution_lean_ix(c, &b, &ra, &alice.pubkey(), &b.refund_to, &m.mint)], &[]);
    r.refused("4 RefundContribution into the SPONSOR's account (not the contributor's) is refused", res, "Custom(7)");
    let res = c.send(&[refund_contribution_lean_ix(c, &b, &ra, &alice.pubkey(), &b.vault, &m.mint)], &[]);
    r.refused("4 RefundContribution into the vault itself is refused", res, "");
    let trap = Keypair::new();
    let ixs = [c.create_account(&a, &trap.pubkey(), 165, &TOKEN_2022), tok_init3(&trap.pubkey(), &m.mint, &a), set_auth(&trap.pubkey(), &a, 3, Some(&a)),
        approve(&trap.pubkey(), &a, &a, u64::MAX), set_auth(&trap.pubkey(), &a, 2, Some(&alice.pubkey()))];
    c.send(&ixs, &[&attacker, &trap]).unwrap();
    let res = c.send(&[refund_contribution_lean_ix(c, &b, &ra, &alice.pubkey(), &trap.pubkey(), &m.mint)], &[]);
    r.check("4 RefundContribution into an attacker-prepared account 'owned' by the contributor pays there", res.is_ok() && c.balance(&trap.pubkey()) == 2_000_000, format!("{res:?}"));
    let a_ata = c.ata(&TOKEN_2022, &m.mint, &a);
    r.refused("4 the attacker cannot move the contributor's refund out of it", c.send(&[c.transfer_checked(&TOKEN_2022, &trap.pubkey(), &m.mint, &a_ata, &a, 2_000_000, 6)], &[&attacker]), "");
    r.ok("4 the contributor can", c.send(&[c.transfer_checked(&TOKEN_2022, &trap.pubkey(), &m.mint, &aa, &alice.pubkey(), 2_000_000, 6)], &[&alice]));
    // sponsor's refund: same check against refund_owner
    let res = c.send(&[{ let mut ix = refund_lean_ix(c, &b, &m.mint, false); ix.accounts[2] = meta(aa, false, true); ix }], &[]);
    r.refused("4 Refund (sponsor's part) into the contributor's account is refused", res, "Custom(7)");
    let res = c.send(&[refund_lean_ix(c, &b, &m.mint, false)], &[]);
    r.check("4 Refund into the sponsor's account pays 5 $LEAN and closes", res.is_ok() && !exists(c, &b.key) && !exists(c, &b.vault), format!("{res:?}"));

    // the close of a PAID $LEAN bounty needs a $LEAN account of refund_owner even though nothing is owed
    let sponsor = c.wallet();
    let s = sponsor.pubkey();
    let ghost_owner = Address::new_unique(); // refund_owner has no token account
    let src = c.ata(&TOKEN_2022, &m.mint, &s);
    c.give(&src, 5_000_000);
    let bounty = Keypair::new();
    let (vault_auth, bump) = Address::find_program_address(&[b"vlt1", bounty.pubkey().as_ref()], &c.market);
    let vault = Chain::ata_address(&TOKEN_2022, &m.mint, &vault_auth);
    let ixs = [c.create_account(&s, &bounty.pubkey(), BOUNTY, &c.market), c.create_ata(&TOKEN_2022, &m.mint, &vault_auth),
        post_lean_ix(c, &s, &bounty.pubkey(), &m.config, c.now() + 30 * DAY, &ghost_owner, &vault, &vault_auth, bump),
        c.transfer_checked(&TOKEN_2022, &src, &m.mint, &vault, &s, 5_000_000, 6)];
    c.send(&ixs, &[&sponsor, &bounty]).unwrap();
    let b = Bounty { key: bounty.pubkey(), sponsor, vault, vault_auth, bump, refund_to: src, refund_owner: ghost_owner };
    let (bob, _ba) = lean_wallet(c, m, 3_000_000);
    let rb = contribute(c, m, &b, &bob, None, 2_000_000).unwrap();
    let winner = c.wallet();
    win(c, m, &b, &winner.pubkey()).unwrap();
    let w_ata = c.ata(&TOKEN_2022, &m.mint, &winner.pubkey());
    c.send(&[release_lean_to(c, &b, &w_ata, &m.mint)], &[]).unwrap();
    c.send(&[refund_contribution_ix(c, &b.key, &rb, &bob.pubkey())], &[]).unwrap();
    let res = c.send(&[refund_lean_ix(c, &b, &m.mint, false)], &[]); // refund_to = the sponsor's own ATA: not refund_owner's
    r.check("4 (L6, fixed): closing a PAID $LEAN bounty that owes nothing needs no $LEAN account of refund_owner: any account in its place closes it", res.is_ok() && !exists(c, &b.key), format!("{res:?}"));
}

// =================================================================================================
// ITEM 6: canonical vault creation.
// =================================================================================================
fn item6(r: &mut Report, c: &mut Chain, m: &Market) {
    println!("\n---- item 6: canonical vaults ----");
    let h: [[u8; 32]; 4] = [[0x61; 32], [0x62; 32], [0x63; 32], [0x64; 32]];
    let (addr, _) = canonical(c, &m.config, 0, &h);
    // (L1, fixed) the addresses the old program-derived scheme gave the same statement, one per valid bump
    let hh = sha(&[m.config.as_ref(), &[0u8], &h[0], &h[1], &h[2], &h[3]]);
    let mut alts = vec![];
    for b2 in (0..=255u8).rev() {
        if let Ok(a) = Address::create_program_address(&[b"cbt1", &hh, &[b2]], &c.market) { alts.push((a, b2)); }
    }
    println!("     canonical address {addr} (no bump); {} program-derived addresses of the old scheme tried against it", alts.len());
    let honest = c.wallet();
    let post = post_canonical_sol_ix(c, &honest.pubkey(), &m.config, &h);
    c.send(&[c.transfer(&honest.pubkey(), &addr, rent(BOUNTY)), post, c.transfer(&honest.pubkey(), &addr, SOL)], &[&honest]).unwrap();
    let mut n_ok = 0;
    let attacker = c.wallet();
    for (a2, b2) in alts.iter() {
        for with_bump in [false, true] {
            let mut ix = post_canonical_sol_ix(c, &attacker.pubkey(), &m.config, &h);
            ix.accounts[1] = meta(*a2, false, true);
            if with_bump { ix.data.push(*b2); }
            let res = c.send(&[c.transfer(&attacker.pubkey(), a2, rent(BOUNTY)), ix], &[&attacker]);
            if res.is_ok() || exists(c, a2) { n_ok += 1; }
        }
    }
    r.check("RT2 L1 (fixed): 'one canonical vault per (config, kind, statement)' holds on chain: the address is computed by the program and has no bump; no other program-made vault of the same statement can be posted",
        n_ok == 0 && alts.len() > 100, format!("{n_ok} extra 'canonical' vaults posted while the first is OPEN"));

    // what the first poster controls: a hostile first poster front-runs
    let h2: [[u8; 32]; 4] = [[0x71; 32], [0x72; 32], [0x73; 32], [0x74; 32]];
    let (addr2, _b) = canonical(c, &m.config, 0, &h2);
    // pre-funding by a stranger does not block
    c.fund(&addr2, 12345);
    let hostile = c.wallet();
    let post = post_canonical_sol_ix(c, &hostile.pubkey(), &m.config, &h2);
    let res = c.send(&[c.transfer(&hostile.pubkey(), &addr2, rent(BOUNTY)), post], &[&hostile]);
    r.ok("6 a pre-funded canonical address is still posted (by the hostile first poster, with no stake)", res);
    r.check("6 the first poster's terms are the config's: expiry = now + term, grace, delay (no say)", c.u64_at(&addr2, 184) == c.now() + TERM && c.u64_at(&addr2, 192) == GRACE && c.u64_at(&addr2, 200) == DELAY, String::new());
    let b2 = Bounty { key: addr2, sponsor: hostile, vault: Address::default(), vault_auth: Address::default(), bump: 0, refund_to: addr2, refund_owner: addr2 };
    // the honest poster's transaction now fails as a whole (nothing moved)
    let honest2 = c.wallet();
    let lam = c.lamports(&honest2.pubkey());
    let post = post_canonical_sol_ix(c, &honest2.pubkey(), &m.config, &h2);
    let res = c.send(&[c.transfer(&honest2.pubkey(), &addr2, rent(BOUNTY)), post, c.transfer(&honest2.pubkey(), &addr2, SOL)], &[&honest2]);
    r.check("6 the front-run honest Post fails atomically: its rent and its reward transfer do not land", res.is_err() && c.lamports(&honest2.pubkey()) == lam, format!("{res:?}"));
    // BUT: a reward sent as a plain transfer in a separate/retried transaction would be the hostile sponsor's
    c.send(&[c.transfer(&honest2.pubkey(), &addr2, SOL)], &[&honest2]).unwrap();
    let before = c.lamports(&b2.sponsor.pubkey());
    let res = c.send(&[refund_sol_ix(c, &addr2, &b2.sponsor.pubkey(), true)], &[&b2.sponsor]);
    r.check("6 FACT: a plain transfer into a front-run canonical vault is the first poster's: it cancels at once and takes it (1 SOL + rent + the stranger's pre-fund)",
        res.is_ok() && c.lamports(&b2.sponsor.pubkey()) == before + SOL + rent(BOUNTY) + 12345, format!("{res:?}"));
    // with a receipt the sponsor can no longer cancel, and gets only what is above the receipts
    let hostile = c.wallet();
    let post = post_canonical_sol_ix(c, &hostile.pubkey(), &m.config, &h2);
    c.send(&[c.transfer(&hostile.pubkey(), &addr2, rent(BOUNTY)), post], &[&hostile]).unwrap();
    let b2 = Bounty { key: addr2, sponsor: hostile, vault: Address::default(), vault_auth: Address::default(), bump: 0, refund_to: addr2, refund_owner: addr2 };
    let al = c.wallet();
    let ra = contribute(c, m, &b2, &al, None, SOL).unwrap();
    r.refused("6 after one Contribute the first poster cannot cancel", c.send(&[refund_sol_ix(c, &addr2, &b2.sponsor.pubkey(), true)], &[&b2.sponsor]), "Custom(21)");
    c.set_now(c.now() + TERM + GRACE + 1);
    let before = c.lamports(&b2.sponsor.pubkey());
    c.send(&[refund_sol_ix(c, &addr2, &b2.sponsor.pubkey(), false)], &[]).unwrap();
    r.check("6 at expiry the first poster's Refund takes nothing of the contribution", c.lamports(&b2.sponsor.pubkey()) == before && c.lamports(&addr2) == rent(BOUNTY) + SOL, String::new());
    let before = c.lamports(&al.pubkey());
    c.send(&[refund_contribution_ix(c, &addr2, &ra, &al.pubkey())], &[]).unwrap();
    r.check("6 and the contributor gets exactly its amount and its receipt's rent", c.lamports(&al.pubkey()) == before + SOL + rent(RECEIPT), String::new());

    // canonical $LEAN: the first poster picks refund_owner, the vault and the vault bump
    let h3: [[u8; 32]; 4] = [[0x81; 32], [0x82; 32], [0x83; 32], [0x84; 32]];
    let (addr3, bb) = canonical(c, &m.config, 1, &h3);
    let hostile = c.wallet();
    let (va, vb) = Address::find_program_address(&[b"vlt1", addr3.as_ref()], &c.market);
    // a non-associated vault with a non-canonical vault-authority bump
    let mut alt = None;
    for b2 in (0..vb).rev() { if let Ok(a) = Address::create_program_address(&[b"vlt1", addr3.as_ref(), &[b2]], &c.market) { alt = Some((a, b2)); break; } }
    let (va2, vb2) = alt.unwrap();
    let vault = raw_token(c, &m.mint, &va2).unwrap();
    let ix = Instruction { program_id: c.market,
        accounts: vec![meta(hostile.pubkey(), true, false), meta(addr3, false, true), meta(m.config, false, false), meta(SYSTEM, false, false),
            meta(canon_base(c, &m.config).0, false, false), meta(hostile.pubkey(), false, false), meta(vault, false, false), meta(va2, false, true)],
        data: post_data_of(1, vb2, 0, &h3, bb) };
    let res = c.send(&[c.transfer(&hostile.pubkey(), &addr3, rent(BOUNTY)), ix], &[&hostile]);
    r.check("6 FACT: the first poster of a canonical $LEAN vault chooses refund_owner, a NON-associated vault and a non-canonical vault-authority bump",
        res.is_ok() && c.key_at(&addr3, 112) == vault && c.data(&addr3)[10] == vb2 && va2 != va, format!("{res:?}"));
    let b3 = Bounty { key: addr3, sponsor: hostile, vault, vault_auth: va2, bump: vb2, refund_to: Address::default(), refund_owner: Address::default() };
    let (al, aa) = lean_wallet(c, m, 5_000_000);
    let ra = contribute(c, m, &b3, &al, None, 2_000_000).unwrap();
    c.set_now(c.now() + TERM + GRACE + 1);
    let res = c.send(&[refund_contribution_lean_ix(c, &b3, &ra, &al.pubkey(), &aa, &m.mint)], &[]);
    r.check("6 a contributor to that hostile-posted $LEAN vault is still refunded exactly", res.is_ok() && c.balance(&aa) == 5_000_000, format!("{res:?}"));
}

// =================================================================================================
// ITEM 8: arithmetic.
// =================================================================================================
fn item8(r: &mut Report, c: &mut Chain, m: &Market) {
    println!("\n---- item 8: arithmetic ----");
    // fee rounding on tiny and huge SOL vaults; conservation
    for a in [0u64, 1, 19, 20, 21, 39, 40, 999_999_999, 1_000_000_000_000_000, 9_000_000_000_000_000_000] {
        let payee = c.wallet();
        let sponsor = c.wallet();
        let b = post_sol(c, m, sponsor, c.now() + 30 * DAY, 0).unwrap();
        c.fund(&b.key, a);
        win(c, m, &b, &payee.pubkey()).unwrap();
        let (p0, f0, s0) = (c.lamports(&payee.pubkey()), c.lamports(&m.fee_vault), c.lamports(&b.sponsor.pubkey()));
        let res = c.send(&[release_sol_ix(c, &b.key, &payee.pubkey(), &m.fee_vault, &b.sponsor.pubkey())], &[]);
        let (dp, df, ds) = (c.lamports(&payee.pubkey()) - p0, c.lamports(&m.fee_vault) - f0, c.lamports(&b.sponsor.pubkey()) - s0);
        r.check(&format!("8 SOL escrow {a}: fee = floor(a/20) = {}, winner a - fee, sponsor the rent, bounty closed, nothing lost", a / 20),
            res.is_ok() && df == a / 20 && dp == a - a / 20 && ds == rent(BOUNTY) && !exists(c, &b.key), format!("{res:?} dp={dp} df={df} ds={ds}"));
        // keep the fee vault from overflowing in later rounds
        if a > 1_000_000_000_000 { let mut acc = c.account(&m.fee_vault); acc.lamports = SOL; c.svm.set_account(m.fee_vault, acc).unwrap(); }
    }
    // SOL: contributed near u64::MAX
    let sponsor = c.wallet();
    let b = post_sol(c, m, sponsor, c.now() + 30 * DAY, 0).unwrap();
    let whale = c.wallet();
    let big = u64::MAX / 2;
    { let mut acc = c.account(&whale.pubkey()); acc.lamports = big + 10 * SOL; c.svm.set_account(whale.pubkey(), acc).unwrap(); }
    let rw = contribute(c, m, &b, &whale, None, big).unwrap();
    let whale2 = c.wallet();
    { let mut acc = c.account(&whale2.pubkey()); acc.lamports = big + 10 * SOL; c.svm.set_account(whale2.pubkey(), acc).unwrap(); }
    let res = contribute(c, m, &b, &whale2, None, big + 2);
    r.check("8 a SOL contribution that would overflow `contributed` (or the escrow) is refused, nothing moved", res.is_err() && c.u64_at(&b.key, 456) == big, format!("{res:?}"));
    c.set_now(c.now() + 30 * DAY + GRACE + 1);
    let before = c.lamports(&whale.pubkey());
    let res = c.send(&[refund_contribution_ix(c, &b.key, &rw, &whale.pubkey())], &[]);
    r.check("8 a u64::MAX/2 contribution is refunded exactly", res.is_ok() && c.lamports(&whale.pubkey()) == before + big + rent(RECEIPT), format!("{res:?}"));
    { let mut acc = c.account(&whale.pubkey()); acc.lamports = SOL; c.svm.set_account(whale.pubkey(), acc).unwrap(); }
    { let mut acc = c.account(&whale2.pubkey()); acc.lamports = SOL; c.svm.set_account(whale2.pubkey(), acc).unwrap(); }

    // $LEAN: receipt overflow, contributed overflow, vault overflow by donation
    let b = lean_bounty(c, m, c.now() + 30 * DAY, 0);
    let (w1, a1) = lean_wallet(c, m, 0);
    c.give(&a1, u64::MAX - 5);
    let r1 = contribute(c, m, &b, &w1, None, u64::MAX - 10).unwrap();
    let res = contribute(c, m, &b, &w1, Some(r1), MIN_LEAN.max(11));
    r.check("8 $LEAN: a second contribution overflowing the receipt / `contributed` is refused", res.is_err() && c.u64_at(&r1, 72) == u64::MAX - 10 && c.u64_at(&b.key, 456) == u64::MAX - 10, format!("{res:?}"));
    let (w2, _a2) = lean_wallet(c, m, MIN_LEAN * 4);
    let res = contribute(c, m, &b, &w2, None, MIN_LEAN);
    r.check("8 $LEAN: another contributor's contribution that would overflow `contributed` is refused", res.is_err(), format!("{res:?}"));
    c.set_now(c.now() + 30 * DAY + GRACE + 1);
    let res = c.send(&[refund_contribution_lean_ix(c, &b, &r1, &w1.pubkey(), &a1, &m.mint)], &[]);
    r.check("8 $LEAN: the near-u64::MAX receipt is refunded exactly", res.is_ok() && c.balance(&a1) == u64::MAX - 5, format!("{res:?}"));
    c.give_set(&a1, 0);
    // 6-decimal amounts: 1 unit above/below minimum, 1-unit dust by plain transfer goes to the sponsor's side only
    let b = lean_bounty(c, m, c.now() + DAY, 1);
    let (w3, a3) = lean_wallet(c, m, MIN_LEAN + 7);
    let r3 = contribute(c, m, &b, &w3, None, MIN_LEAN + 1).unwrap();
    c.send(&[c.transfer_checked(&TOKEN_2022, &a3, &m.mint, &b.vault, &w3.pubkey(), 6, 6)], &[&w3]).unwrap(); // plain transfer: no receipt
    c.set_now(c.now() + DAY + GRACE + 1);
    c.send(&[refund_contribution_lean_ix(c, &b, &r3, &w3.pubkey(), &a3, &m.mint)], &[]).unwrap();
    let s0 = c.balance(&b.refund_to);
    c.send(&[refund_lean_ix(c, &b, &m.mint, false)], &[]).unwrap();
    r.check("8 $LEAN units: the receipt gets exactly MIN+1 back; the plain 6-unit transfer and the 1-unit stake go to the sponsor's side",
        c.balance(&a3) == MIN_LEAN + 1 && c.balance(&b.refund_to) == s0 + 7, format!("a3={} sponsor+={}", c.balance(&a3), c.balance(&b.refund_to) - s0));
    // config with min 0: a zero contribution is still refused
    let admin = c.wallet();
    let config = Keypair::new();
    let create = c.create_account(&c.payer.pubkey(), &config.pubkey(), CONFIG, &c.market);
    let checker0 = c.wallet();
    let mut init = init_config_ix(c, &admin.pubkey(), &config.pubkey(), &checker0.pubkey(), &m.fee_vault, &m.mint, 0, 0);
    init.data[17..33].copy_from_slice(&[0u8; 16]);
    r.refused("8 (H2, fixed): a config with delay = 0 is refused: the build's floor", c.send(&[create.clone(), init], &[&admin, &config]), "Custom(14)");
    let mut init = init_config_ix(c, &admin.pubkey(), &config.pubkey(), &checker0.pubkey(), &m.fee_vault, &m.mint, DELAY - 1, 0);
    init.data[17..33].copy_from_slice(&[0u8; 16]);
    r.refused("8 (H2, fixed): a config with delay one second under two days is refused", c.send(&[create.clone(), init], &[&admin, &config]), "Custom(14)");
    let mut init = init_config_ix(c, &admin.pubkey(), &config.pubkey(), &checker0.pubkey(), &m.fee_vault, &m.mint, DELAY, 0);
    init.data[17..33].copy_from_slice(&[0u8; 16]);
    let res = c.send(&[create, init], &[&admin, &config]);
    r.check("8 FACT: a config with delay = the floor, grace = 0, min_sol = 0, min_lean = 0 is accepted", res.is_ok(), format!("{res:?}"));
    let m0 = Market { admin, checker: checker0, config: config.pubkey(), fee_vault: m.fee_vault, mint: m.mint };
    let sponsor = c.wallet();
    let b = post_sol(c, &m0, sponsor, c.now() + DAY, 0).unwrap();
    let al = c.wallet();
    r.check("8 a contribution of 0 is refused even when the minimum is 0", contribute(c, &m0, &b, &al, None, 0).is_err(), String::new());
    r.check("8 a contribution of 1 lamport is accepted when the minimum is 0", contribute(c, &m0, &b, &al, None, 1).is_ok(), String::new());
}

// =================================================================================================
// EXTRA: the admin's checker rotation delay.
// =================================================================================================
fn extra_admin(r: &mut Report, c: &mut Chain) {
    println!("\n---- extra: what a stolen / hostile admin key can do, and how fast ----");
    let m = market(c, None); // delay 2 days
    let t = c.now();
    let sponsor = c.wallet();
    let b = post_sol(c, &m, sponsor, t + 30 * DAY, 5 * SOL).unwrap();
    let al = c.wallet();
    contribute(c, &m, &b, &al, None, 3 * SOL).unwrap();
    let thief = c.wallet(); // holds the admin key only; names itself checker
    let thief_admin = c.wallet();
    let loot = c.wallet();
    let a = m.admin.pubkey();
    // honest expectation (DESIGN 10.5): a new checker is in force only after the config's delay (2 days)
    let snap = c.svm.clone();
    c.send(&[set_config_ix(c, &a, &m.config, &a, &thief.pubkey(), &m.fee_vault, DELAY, GRACE)], &[&m.admin]).unwrap();
    submit(c, &b, &thief, &loot.pubkey()).unwrap();
    let ix = award_ix(c, &thief.pubkey(), &m.config, &b.key, &loot.pubkey(), 0, &[1; 32], &[2; 32]);
    r.refused("admin: a newly named checker cannot award before the config's delay has passed", c.send(&[ix], &[&thief]), "Custom(5)");
    c.svm = snap;
    // (H2, fixed) the bypass: ONE transaction, two SetConfig: first delay := 0 (the checker unchanged), then the new checker
    let ixs = [set_config_ix(c, &a, &m.config, &a, &m.checker.pubkey(), &m.fee_vault, 0, GRACE),
        set_config_ix(c, &a, &m.config, &thief_admin.pubkey(), &thief.pubkey(), &m.fee_vault, 0, GRACE),
        submit_ix(c, &thief.pubkey(), &b.key, &loot.pubkey(), &[1; 32]),
        award_ix(c, &thief.pubkey(), &m.config, &b.key, &loot.pubkey(), 0, &[1; 32], &[2; 32])];
    r.refused("RT2 H2 (fixed): SetConfig(delay=0) + SetConfig(checker=thief, admin=thief's) + Submit + Award in one transaction: delay 0 is under the floor, the transaction fails", c.send(&ixs, &[&m.admin, &thief]), "Custom(14)");
    // the same at the floor (two days here), the lowest delay there is: both changes are only pending
    let ixs = [set_config_ix(c, &a, &m.config, &a, &m.checker.pubkey(), &m.fee_vault, DELAY, GRACE),
        set_config_ix(c, &a, &m.config, &thief_admin.pubkey(), &thief.pubkey(), &m.fee_vault, DELAY, GRACE),
        submit_ix(c, &thief.pubkey(), &b.key, &loot.pubkey(), &[1; 32]),
        award_ix(c, &thief.pubkey(), &m.config, &b.key, &loot.pubkey(), 0, &[1; 32], &[2; 32])];
    r.refused("RT2 H2 (fixed): the same with the lowest delay allowed: the thief's checker is not in force, its Award is refused", c.send(&ixs, &[&m.admin, &thief]), "Custom(5)");
    c.send(&ixs[..3], &[&m.admin, &thief]).unwrap();
    r.check("... the checker and the admin in force are unchanged; the thief's are pending from now + the delay", c.key_at(&m.config, 8) == a && c.key_at(&m.config, 40) == m.checker.pubkey()
        && c.u64_at(&m.config, 192) == t + DELAY && c.u64_at(&m.config, 256) == t + DELAY && c.now() == t, String::new());
    r.refused("... the thief's admin key cannot veto, set the config or shorten the wait before its time", c.send(&[set_config_ix(c, &thief_admin.pubkey(), &m.config, &thief_admin.pubkey(), &thief.pubkey(), &m.fee_vault, DELAY, GRACE)], &[&thief_admin]), "Custom(6)");
    // a longer delay set first, then the change: the wait is the longer one
    let snap2 = c.svm.clone();
    let ixs2 = [set_config_ix(c, &a, &m.config, &a, &m.checker.pubkey(), &m.fee_vault, 10 * DAY, GRACE),
        set_config_ix(c, &a, &m.config, &a, &loot.pubkey(), &m.fee_vault, DELAY, GRACE)];
    c.send(&ixs2, &[&m.admin]).unwrap();
    r.check("... a delay lowered and a checker named in one instruction: the wait is the old, longer delay", c.u64_at(&m.config, 192) == t + 10 * DAY, format!("{}", c.u64_at(&m.config, 192) - t));
    c.svm = snap2;
    // the honest admin (it still holds its key) has the whole wait to see it and take both back
    c.set_now(t + DELAY - 1);
    let ix = award_ix(c, &thief.pubkey(), &m.config, &b.key, &loot.pubkey(), 0, &[1; 32], &[2; 32]);
    r.refused("... one second before the wait ends the thief's checker still cannot award", c.send(&[ix.clone()], &[&thief]), "Custom(5)");
    r.ok("... and the admin in force takes both changes back", c.send(&[set_config_ix(c, &a, &m.config, &a, &m.checker.pubkey(), &m.fee_vault, DELAY, GRACE)], &[&m.admin]));
    c.set_now(t + DELAY + 10);
    r.refused("... after which they never take effect: the thief's Award is refused", c.send(&[ix], &[&thief]), "Custom(5)");
    r.refused("... and the thief's admin key is not the admin", c.send(&[veto_ix(c, &thief_admin.pubkey(), &m.config, &b.key)], &[&thief_admin]), "Custom(6)");
    r.check("... the vault is whole and OPEN", st(c, &b.key) == 1 && c.lamports(&b.key) == rent(BOUNTY) + 8 * SOL, String::new());
    // if nobody takes it back: the thief's checker awards after the wait, and the vault's own delay still runs:
    // two delays in all, during the second of which the OLD admin can no longer veto (the handover came due too)
    let m = market(c, None);
    let a = m.admin.pubkey();
    let t = c.now();
    let sponsor = c.wallet();
    let b = post_sol(c, &m, sponsor, t + 30 * DAY, 5 * SOL).unwrap();
    c.send(&[set_config_ix(c, &a, &m.config, &thief_admin.pubkey(), &thief.pubkey(), &m.fee_vault, DELAY, GRACE), submit_ix(c, &thief.pubkey(), &b.key, &loot.pubkey(), &[1; 32])], &[&m.admin, &thief]).unwrap();
    c.set_now(t + DELAY);
    let ix = award_ix(c, &thief.pubkey(), &m.config, &b.key, &loot.pubkey(), 0, &[1; 32], &[2; 32]);
    r.ok("FACT: an admin key stolen and never countered: after one config delay the thief's checker awards", c.send(&[ix], &[&thief]));
    r.refused("FACT: ... the release still waits for the vault's own delay", c.send(&[release_sol_ix(c, &b.key, &loot.pubkey(), &m.fee_vault, &b.sponsor.pubkey())], &[]), "Custom(4)");
    c.set_now(t + 2 * DELAY);
    r.ok("FACT: ... so the earliest drain by a stolen admin key alone is config delay + vault delay (4 days at the floor)", c.send(&[release_sol_ix(c, &b.key, &loot.pubkey(), &m.fee_vault, &b.sponsor.pubkey())], &[]));
    // no bounty can record a veto window under the floor
    let m = market(c, None);
    let a = m.admin.pubkey();
    r.refused("H2 (fixed): the config's delay cannot be set to 0, so no bounty is posted with no veto window", c.send(&[set_config_ix(c, &a, &m.config, &a, &m.checker.pubkey(), &m.fee_vault, 0, GRACE)], &[&m.admin]), "Custom(14)");
    let sponsor = c.wallet();
    let b = post_sol(c, &m, sponsor, c.now() + 30 * DAY, SOL).unwrap();
    let p = c.wallet();
    submit(c, &b, &p, &p.pubkey()).unwrap();
    let ixs = [award_ix(c, &m.checker.pubkey(), &m.config, &b.key, &p.pubkey(), 0, &commitment(&b.key, &p.pubkey(), b"archive"), &[0; 32]),
        release_sol_ix(c, &b.key, &p.pubkey(), &m.fee_vault, &b.sponsor.pubkey())];
    r.refused("H2 (fixed): Award + Release in one transaction is refused on every bounty", c.send(&ixs, &[&m.checker]), "Custom(4)");
}

// =================================================================================================
// EXTRA: receipts are not bound to their creator until Contribute; griefing of cancel; zombie accounts
// =================================================================================================
fn extra_misc(r: &mut Report, c: &mut Chain, m: &Market) {
    println!("\n---- extra: receipts, cancel griefing, treasury ----");
    let sponsor = c.wallet();
    let b = post_sol(c, m, sponsor, c.now() + 30 * DAY, SOL).unwrap();
    // a receipt account created in one transaction and used in the next can be taken by anyone in between
    let alice = c.wallet();
    let kp = Keypair::new();
    c.send(&[c.create_account(&alice.pubkey(), &kp.pubkey(), RECEIPT, &c.market)], &[&alice, &kp]).unwrap();
    let mallory = c.wallet();
    let res = c.send(&[contribute_sol_ix(c, &mallory.pubkey(), &b.key, &kp.pubkey(), &m.config, MIN_SOL)], &[&mallory]);
    r.check("FACT: an uninitialized receipt account is usable by anyone (no signature of the receipt is asked): safe only when created and used in one transaction",
        res.is_ok() && c.key_at(&kp.pubkey(), 40) == mallory.pubkey(), format!("{res:?}"));
    // cancel griefing: 1 Submit (5000 lamports) or one minimum Contribute blocks the sponsor's cancel until expiry + grace
    let sponsor = c.wallet();
    let b = post_sol(c, m, sponsor, c.now() + 700 * DAY, 5 * SOL).unwrap();
    let g = c.wallet();
    submit(c, &b, &g, &g.pubkey()).unwrap();
    r.refused("KNOWN (design): one junk Submit (a fee of 5000 lamports) takes the sponsor's cancel away for the bounty's whole term (here 700 days + grace)",
        c.send(&[refund_sol_ix(c, &b.key, &b.sponsor.pubkey(), true)], &[&b.sponsor]), "Custom(13)");
    // SOL sponsor's part stuck behind an emptied sponsor account (tiny surplus): contributors unaffected
    let sponsor = c.wallet();
    let b = post_sol(c, m, sponsor, c.now() + DAY, 0).unwrap();
    let al = c.wallet();
    let ra = contribute(c, m, &b, &al, None, MIN_SOL).unwrap();
    c.fund(&b.key, 1); // an attacker's 1-lamport plain transfer: the sponsor's part is now 1 lamport
    { let mut acc = c.account(&b.sponsor.pubkey()); acc.lamports = 0; c.svm.set_account(b.sponsor.pubkey(), acc).unwrap(); }
    c.set_now(c.now() + DAY + GRACE + 1);
    let res = c.send(&[refund_sol_ix(c, &b.key, &b.sponsor.pubkey(), false)], &[]);
    r.check("FACT: with an emptied sponsor wallet a 1-lamport stray makes the sponsor's Refund fail on rent", res.is_err(), format!("{res:?}"));
    let res = c.send(&[refund_contribution_ix(c, &b.key, &ra, &al.pubkey())], &[]);
    r.check("... the contributor's refund does not wait for it (still OPEN past expiry + grace)", res.is_ok(), format!("{res:?}"));
    let res = c.send(&[refund_sol_ix(c, &b.key, &b.sponsor.pubkey(), false)], &[]);
    r.check("... and once the last receipt is gone the Refund closes the bounty (rent + 1 lamport to the sponsor: above the rent minimum)", res.is_ok() && !exists(c, &b.key), format!("{res:?}"));
}

// =================================================================================================
// ITEM 10: the crank creates token accounts; the attacker closes them and keeps the rent.
// =================================================================================================
fn item10(r: &mut Report, c: &mut Chain, m: &Market) {
    println!("\n---- item 10: the crank's rent, on chain (the payer of this harness stands for the crank) ----");
    let t = c.now();
    // the attacker's own $LEAN bounty, no checker involved; one throwaway wallet with TWO receipts
    let b = lean_bounty(c, m, t + 60, 0);
    let home = c.wallet(); // where the attacker keeps its $LEAN
    let home_ata = c.ata(&TOKEN_2022, &m.mint, &home.pubkey());
    let w = c.wallet();
    let w_ata = c.ata(&TOKEN_2022, &m.mint, &w.pubkey());
    c.give(&w_ata, 2 * MIN_LEAN);
    let r1 = contribute(c, m, &b, &w, None, MIN_LEAN).unwrap();
    let r2 = contribute(c, m, &b, &w, None, MIN_LEAN).unwrap();
    r.check("10 one wallet may hold several receipts of one bounty (each a fresh account)", r1 != r2 && c.u64_at(&b.key, 448) == 2, String::new());
    c.send(&[tok_close(&w_ata, &w.pubkey(), &w.pubkey())], &[&w]).unwrap(); // the wallet's token account is gone
    c.set_now(t + 60 + GRACE + 1);
    let ata_rent = c.svm.minimum_balance_for_rent_exemption(170);
    let mut crank_spent = 0u64;
    let w0 = c.lamports(&w.pubkey());
    for (i, rc) in [r1, r2].iter().enumerate() {
        // the crank's transaction, as server/crank.mjs builds it: create the contributor's associated account (payer = crank) + RefundContribution
        let p0 = c.lamports(&c.payer.pubkey());
        let res = c.send(&[c.create_ata(&TOKEN_2022, &m.mint, &w.pubkey()), refund_contribution_lean_ix(c, &b, rc, &w.pubkey(), &w_ata, &m.mint)], &[]);
        let spent = p0 - c.lamports(&c.payer.pubkey());
        crank_spent += spent;
        r.check(&format!("10 crank transaction {}: creates the account again and refunds; the crank is out the account's rent + the fee", i + 1), res.is_ok() && spent == ata_rent + 5000, format!("spent {spent} = rent {ata_rent} + fee 5000; {:?}", res.err()));
        // the attacker: tokens home, account closed, rent to itself
        let res = c.send(&[c.transfer_checked(&TOKEN_2022, &w_ata, &m.mint, &home_ata, &w.pubkey(), MIN_LEAN, 6), tok_close(&w_ata, &w.pubkey(), &w.pubkey())], &[&w]);
        r.check(&format!("10 attacker step {}: moves the refund out and closes the account (mainnet Token-2022 ELF allows it)", i + 1), res.is_ok() && !exists(c, &w_ata), format!("{:?}", res.err()));
    }
    let gain = c.lamports(&w.pubkey()) - w0;
    r.check("RT2-FINDING crank rent drain: per receipt the crank loses rent(170)+fee and the attacker's wallet gains rent(170) + its receipt's rent back (fees of this harness's payer aside)",
        gain == 2 * ata_rent + 2 * rent(RECEIPT) && c.balance(&home_ata) == 2 * MIN_LEAN,
        format!("crank -{crank_spent} lamports; attacker wallet +{gain} (of which {} is its own receipt rent returned); $LEAN all back. Mainnet rent(170) = 2,074,080", 2 * rent(RECEIPT)));
    // the starving variant: a contributor whose associated account requires memos: the crank's transaction for its receipts fails every time
    let b = lean_bounty(c, m, c.now() + 60, 0);
    let w = c.wallet();
    let w_ata = c.ata(&TOKEN_2022, &m.mint, &w.pubkey());
    c.give(&w_ata, 3 * MIN_LEAN);
    let rcs: Vec<Address> = (0..3).map(|_| contribute(c, m, &b, &w, None, MIN_LEAN).unwrap()).collect();
    c.send(&[tok_realloc(&w_ata, &w.pubkey(), &w.pubkey(), &[8]), tok_ext_enable(30, &w_ata, &w.pubkey())], &[&w]).unwrap();
    c.set_now(c.now() + 60 + GRACE + 1);
    let mut fails = 0;
    for rc in &rcs {
        let res = c.send(&[c.create_ata(&TOKEN_2022, &m.mint, &w.pubkey()), refund_contribution_lean_ix(c, &b, rc, &w.pubkey(), &w_ata, &m.mint)], &[]);
        if res.is_err() { fails += 1; }
    }
    r.check("RT2-FINDING crank starvation (chain half): receipts whose contributor made its associated account memo-required: the crank's [create, RefundContribution] fails for each, for as long as the owner likes",
        fails == 3 && c.u64_at(&b.key, 448) == 3, format!("{fails}/3 failed"));
    let plain = raw_token(c, &m.mint, &w.pubkey()).unwrap();
    let res = c.send(&[refund_contribution_lean_ix(c, &b, &rcs[0], &w.pubkey(), &plain, &m.mint)], &[]);
    r.check("... (the program is not stuck: a refund into another account of the same owner goes through; the crank just never tries one)", res.is_ok(), format!("{:?}", res.err()));
}

impl Chain {
    pub fn give_set(&mut self, acct: &Address, amount: u64) {
        let mut a = self.account(acct);
        a.data[64..72].copy_from_slice(&amount.to_le_bytes());
        self.svm.set_account(*acct, a).unwrap();
    }
}

pub fn run(r: &mut Report, c: &mut Chain, fixtures: &std::path::Path) {
    println!("==================== RED TEAM 2 ====================");
    println!("token programs: {}", if std::env::var("MAINNET_ELF").is_ok() { "mainnet's own ELFs" } else { "LiteSVM's bundled (NOT mainnet's)" });
    load_fixture(c, fixtures, &LEAN);
    let real = real_market(c);
    let only = std::env::var("ONLY").unwrap_or_default();
    let want = |k: &str| only.is_empty() || only.split(',').any(|x| x == k);
    if want("1") { item1(r, c, &real); }
    if want("2") { item2(r, c, &real); }
    if want("3") { item3(r, c, &real); }
    if want("4") { item4(r, c, &real); }
    if want("6") { item6(r, c, &real); }
    if want("8") { item8(r, c, &real); }
    if want("10") { item10(r, c, &real); }
    if want("admin") { extra_admin(r, c); }
    if want("misc") { extra_misc(r, c, &real); }
    if want("5") { super::rt2b::matrix(r, c, fixtures); }
    if want("7") { super::rt2b::fuzz(r, c, fixtures); }
    println!("==================== END RED TEAM 2 ====================");
    let _ = contribute_from;
}
