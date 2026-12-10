//! Open vaults (DESIGN.md §10): Contribute and its receipts, exact refunds, payouts with contributions, the
//! races, canonical bounty accounts, the treasury's Sweep, the real $LEAN mint's bytes, and a long random run
//! against a model.

use super::*;

pub fn contribute_sol_ix(c: &Chain, who: &Address, bounty: &Address, receipt: &Address, config: &Address, amount: u64) -> Instruction {
    let mut d = vec![8u8];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: c.market, accounts: vec![meta(*who, true, true), meta(*bounty, false, true), meta(*receipt, false, true), meta(*config, false, false), meta(SYSTEM, false, false)], data: d }
}
pub fn contribute_lean_ix(c: &Chain, who: &Address, b: &Bounty, receipt: &Address, config: &Address, from: &Address, mint: &Address, amount: u64) -> Instruction {
    let mut d = vec![8u8];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: c.market,
        accounts: vec![meta(*who, true, false), meta(b.key, false, true), meta(*receipt, false, true), meta(*config, false, false), meta(*from, false, true),
            meta(b.vault, false, true), meta(*mint, false, false), meta(TOKEN_2022, false, false)],
        data: d,
    }
}
pub fn refund_contribution_ix(c: &Chain, bounty: &Address, receipt: &Address, contributor: &Address) -> Instruction {
    Instruction { program_id: c.market, accounts: vec![meta(*bounty, false, true), meta(*receipt, false, true), meta(*contributor, false, true)], data: vec![9] }
}
pub fn refund_contribution_lean_ix(c: &Chain, b: &Bounty, receipt: &Address, contributor: &Address, to: &Address, mint: &Address) -> Instruction {
    Instruction {
        program_id: c.market,
        accounts: vec![meta(b.key, false, true), meta(*receipt, false, true), meta(*contributor, false, true), meta(*to, false, true), meta(b.vault, false, true),
            meta(b.vault_auth, false, false), meta(*mint, false, false), meta(TOKEN_2022, false, false)],
        data: vec![9],
    }
}
/// The canonical bounty address of a statement: the seeds `["cbt1", sha256(config ‖ kind ‖ the four hashes)]`.
pub fn canonical(c: &Chain, config: &Address, kind: u8, hashes: &[[u8; 32]; 4]) -> (Address, u8) {
    // sha256(base ‖ seed ‖ program), seed = sha256(kind ‖ the four hashes) with each byte's top bit cleared: no bump
    let mut seed = sha(&[&[kind], &hashes[0], &hashes[1], &hashes[2], &hashes[3]]);
    for b in seed.iter_mut() { *b &= 0x7f; }
    (Address::from(sha(&[canon_base(c, config).0.as_ref(), &seed, c.market.as_ref()])), 0)
}
#[allow(dead_code)]
fn canonical_old(c: &Chain, config: &Address, kind: u8, hashes: &[[u8; 32]; 4]) -> (Address, u8) {
    let h = sha(&[config.as_ref(), &[kind], &hashes[0], &hashes[1], &hashes[2], &hashes[3]]);
    Address::find_program_address(&[b"cbt1", &h], &c.market)
}
pub fn post_canonical_sol_ix(c: &Chain, sponsor: &Address, config: &Address, hashes: &[[u8; 32]; 4]) -> Instruction {
    let (bounty, bump) = canonical(c, config, 0, hashes);
    Instruction { program_id: c.market, accounts: vec![meta(*sponsor, true, false), meta(bounty, false, true), meta(*config, false, false), meta(SYSTEM, false, false), meta(canon_base(c, config).0, false, false)],
        data: post_data_of(0, 0, 0, hashes, bump) }
}
pub fn sweep_ix(c: &Chain, t: &Treasury, from: &Address, mint: &Address) -> Instruction {
    Instruction { program_id: c.treasury, accounts: vec![meta(t.tconfig, false, false), meta(t.auth, false, false), meta(*from, false, true), meta(t.lean_acct, false, true),
        meta(*mint, false, false), meta(TOKEN_2022, false, false)], data: vec![4] }
}

/// A contribution as the app sends it: for a new receipt, System createAccount (the contributor pays its rent) and
/// Contribute in one transaction; for an existing one, Contribute alone. Answers the receipt's address.
pub fn contribute(c: &mut Chain, m: &Market, b: &Bounty, who: &Keypair, receipt: Option<Address>, amount: u64) -> Result<Address, String> {
    contribute_from(c, m, b, who, receipt, amount, None)
}
/// The same, a $LEAN amount from the token account `from` (default: the contributor's associated one).
pub fn contribute_from(c: &mut Chain, m: &Market, b: &Bounty, who: &Keypair, receipt: Option<Address>, amount: u64, from: Option<Address>) -> Result<Address, String> {
    let w = who.pubkey();
    let lean = b.vault != Address::default();
    let from = from.unwrap_or(Chain::ata_address(&TOKEN_2022, &m.mint, &w));
    let ix = |c: &Chain, r: &Address| if lean { contribute_lean_ix(c, &w, b, r, &m.config, &from, &m.mint, amount) } else { contribute_sol_ix(c, &w, &b.key, r, &m.config, amount) };
    match receipt {
        Some(r) => { let ix = ix(c, &r); c.send(&[ix], &[who]).map(|_| r) }
        None => {
            let kp = Keypair::new();
            let ixs = [c.create_account(&w, &kp.pubkey(), RECEIPT, &c.market), ix(c, &kp.pubkey())];
            c.send(&ixs, &[who, &kp]).map(|_| kp.pubkey())
        }
    }
}
/// A wallet with a $LEAN account holding `amount`.
pub fn lean_wallet(c: &mut Chain, m: &Market, amount: u64) -> (Keypair, Address) {
    let w = c.wallet();
    let a = c.ata(&TOKEN_2022, &m.mint, &w.pubkey());
    if amount > 0 { c.give(&a, amount); }
    (w, a)
}
impl Chain {
    /// Adds `amount` to a token account's balance in place (the real $LEAN mint has no mint authority).
    pub fn give(&mut self, acct: &Address, amount: u64) {
        let mut a = self.account(acct);
        let v = u64::from_le_bytes(a.data[64..72].try_into().unwrap()) + amount;
        a.data[64..72].copy_from_slice(&v.to_le_bytes());
        self.svm.set_account(*acct, a).unwrap();
    }
    fn gone(&self, a: &Address) -> bool { self.svm.get_account(a).map(|x| x.lamports == 0 && x.data.iter().all(|b| *b == 0)).unwrap_or(true) }
}
fn receipts(c: &Chain, b: &Address) -> u64 { c.u64_at(b, 448) }
fn contributed(c: &Chain, b: &Address) -> u64 { c.u64_at(b, 456) }
fn state(c: &Chain, b: &Address) -> u8 { c.data(b)[8] }

// ---------------------------------------------------------------- config

fn config_tests(r: &mut Report, c: &mut Chain, fixtures: &std::path::Path) {
    let admin = c.wallet();
    let checker = c.wallet().pubkey();
    let fee = Address::new_unique();
    let mint = c.lean_mint();
    let p = c.payer.pubkey();
    let try_terms = |c: &mut Chain, terms: [u64; 3]| {
        let k = Keypair::new();
        let mut ix = init_config_ix(c, &admin.pubkey(), &k.pubkey(), &checker, &fee, &mint, DELAY, GRACE);
        for (i, v) in terms.iter().enumerate() { ix.data[17 + 8 * i..25 + 8 * i].copy_from_slice(&v.to_le_bytes()); }
        let create = c.create_account(&p, &k.pubkey(), CONFIG, &c.market);
        c.send(&[create, ix], &[&admin, &k])
    };
    r.refused("InitConfig: term 0", try_terms(c, [MIN_SOL, MIN_LEAN, 0]), &custom(14));
    r.refused("InitConfig: term over two years", try_terms(c, [MIN_SOL, MIN_LEAN, 63_158_401]), &custom(14));
    r.ok("InitConfig: term two years, minimums 0", try_terms(c, [0, 0, 63_158_400]));
    let k = Keypair::new();
    let mut ix = init_config_ix(c, &admin.pubkey(), &k.pubkey(), &checker, &fee, &mint, DELAY, GRACE);
    ix.data.pop();
    r.refused("InitConfig: data one byte short", c.send(&[ix], &[&admin, &k]), "InvalidInstructionData");
    // the mint's rules: each bad mint is the good one's image with one thing changed
    let try_mint = |c: &mut Chain, change: &dyn Fn(&mut Vec<u8>)| {
        let bad = Address::new_unique();
        let mut acc = c.account(&mint);
        change(&mut acc.data);
        c.svm.set_account(bad, acc).unwrap();
        let k = Keypair::new();
        let create = c.create_account(&p, &k.pubkey(), CONFIG, &c.market);
        let ix = init_config_ix(c, &admin.pubkey(), &k.pubkey(), &checker, &fee, &bad, DELAY, GRACE);
        c.send(&[create, ix], &[&admin, &k])
    };
    r.refused("InitConfig: a mint with a freeze authority", try_mint(c, &|d| { d[46] = 1; d[50..82].copy_from_slice(&[7; 32]); }), &custom(20));
    for (t, name) in [(1u16, "transfer fee"), (3, "mint close authority"), (9, "non-transferable"), (12, "permanent delegate"), (14, "transfer hook"), (17, "confidential mint burn"), (24, "scaled amount"), (26, "pausable"), (999, "an unknown one")] {
        r.refused(&format!("InitConfig: a mint whose first extension is {name} ({t})"), try_mint(c, &|d| d[166..168].copy_from_slice(&t.to_le_bytes())), &custom(20));
    }
    r.refused("InitConfig: a mint whose second extension is a transfer hook", try_mint(c, &|d| {
        let l = u16::from_le_bytes([d[168], d[169]]) as usize;
        d[170 + l..172 + l].copy_from_slice(&14u16.to_le_bytes());
    }), &custom(20));
    r.ok("InitConfig: the same image unchanged", try_mint(c, &|_| {}));
    // the real mint's bytes, read from mainnet
    load_fixture(c, fixtures, &LEAN);
    let d = c.data(&LEAN);
    let k = Keypair::new();
    let create = c.create_account(&p, &k.pubkey(), CONFIG, &c.market);
    let ix = init_config_ix(c, &admin.pubkey(), &k.pubkey(), &checker, &fee, &LEAN, DELAY, GRACE);
    let res = c.send(&[create, ix], &[&admin, &k]);
    r.check("InitConfig: mainnet's $LEAN mint (its bytes: Token-2022, 6 decimals, no mint or freeze authority, extensions 18 and 19) is accepted",
        res.is_ok() && d[44] == 6 && d[0..4] == [0; 4] && d[46..50] == [0; 4] && extensions(&d) == vec![18, 19] && c.data(&k.pubkey())[136] == 6, format!("{res:?} {:?}", extensions(&d)));
    // SetConfig changes the minimums and the term
    let config = make_config(c, &admin, &checker, &fee, &mint).unwrap().pubkey();
    let mut ix = set_config_ix(c, &admin.pubkey(), &config, &admin.pubkey(), &checker, &fee, DELAY, GRACE);
    ix.data[17..25].copy_from_slice(&5u64.to_le_bytes());
    ix.data[25..33].copy_from_slice(&6u64.to_le_bytes());
    ix.data[33..41].copy_from_slice(&7u64.to_le_bytes());
    r.ok("SetConfig: new minimums and term", c.send(&[ix.clone()], &[&admin]));
    r.check("SetConfig: they are recorded", c.u64_at(&config, 200) == 5 && c.u64_at(&config, 208) == 6 && c.u64_at(&config, 216) == 7, String::new());
    ix.data[33..41].copy_from_slice(&0u64.to_le_bytes());
    r.refused("SetConfig: term 0", c.send(&[ix], &[&admin]), &custom(14));
}

pub const LEAN: Address = address!("B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111");
pub fn load_fixture(c: &mut Chain, dir: &std::path::Path, addr: &Address) {
    let text = std::fs::read_to_string(dir.join(format!("{addr}.txt"))).unwrap_or_else(|e| panic!("fixture {addr}: {e}"));
    let field = |k: &str| text.lines().find_map(|l| l.strip_prefix(&format!("{k}="))).unwrap_or_else(|| panic!("fixture {addr}: no {k}")).to_string();
    let hex = field("data");
    let data: Vec<u8> = (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect();
    c.svm.set_account(*addr, Account { lamports: field("lamports").parse().unwrap(), data, owner: field("owner").parse().unwrap(), ..Default::default() }).unwrap();
}

// ---------------------------------------------------------------- Contribute (SOL)

fn contribute_tests(r: &mut Report, c: &mut Chain) {
    let m = market(c, None);
    let t = c.now();
    let sponsor = c.wallet();
    let b = post_sol(c, &m, sponsor, t + 10 * DAY, SOL).unwrap();
    let alice = c.wallet();
    let a = alice.pubkey();
    let before = c.lamports(&a);
    let kp = Keypair::new();
    let ix = contribute_sol_ix(c, &a, &b.key, &kp.pubkey(), &m.config, 3 * SOL);
    c.record_ix("ContributeSol", &ix, &format!("{{\"contributor\":\"{a}\",\"bounty\":\"{}\",\"receipt\":\"{}\",\"config\":\"{}\",\"amount\":{}}}", b.key, kp.pubkey(), m.config, 3 * SOL));
    let res = c.send(&[c.create_account(&a, &kp.pubkey(), RECEIPT, &c.market), ix], &[&alice, &kp]);
    let ra = kp.pubkey();
    r.ok("Contribute SOL: createAccount (the receipt) + Contribute in one transaction", res);
    let d = c.data(&ra);
    r.check("Contribute SOL: the receipt records its magic, the bounty, the contributor and the amount",
        d.len() == 80 && c.u64_at(&ra, 0) == 0x31545043524d504c && c.key_at(&ra, 8) == b.key && c.key_at(&ra, 40) == a && c.u64_at(&ra, 72) == 3 * SOL, String::new());
    r.check("Contribute SOL: the bounty counts one receipt and 3 SOL contributed, and holds rent + reward + 3 SOL; the contributor paid 3 SOL and the receipt's rent",
        receipts(c, &b.key) == 1 && contributed(c, &b.key) == 3 * SOL && c.lamports(&b.key) == rent(BOUNTY) + 4 * SOL && before - c.lamports(&a) == 3 * SOL + rent(RECEIPT),
        format!("{} {}", receipts(c, &b.key), contributed(c, &b.key)));
    c.record_account("receipt", &ra);
    c.record_account("bountySolFunded", &b.key);
    r.ok("Contribute SOL: a second contribution to the same receipt", contribute(c, &m, &b, &alice, Some(ra), SOL).map(|_| vec![]));
    r.check("Contribute SOL: the receipt holds the sum; still one receipt", c.u64_at(&ra, 72) == 4 * SOL && receipts(c, &b.key) == 1 && contributed(c, &b.key) == 4 * SOL, String::new());
    let bob = c.wallet();
    let rb = contribute(c, &m, &b, &bob, None, MIN_SOL);
    r.ok("Contribute SOL: another wallet, exactly the minimum", rb.as_ref().map(|_| vec![]).map_err(|e| e.clone()));
    let rb = rb.unwrap();
    r.check("Contribute SOL: two receipts", receipts(c, &b.key) == 2 && contributed(c, &b.key) == 4 * SOL + MIN_SOL, String::new());
    r.ok("Contribute SOL: the sponsor contributes too (a receipt of its own)", { let s = b.sponsor.insecure_clone(); contribute(c, &m, &b, &s, None, SOL) }.map(|_| vec![]));
    // refusals
    r.refused("Contribute: below the minimum", contribute(c, &m, &b, &bob, Some(rb), MIN_SOL - 1).map(|_| vec![]), &custom(18));
    r.refused("Contribute: amount 0", contribute(c, &m, &b, &bob, Some(rb), 0).map(|_| vec![]), &custom(18));
    let mut ix = contribute_sol_ix(c, &bob.pubkey(), &b.key, &rb, &m.config, SOL);
    ix.accounts[0].is_signer = false;
    r.refused("Contribute: the contributor did not sign", c.send(&[ix], &[]), "MissingRequiredSignature");
    r.refused("Contribute: into another contributor's receipt", contribute(c, &m, &b, &bob, Some(ra), SOL).map(|_| vec![]), &custom(19));
    let sponsor2 = c.wallet();
    let b2 = post_sol(c, &m, sponsor2, t + 10 * DAY, SOL).unwrap();
    r.refused("Contribute: with a receipt of another bounty", contribute(c, &m, &b2, &bob, Some(rb), SOL).map(|_| vec![]), &custom(19));
    let kp = Keypair::new();
    let ixs = [c.create_account(&bob.pubkey(), &kp.pubkey(), RECEIPT, &SYSTEM), contribute_sol_ix(c, &bob.pubkey(), &b.key, &kp.pubkey(), &m.config, SOL)];
    r.refused("Contribute: a receipt the market does not own", c.send(&ixs, &[&bob, &kp]), "IllegalOwner");
    let kp = Keypair::new();
    let ixs = [c.create_account(&bob.pubkey(), &kp.pubkey(), RECEIPT + 8, &c.market), contribute_sol_ix(c, &bob.pubkey(), &b.key, &kp.pubkey(), &m.config, SOL)];
    r.refused("Contribute: a receipt of the wrong size", c.send(&ixs, &[&bob, &kp]), "InvalidAccountData");
    let junk = Address::new_unique();
    c.svm.set_account(junk, Account { lamports: rent(RECEIPT), data: { let mut d = vec![0u8; RECEIPT]; d[0] = 9; d }, owner: c.market, ..Default::default() }).unwrap();
    r.refused("Contribute: a receipt with another magic", contribute(c, &m, &b, &bob, Some(junk), SOL).map(|_| vec![]), &custom(19));
    r.refused("Contribute: the bounty as the receipt", contribute(c, &m, &b, &bob, Some(b.key), SOL).map(|_| vec![]), "InvalidAccountData");
    r.refused("Contribute: a bounty of 464 bytes passed as the receipt", contribute(c, &m, &b, &bob, Some(b2.key), SOL).map(|_| vec![]), "InvalidAccountData");
    let m2 = market(c, None);
    r.refused("Contribute: through another config", c.send(&[contribute_sol_ix(c, &bob.pubkey(), &b.key, &rb, &m2.config, SOL)], &[&bob]), &custom(7));
    let mut ix = contribute_sol_ix(c, &bob.pubkey(), &b.key, &rb, &m.config, SOL);
    ix.accounts[4] = meta(TOKEN, false, false);
    r.refused("Contribute: account 4 not the System program", c.send(&[ix], &[&bob]), "IncorrectProgramId");
    let mut ix = contribute_sol_ix(c, &bob.pubkey(), &b.key, &rb, &m.config, SOL);
    ix.data.push(0);
    r.refused("Contribute: data one byte long", c.send(&[ix], &[&bob]), "InvalidInstructionData");
    let poor = Keypair::new();
    c.fund(&poor.pubkey(), SOL / 2);
    let kp = Keypair::new();
    let ixs = [c.create_account(&poor.pubkey(), &kp.pubkey(), RECEIPT, &c.market), contribute_sol_ix(c, &poor.pubkey(), &b.key, &kp.pubkey(), &m.config, SOL)];
    r.refused("Contribute: more than the contributor has: nothing is recorded", c.send(&ixs, &[&poor, &kp]), "");
    r.check("Contribute: the refusals changed nothing", receipts(c, &b.key) == 3 && contributed(c, &b.key) == 5 * SOL + MIN_SOL && c.lamports(&b.key) == rent(BOUNTY) + 6 * SOL + MIN_SOL, String::new());
    // a $LEAN account list on a SOL bounty, and the reverse
    let (lw, la) = lean_wallet(c, &m, 10_000_000);
    let fake = Bounty { key: b.key, sponsor: Keypair::new(), vault: m.fee_vault, vault_auth: m.fee_vault, bump: 0, refund_to: la, refund_owner: la };
    r.refused("Contribute: a SOL bounty with the $LEAN accounts", contribute(c, &m, &fake, &lw, None, 2_000_000).map(|_| vec![]), "NotEnoughAccountKeys");
    // no way out before the end
    r.refused("RefundContribution: an open bounty before expiry", c.send(&[refund_contribution_ix(c, &b.key, &ra, &a)], &[]), &custom(4));
    let mut ix = refund_contribution_ix(c, &b.key, &ra, &a);
    ix.accounts[2].is_signer = true;
    r.refused("RefundContribution: signed by the contributor, before expiry: still refused", c.send(&[ix], &[&alice]), &custom(4));
    r.refused("Refund: the sponsor cannot cancel a bounty that has a receipt", c.send(&[refund_sol_ix(c, &b.key, &b.sponsor.pubkey(), true)], &[&b.sponsor]), &custom(21));
    // expiry closes contributions
    c.set_now(t + 10 * DAY - 1);
    r.ok("Contribute: in the last second before expiry", contribute(c, &m, &b, &bob, Some(rb), MIN_SOL).map(|_| vec![]));
    c.set_now(t + 10 * DAY);
    r.refused("Contribute: at expiry", contribute(c, &m, &b, &bob, Some(rb), MIN_SOL).map(|_| vec![]), &custom(3));
    r.refused("RefundContribution: between expiry and expiry + grace", c.send(&[refund_contribution_ix(c, &b.key, &ra, &a)], &[]), &custom(4));
    c.set_now(t);
    // a receipt closed and used again in one transaction would vanish with its record: refused
    let sponsor3 = c.wallet();
    let b3 = post_sol(c, &m, sponsor3, t + DAY, SOL).unwrap();
    let carol = c.wallet();
    let rc = contribute(c, &m, &b3, &carol, None, SOL).unwrap();
    c.set_now(t + DAY + GRACE);
    let b4 = { let w = c.wallet(); post_sol(c, &m, w, t + 30 * DAY, SOL).unwrap() };
    let ixs = [refund_contribution_ix(c, &b3.key, &rc, &carol.pubkey()), contribute_sol_ix(c, &carol.pubkey(), &b4.key, &rc, &m.config, SOL)];
    r.refused("Contribute: with a receipt account closed earlier in the same transaction", c.send(&ixs, &[&carol]), &custom(19));
    c.set_now(t);
}

// ---------------------------------------------------------------- refunds (SOL)

/// Five contributors (one twice, one of them the sponsor), a plain top-up; the bounty expires; every receipt is
/// refunded by a stranger, the sponsor's part by a stranger, in the order `sponsor_first` says.
fn refund_case(r: &mut Report, c: &mut Chain, m: &Market, sponsor_first: bool) {
    let tag = if sponsor_first { "sponsor first" } else { "receipts first" };
    let t = c.now();
    let sponsor = c.wallet();
    let s = sponsor.pubkey();
    let s0 = c.lamports(&s);
    let b = post_sol(c, m, sponsor, t + DAY, 2 * SOL).unwrap();
    let top = c.wallet();
    let ix = c.transfer(&top.pubkey(), &b.key, 123_456_789);
    c.send(&[ix], &[&top]).unwrap();
    let people: Vec<Keypair> = (0..4).map(|_| c.wallet()).collect();
    let amounts = [SOL, 2 * SOL + 1, MIN_SOL, 777_777_777];
    let start: Vec<u64> = people.iter().map(|k| c.lamports(&k.pubkey())).collect();
    let mut rs: Vec<Address> = vec![];
    for (k, a) in people.iter().zip(amounts) { rs.push(contribute(c, m, &b, k, None, a).unwrap()); }
    contribute(c, m, &b, &people[1], Some(rs[1]), 5 * SOL).unwrap();
    let rsp = { let k = b.sponsor.insecure_clone(); contribute(c, m, &b, &k, None, SOL).unwrap() };
    let total: u64 = amounts.iter().sum::<u64>() + 5 * SOL + SOL;
    r.check(&format!("refunds ({tag}): five receipts, the vault holds rent + the sponsor's 2 SOL + the top-up + every contribution"),
        receipts(c, &b.key) == 5 && contributed(c, &b.key) == total && c.lamports(&b.key) == rent(BOUNTY) + 2 * SOL + 123_456_789 + total, String::new());
    let prover = c.wallet();
    submit(c, &b, &prover, &prover.pubkey()).unwrap();
    c.set_now(t + DAY + GRACE - 1);
    r.refused(&format!("refunds ({tag}): a receipt one second before expiry + grace"), c.send(&[refund_contribution_ix(c, &b.key, &rs[0], &people[0].pubkey())], &[]), &custom(4));
    c.set_now(t + DAY + GRACE);
    let x = c.wallet().pubkey();
    r.refused(&format!("refunds ({tag}): a receipt paid to another account than its contributor"), c.send(&[refund_contribution_ix(c, &b.key, &rs[0], &x)], &[]), &custom(7));
    r.refused(&format!("refunds ({tag}): a receipt paid to another contributor"), c.send(&[refund_contribution_ix(c, &b.key, &rs[0], &people[1].pubkey())], &[]), &custom(7));
    let sponsor_part = |c: &mut Chain, r: &mut Report| {
        let before = c.lamports(&s);
        let res = c.send(&[refund_sol_ix(c, &b.key, &s, false)], &[]);
        r.check(&format!("refunds ({tag}): Refund by a stranger pays the sponsor its 2 SOL and the top-up, nothing of the receipts; the bounty is REFUNDING"),
            res.is_ok() && c.lamports(&s) - before == 2 * SOL + 123_456_789 && state(c, &b.key) == 3, format!("{res:?}"));
        let before = c.lamports(&s);
        let res = c.send(&[refund_sol_ix(c, &b.key, &s, false)], &[]);
        r.check(&format!("refunds ({tag}): Refund again while receipts are left pays nothing more"), res.is_ok() && c.lamports(&s) == before && state(c, &b.key) == 3, format!("{res:?}"));
    };
    if sponsor_first { sponsor_part(c, r); }
    let mut left = total;
    for (i, k) in people.iter().enumerate() {
        let want = amounts[i] + if i == 1 { 5 * SOL } else { 0 };
        let vault = c.lamports(&b.key);
        let ix = refund_contribution_ix(c, &b.key, &rs[i], &k.pubkey());
        if i == 0 && sponsor_first { c.record_ix("RefundContributionSol", &ix, &format!("{{\"bounty\":\"{}\",\"receipt\":\"{}\",\"contributor\":\"{}\"}}", b.key, rs[i], k.pubkey())); }
        let res = c.send(&[ix], &[]);
        left -= want;
        r.check(&format!("refunds ({tag}): receipt {i}, sent by a stranger: the contributor is back at its starting balance to the lamport (its {want} and the receipt's rent), the receipt gone"),
            res.is_ok() && c.lamports(&k.pubkey()) == start[i] && c.gone(&rs[i]) && vault - c.lamports(&b.key) == want && contributed(c, &b.key) == left && receipts(c, &b.key) == 4 - i as u64, format!("{res:?}"));
    }
    r.refused(&format!("refunds ({tag}): a receipt refunded twice"), c.send(&[refund_contribution_ix(c, &b.key, &rs[0], &people[0].pubkey())], &[]), "");
    if !sponsor_first {
        r.check(&format!("refunds ({tag}): the bounty is still OPEN (expired) with the sponsor's part and one receipt"), state(c, &b.key) == 1 && receipts(c, &b.key) == 1, String::new());
        sponsor_part(c, r);
    }
    let res = c.send(&[refund_contribution_ix(c, &b.key, &rsp, &s)], &[]);
    r.check(&format!("refunds ({tag}): the sponsor's own receipt"), res.is_ok() && receipts(c, &b.key) == 0 && contributed(c, &b.key) == 0 && c.lamports(&b.key) == rent(BOUNTY), format!("{res:?}"));
    let res = c.send(&[refund_sol_ix(c, &b.key, &s, false)], &[]);
    r.check(&format!("refunds ({tag}): the last Refund closes the bounty; the sponsor is back at its starting balance plus the top-up"),
        res.is_ok() && c.gone(&b.key) && c.lamports(&s) == s0 + 123_456_789, format!("{res:?} {} {}", c.lamports(&s), s0));
}

// ---------------------------------------------------------------- payout with contributions, and the races

fn payout_tests(r: &mut Report, c: &mut Chain) {
    let m = market(c, None);
    let t = c.now();
    let sponsor = c.wallet();
    let s = sponsor.pubkey();
    let s0 = c.lamports(&s);
    let b = post_sol(c, &m, sponsor, t + 10 * DAY, SOL).unwrap();
    let (alice, bob) = (c.wallet(), c.wallet());
    let (a0, b0) = (c.lamports(&alice.pubkey()), c.lamports(&bob.pubkey()));
    let ra = contribute(c, &m, &b, &alice, None, 3 * SOL + 7).unwrap();
    let prover = c.wallet();
    let winner = c.wallet().pubkey();
    let w0 = c.lamports(&winner);
    submit(c, &b, &prover, &winner).unwrap();
    // a contribution racing the Award: before it, it is in the payout; after it, it is refused and nothing moves
    let rb = contribute(c, &m, &b, &bob, None, SOL).unwrap();
    award(c, &m, &b, &winner, 0).unwrap();
    let before = c.lamports(&bob.pubkey());
    r.refused("race: a Contribute that lands after the Award", contribute(c, &m, &b, &bob, Some(rb), SOL).map(|_| vec![]), &custom(1));
    r.check("race: it moved nothing", c.lamports(&bob.pubkey()) == before && contributed(c, &b.key) == 4 * SOL + 7, String::new());
    r.refused("race: a receipt cannot be refunded while the bounty is AWARDED", c.send(&[refund_contribution_ix(c, &b.key, &ra, &alice.pubkey())], &[]), &custom(4));
    r.refused("race: nor the sponsor's part", c.send(&[refund_sol_ix(c, &b.key, &s, true)], &[&b.sponsor]), &custom(1));
    // veto: open again, receipts intact, contributions accepted again
    c.send(&[veto_ix(c, &m.admin.pubkey(), &m.config, &b.key)], &[&m.admin]).unwrap();
    r.check("veto: the bounty is OPEN again with its two receipts and their total", state(c, &b.key) == 1 && receipts(c, &b.key) == 2 && contributed(c, &b.key) == 4 * SOL + 7, String::new());
    r.ok("veto: a Contribute is accepted again", contribute(c, &m, &b, &bob, Some(rb), SOL).map(|_| vec![]));
    award(c, &m, &b, &winner, 0).unwrap();
    c.set_now(c.now() + DELAY - 1);
    r.refused("Release with contributions: one second before the veto window ends", c.send(&[release_sol_ix(c, &b.key, &winner, &m.fee_vault, &s)], &[]), &custom(4));
    c.set_now(c.now() + 1);
    let fee0 = c.lamports(&m.fee_vault);
    let escrow = SOL + 3 * SOL + 7 + 2 * SOL;
    let res = c.send(&[release_sol_ix(c, &b.key, &winner, &m.fee_vault, &s)], &[]);
    r.check("Release with contributions: the winner gets the whole vault less ⌊vault/20⌋, the fee vault that; the bounty stays, PAID, with its rent and its two receipts",
        res.is_ok() && c.lamports(&winner) - w0 == escrow - escrow / 20 && c.lamports(&m.fee_vault) - fee0 == escrow / 20
            && state(c, &b.key) == 4 && c.lamports(&b.key) == rent(BOUNTY) && receipts(c, &b.key) == 2 && contributed(c, &b.key) == 0, format!("{res:?}"));
    c.record_account("bountyPaid", &b.key);
    r.refused("PAID: Release again", c.send(&[release_sol_ix(c, &b.key, &winner, &m.fee_vault, &s)], &[]), &custom(2));
    r.refused("PAID: Contribute", contribute(c, &m, &b, &bob, Some(rb), SOL).map(|_| vec![]), &custom(1));
    r.refused("PAID: Submit", submit(c, &b, &prover, &winner), &custom(1));
    r.refused("PAID: Award", award(c, &m, &b, &winner, 0), &custom(1));
    r.refused("PAID: Veto", c.send(&[veto_ix(c, &m.admin.pubkey(), &m.config, &b.key)], &[&m.admin]), &custom(2));
    let res = c.send(&[refund_sol_ix(c, &b.key, &s, false)], &[]);
    r.check("PAID: Refund while receipts are left moves nothing", res.is_ok() && c.lamports(&b.key) == rent(BOUNTY) && state(c, &b.key) == 4, format!("{res:?}"));
    let res = c.send(&[refund_contribution_ix(c, &b.key, &ra, &alice.pubkey())], &[]);
    r.check("PAID: a receipt is closed by anyone: its rent back to the contributor, who is out exactly the contribution",
        res.is_ok() && a0 - c.lamports(&alice.pubkey()) == 3 * SOL + 7 && c.gone(&ra) && c.lamports(&b.key) == rent(BOUNTY), format!("{res:?}"));
    // a stray transfer to a paid bounty goes to the sponsor at the close
    c.fund(&b.key, 5000);
    c.send(&[refund_contribution_ix(c, &b.key, &rb, &bob.pubkey())], &[]).unwrap();
    let res = c.send(&[refund_sol_ix(c, &b.key, &s, false)], &[]);
    r.check("PAID: after the last receipt, Refund closes the bounty: rent (and a stray 5000 lamports) to the sponsor, who is out exactly its 1 SOL",
        res.is_ok() && c.gone(&b.key) && c.lamports(&s) == s0 - SOL + 5000 && b0 - c.lamports(&bob.pubkey()) == 2 * SOL, format!("{res:?}"));

    // an award in the last second of the grace period, vetoed after it: the bounty is refundable at once
    let sponsor = c.wallet();
    let t = c.now();
    let b = post_sol(c, &m, sponsor, t + DAY, SOL).unwrap();
    let ra = contribute(c, &m, &b, &alice, None, SOL).unwrap();
    submit(c, &b, &prover, &winner).unwrap();
    c.set_now(t + DAY + GRACE - 1);
    award(c, &m, &b, &winner, 0).unwrap();
    c.set_now(t + DAY + GRACE + 10);
    r.refused("late award: no refund while it stands", c.send(&[refund_contribution_ix(c, &b.key, &ra, &alice.pubkey())], &[]), &custom(4));
    c.send(&[veto_ix(c, &m.admin.pubkey(), &m.config, &b.key)], &[&m.admin]).unwrap();
    r.refused("late award, vetoed: it cannot be awarded again (past expiry + grace)", award(c, &m, &b, &winner, 0), &custom(3));
    r.ok("late award, vetoed: the receipt is refunded", c.send(&[refund_contribution_ix(c, &b.key, &ra, &alice.pubkey())], &[]));
    let before = c.lamports(&b.sponsor.pubkey());
    let res = c.send(&[refund_sol_ix(c, &b.key, &b.sponsor.pubkey(), false)], &[]);
    r.check("late award, vetoed: and the sponsor, the bounty closed", res.is_ok() && c.gone(&b.key) && c.lamports(&b.sponsor.pubkey()) - before == SOL + rent(BOUNTY), format!("{res:?}"));

    // a checker that awards the moment a contribution lands still waits out the veto window: no instant drain
    let sponsor = c.wallet();
    let t = c.now();
    let b = post_sol(c, &m, sponsor, t + 10 * DAY, 0).unwrap();
    contribute(c, &m, &b, &alice, None, 5 * SOL).unwrap();
    let thief = c.wallet();
    submit(c, &b, &thief, &thief.pubkey()).unwrap();
    award(c, &m, &b, &thief.pubkey(), 0).unwrap();
    r.refused("a stolen checker key: award and Release in one moment", c.send(&[release_sol_ix(c, &b.key, &thief.pubkey(), &m.fee_vault, &b.sponsor.pubkey())], &[]), &custom(4));
    c.set_now(t + DELAY - 1);
    r.ok("a stolen checker key: the admin vetoes within the window", c.send(&[veto_ix(c, &m.admin.pubkey(), &m.config, &b.key)], &[&m.admin]));
    r.check("a stolen checker key: the vault is whole", c.lamports(&b.key) == rent(BOUNTY) + 5 * SOL && contributed(c, &b.key) == 5 * SOL, String::new());

    // cancel: only with no receipt and no submission
    let sponsor = c.wallet();
    let b = post_sol(c, &m, sponsor, c.now() + 10 * DAY, SOL).unwrap();
    let before = c.lamports(&b.sponsor.pubkey());
    let res = c.send(&[refund_sol_ix(c, &b.key, &b.sponsor.pubkey(), true)], &[&b.sponsor]);
    r.check("cancel: a bounty with no receipt and no submission is closed in one call", res.is_ok() && c.gone(&b.key) && c.lamports(&b.sponsor.pubkey()) - before == SOL + rent(BOUNTY), format!("{res:?}"));
}

// ---------------------------------------------------------------- $LEAN vaults

fn lean_tests(r: &mut Report, c: &mut Chain, m: &Market, name: &str) {
    let t = c.now();
    let sponsor = c.wallet();
    let s = sponsor.pubkey();
    let src = c.ata(&TOKEN_2022, &m.mint, &s);
    c.give(&src, 50_000_000);
    // post with nothing minted by us: the sponsor's account already holds the reward
    let b = {
        let bounty = Keypair::new();
        let (vault_auth, bump) = Address::find_program_address(&[b"vlt1", bounty.pubkey().as_ref()], &c.market);
        let vault = Chain::ata_address(&TOKEN_2022, &m.mint, &vault_auth);
        let ixs = [c.create_account(&s, &bounty.pubkey(), BOUNTY, &c.market), c.create_ata(&TOKEN_2022, &m.mint, &vault_auth),
            post_lean_ix(c, &s, &bounty.pubkey(), &m.config, t + 10 * DAY, &s, &vault, &vault_auth, bump),
            c.transfer_checked(&TOKEN_2022, &src, &m.mint, &vault, &s, 20_000_000, 6)];
        let res = c.send(&ixs, &[&sponsor, &bounty]);
        r.ok(&format!("{name}: Post $LEAN with refund_owner = the sponsor (account 4 repeats account 0)"), res);
        Bounty { key: bounty.pubkey(), sponsor, vault, vault_auth, bump, refund_to: src, refund_owner: s }
    };
    let (alice, aa) = lean_wallet(c, m, 30_000_000);
    let (bob, ba) = lean_wallet(c, m, 30_000_000);
    let a = alice.pubkey();
    let lam0 = c.lamports(&a);
    let kp = Keypair::new();
    let ix = contribute_lean_ix(c, &a, &b, &kp.pubkey(), &m.config, &aa, &m.mint, 4_000_000);
    if name == "test $LEAN" { c.record_ix("ContributeLean", &ix, &format!("{{\"contributor\":\"{a}\",\"bounty\":\"{}\",\"receipt\":\"{}\",\"config\":\"{}\",\"from\":\"{aa}\",\"vault\":\"{}\",\"mint\":\"{}\",\"amount\":4000000}}", b.key, kp.pubkey(), m.config, b.vault, m.mint)); }
    let res = c.send(&[c.create_account(&a, &kp.pubkey(), RECEIPT, &c.market), ix], &[&alice, &kp]);
    let ra = kp.pubkey();
    r.check(&format!("{name}: Contribute $LEAN: 4 $LEAN from the contributor's account into the vault, recorded in a receipt"),
        res.is_ok() && c.balance(&b.vault) == 24_000_000 && c.balance(&aa) == 26_000_000 && c.u64_at(&ra, 72) == 4_000_000 && receipts(c, &b.key) == 1 && contributed(c, &b.key) == 4_000_000
            && lam0 - c.lamports(&a) == rent(RECEIPT), format!("{res:?}"));
    r.ok(&format!("{name}: Contribute $LEAN: again into the same receipt"), contribute(c, m, &b, &alice, Some(ra), 1_000_000).map(|_| vec![]));
    let rb = contribute(c, m, &b, &bob, None, MIN_LEAN).unwrap();
    r.refused(&format!("{name}: Contribute $LEAN: below the minimum"), contribute(c, m, &b, &bob, Some(rb), MIN_LEAN - 1).map(|_| vec![]), &custom(18));
    // from another's account, as its delegate: the token program would allow it, the market does not
    let mut d = vec![4u8];
    d.extend_from_slice(&10_000_000u64.to_le_bytes());
    let approve = Instruction { program_id: TOKEN_2022, accounts: vec![meta(aa, false, true), meta(bob.pubkey(), false, false), meta(a, true, false)], data: d };
    c.send(&[approve], &[&alice]).unwrap();
    r.refused(&format!("{name}: Contribute $LEAN: from another wallet's account as its delegate"), c.send(&[contribute_lean_ix(c, &bob.pubkey(), &b, &rb, &m.config, &aa, &m.mint, 2_000_000)], &[&bob]), &custom(7));
    let mut bad = contribute_lean_ix(c, &bob.pubkey(), &b, &rb, &m.config, &ba, &m.mint, 2_000_000);
    bad.accounts[5] = meta(aa, false, true);
    r.refused(&format!("{name}: Contribute $LEAN: into another account than the vault"), c.send(&[bad], &[&bob]), &custom(7));
    let mut bad = contribute_lean_ix(c, &bob.pubkey(), &b, &rb, &m.config, &ba, &m.mint, 2_000_000);
    bad.accounts[7] = meta(TOKEN, false, false);
    r.refused(&format!("{name}: Contribute $LEAN: SPL Token as the token program"), c.send(&[bad], &[&bob]), "IncorrectProgramId");
    let other = c.lean_mint();
    let mut bad = contribute_lean_ix(c, &bob.pubkey(), &b, &rb, &m.config, &ba, &m.mint, 2_000_000);
    bad.accounts[6] = meta(other, false, false);
    r.refused(&format!("{name}: Contribute $LEAN: another mint"), c.send(&[bad], &[&bob]), &custom(7));
    let sol_b = { let w = c.wallet(); post_sol(c, m, w, t + 10 * DAY, SOL).unwrap() };
    let fake = Bounty { key: b.key, sponsor: Keypair::new(), vault: Address::default(), vault_auth: Address::default(), bump: 0, refund_to: s, refund_owner: s };
    r.refused(&format!("{name}: Contribute: a $LEAN bounty with the SOL accounts"), contribute(c, m, &fake, &bob, None, SOL).map(|_| vec![]), "NotEnoughAccountKeys");
    let _ = sol_b;
    r.check(&format!("{name}: the vault holds the sponsor's 20 and the receipts' 6"), c.balance(&b.vault) == 26_000_000 && contributed(c, &b.key) == 6_000_000 && receipts(c, &b.key) == 2, String::new());

    // expiry: refunds into any $LEAN account the contributor owns
    let prover = c.wallet();
    let pa = c.ata(&TOKEN_2022, &m.mint, &prover.pubkey());
    submit(c, &b, &prover, &prover.pubkey()).unwrap();
    c.set_now(t + 10 * DAY + GRACE - 1);
    r.refused(&format!("{name}: RefundContribution $LEAN: one second early"), c.send(&[refund_contribution_lean_ix(c, &b, &ra, &a, &aa, &m.mint)], &[]), &custom(4));
    c.set_now(t + 10 * DAY + GRACE);
    r.refused(&format!("{name}: RefundContribution $LEAN: into an account the contributor does not own"), c.send(&[refund_contribution_lean_ix(c, &b, &ra, &a, &ba, &m.mint)], &[]), &custom(7));
    r.refused(&format!("{name}: RefundContribution $LEAN: with three accounts"), c.send(&[refund_contribution_ix(c, &b.key, &ra, &a)], &[]), "NotEnoughAccountKeys");
    let mut bad = refund_contribution_lean_ix(c, &b, &ra, &a, &aa, &m.mint);
    bad.accounts[4] = meta(ba, false, true);
    r.refused(&format!("{name}: RefundContribution $LEAN: another vault"), c.send(&[bad], &[]), &custom(7));
    let mut bad = refund_contribution_lean_ix(c, &b, &ra, &a, &aa, &m.mint);
    bad.accounts[7] = meta(TOKEN, false, false);
    r.refused(&format!("{name}: RefundContribution $LEAN: SPL Token as the token program"), c.send(&[bad], &[]), "IncorrectProgramId");
    // the contributor closed its account: anyone makes it another one, and the refund goes there
    let mut d = vec![3u8];
    d.extend_from_slice(&c.balance(&aa).to_le_bytes());
    let empty = Instruction { program_id: TOKEN_2022, accounts: vec![meta(aa, false, true), meta(ba, false, true), meta(a, true, false)], data: d };
    let close = Instruction { program_id: TOKEN_2022, accounts: vec![meta(aa, false, true), meta(a, false, true), meta(a, true, false)], data: vec![9] };
    c.send(&[empty, close], &[&alice]).unwrap();
    r.refused(&format!("{name}: RefundContribution $LEAN: into the contributor's closed account"), c.send(&[refund_contribution_lean_ix(c, &b, &ra, &a, &aa, &m.mint)], &[]), &custom(7));
    // (a plain token account of the contributor's, made by a stranger: not the associated one)
    let fresh = Keypair::new();
    let mut init = vec![18u8];
    init.extend_from_slice(a.as_ref());
    let ixs = [c.create_account(&c.payer.pubkey(), &fresh.pubkey(), 165, &TOKEN_2022),
        Instruction { program_id: TOKEN_2022, accounts: vec![meta(fresh.pubkey(), false, true), meta(m.mint, false, false)], data: init }];
    c.send(&ixs, &[&fresh]).unwrap();
    let lam = c.lamports(&a);
    let ix = refund_contribution_lean_ix(c, &b, &ra, &a, &fresh.pubkey(), &m.mint);
    if name == "test $LEAN" { c.record_ix("RefundContributionLean", &ix, &format!("{{\"bounty\":\"{}\",\"receipt\":\"{ra}\",\"contributor\":\"{a}\",\"to\":\"{}\",\"vault\":\"{}\",\"vaultAuth\":\"{}\",\"mint\":\"{}\"}}", b.key, fresh.pubkey(), b.vault, b.vault_auth, m.mint)); }
    let res = c.send(&[ix], &[]);
    r.check(&format!("{name}: RefundContribution $LEAN: by a stranger into an account a stranger made for the contributor: exactly its 5 $LEAN, and the receipt's rent"),
        res.is_ok() && c.balance(&fresh.pubkey()) == 5_000_000 && c.lamports(&a) - lam == rent(RECEIPT) && c.gone(&ra) && c.balance(&b.vault) == 21_000_000 && contributed(c, &b.key) == 1_000_000, format!("{res:?}"));
    // the sponsor's part: into any account the refund owner owns; not into another's
    let mut bad = refund_lean_ix(c, &b, &m.mint, false);
    bad.accounts[2] = meta(ba, false, true);
    r.refused(&format!("{name}: Refund $LEAN: into an account the refund owner does not own"), c.send(&[bad], &[]), &custom(7));
    let lam = c.lamports(&s) + c.lamports(&b.key) + c.lamports(&b.vault);
    let res = c.send(&[refund_lean_ix(c, &b, &m.mint, false)], &[]);
    r.check(&format!("{name}: Refund $LEAN: the sponsor's 20 $LEAN back, the one receipt's amount left in the vault; REFUNDING; no lamports moved"),
        res.is_ok() && c.balance(&src) == 50_000_000 && c.balance(&b.vault) == 1_000_000 && state(c, &b.key) == 3 && c.lamports(&s) + c.lamports(&b.key) + c.lamports(&b.vault) == lam, format!("{res:?}"));
    let res = c.send(&[refund_contribution_lean_ix(c, &b, &rb, &bob.pubkey(), &ba, &m.mint)], &[]);
    r.check(&format!("{name}: RefundContribution $LEAN: the last receipt; the vault is empty"), res.is_ok() && c.balance(&b.vault) == 0 && receipts(c, &b.key) == 0, format!("{res:?}"));
    let res = c.send(&[refund_lean_ix(c, &b, &m.mint, false)], &[]);
    r.check(&format!("{name}: Refund $LEAN: the close: the vault closed, the bounty gone, both rents to the sponsor"),
        res.is_ok() && c.gone(&b.key) && c.gone(&b.vault) && c.lamports(&s) == lam, format!("{res:?}"));

    // payout with contributions: the whole vault to the winner, no fee; receipts closed afterwards in either form
    let sponsor = c.wallet();
    let t = c.now();
    let b = {
        let s = sponsor.pubkey();
        let src = c.ata(&TOKEN_2022, &m.mint, &s);
        c.give(&src, 9_000_000);
        let bounty = Keypair::new();
        let (vault_auth, bump) = Address::find_program_address(&[b"vlt1", bounty.pubkey().as_ref()], &c.market);
        let vault = Chain::ata_address(&TOKEN_2022, &m.mint, &vault_auth);
        let ixs = [c.create_account(&s, &bounty.pubkey(), BOUNTY, &c.market), c.create_ata(&TOKEN_2022, &m.mint, &vault_auth),
            post_lean_ix(c, &s, &bounty.pubkey(), &m.config, t + 10 * DAY, &s, &vault, &vault_auth, bump),
            c.transfer_checked(&TOKEN_2022, &src, &m.mint, &vault, &s, 9_000_000, 6)];
        c.send(&ixs, &[&sponsor, &bounty]).unwrap();
        Bounty { key: bounty.pubkey(), sponsor, vault, vault_auth, bump, refund_to: src, refund_owner: s }
    };
    let s = b.sponsor.pubkey();
    let (carol, _) = lean_wallet(c, m, 8_000_000);
    let rc = contribute(c, m, &b, &carol, None, 8_000_000).unwrap();
    let rb = contribute(c, m, &b, &bob, None, 2_000_000).unwrap();
    submit(c, &b, &prover, &prover.pubkey()).unwrap();
    award(c, m, &b, &prover.pubkey(), 0).unwrap();
    r.refused(&format!("{name}: Release $LEAN with contributions: before the veto window ends"), c.send(&[release_lean_ix(c, &b, &pa, &m.mint)], &[]), &custom(4));
    c.set_now(c.now() + DELAY);
    let res = c.send(&[release_lean_ix(c, &b, &pa, &m.mint)], &[]);
    r.check(&format!("{name}: Release $LEAN with contributions: the whole vault (9 + 8 + 2) to the winner, no fee; the bounty PAID with its two receipts, the vault kept, empty"),
        res.is_ok() && c.balance(&pa) == 19_000_000 && state(c, &b.key) == 4 && receipts(c, &b.key) == 2 && c.balance(&b.vault) == 0 && c.lamports(&b.vault) > 0, format!("{res:?}"));
    let lam = c.lamports(&carol.pubkey());
    let res = c.send(&[refund_contribution_ix(c, &b.key, &rc, &carol.pubkey())], &[]);
    r.check(&format!("{name}: PAID $LEAN: a receipt closed with three accounts: its rent back, no $LEAN"), res.is_ok() && c.lamports(&carol.pubkey()) - lam == rent(RECEIPT) && c.gone(&rc), format!("{res:?}"));
    let res = c.send(&[refund_contribution_lean_ix(c, &b, &rb, &bob.pubkey(), &ba, &m.mint)], &[]);
    r.check(&format!("{name}: PAID $LEAN: a receipt closed with eight accounts: no $LEAN moves"), res.is_ok() && c.gone(&rb) && c.balance(&b.vault) == 0, format!("{res:?}"));
    let lam = c.lamports(&s) + c.lamports(&b.key) + c.lamports(&b.vault);
    let res = c.send(&[refund_lean_ix(c, &b, &m.mint, false)], &[]);
    r.check(&format!("{name}: PAID $LEAN: Refund closes the vault and the bounty to the sponsor"), res.is_ok() && c.gone(&b.key) && c.gone(&b.vault) && c.lamports(&s) == lam, format!("{res:?}"));
}

// ---------------------------------------------------------------- canonical bounties

fn canonical_tests(r: &mut Report, c: &mut Chain) {
    let m = market(c, None);
    let t = c.now();
    let h: [[u8; 32]; 4] = [[1; 32], [2; 32], [3; 32], [4; 32]];
    let (addr, bump) = canonical(c, &m.config, 0, &h);
    let sponsor = c.wallet();
    let s = sponsor.pubkey();
    let post = post_canonical_sol_ix(c, &s, &m.config, &h);
    c.record_ix("PostCanonical", &post, &format!("{{\"sponsor\":\"{s}\",\"bounty\":\"{addr}\",\"config\":\"{}\",\"kind\":0,\"canonical\":true,\"programId\":\"{}\",\"buildHash\":\"{}\",\"statementHash\":\"{}\",\"envHash\":\"{}\",\"canonBase\":\"{}\",\"market\":\"{}\"}}",
        m.config, hex(&h[0]), hex(&h[1]), hex(&h[2]), hex(&h[3]), canon_base(c, &m.config).0, c.market));
    r.refused("Post canonical: with no lamports sent to the address", c.send(&[post.clone()], &[&sponsor]), "InsufficientFunds");
    r.refused("Post canonical: with one lamport less than the rent", c.send(&[c.transfer(&s, &addr, rent(BOUNTY) - 1), post.clone()], &[&sponsor]), "InsufficientFunds");
    let mut bad = post.clone();
    bad.data[3..11].copy_from_slice(&(t + DAY).to_le_bytes());
    r.refused("Post canonical: an expiry in the data (the poster has no say)", c.send(&[c.transfer(&s, &addr, rent(BOUNTY)), bad], &[&sponsor]), &custom(10));
    let _ = bump;
    // the address has no bump: the old program-derived addresses of the statement (any of their bumps) are refused
    let old_seed = sha(&[m.config.as_ref(), &[0], &h[0], &h[1], &h[2], &h[3]]);
    let mut pdas = 0;
    for b in 0..=255u8 {
        if let Ok(a) = Address::create_program_address(&[b"cbt1", &old_seed, &[b]], &c.market) {
            let mut bad = post.clone();
            bad.accounts[1] = meta(a, false, true);
            if c.send(&[c.transfer(&s, &a, rent(BOUNTY)), bad], &[&sponsor]).map_err(|e| e.contains(&custom(7))) == Err(true) { pdas += 1; } else { pdas = 1000; }
        }
    }
    r.check("Post canonical: none of the program-derived addresses a bump would give is accepted: the statement has one address", pdas > 100 && pdas < 256, format!("{pdas}"));
    let mut bad = post.clone();
    bad.data.push(254);
    r.refused("Post canonical: a bump byte after the data", c.send(&[c.transfer(&s, &addr, rent(BOUNTY)), bad], &[&sponsor]), "InvalidInstructionData");
    let mut bad = post.clone();
    bad.accounts[4] = meta(Address::find_program_address(&[b"cbs1", m.fee_vault.as_ref()], &c.market).0, false, false);
    r.refused("Post canonical: another base than the config's", c.send(&[c.transfer(&s, &addr, rent(BOUNTY)), bad], &[&sponsor]), &custom(7));
    let mut bad = post.clone();
    bad.accounts[1] = meta(Address::new_unique(), false, true);
    r.refused("Post canonical: another address than the statement's", c.send(&[bad], &[&sponsor]), &custom(7));
    let mut bad = post.clone();
    bad.data[11] ^= 1;
    r.refused("Post canonical: the statement's address with one bit of a hash changed", c.send(&[c.transfer(&s, &addr, rent(BOUNTY)), bad], &[&sponsor]), "");
    let mut bad = post.clone();
    bad.data[1] = 1;
    r.refused("Post canonical: the SOL address with kind $LEAN", c.send(&[c.transfer(&s, &addr, rent(BOUNTY)), bad], &[&sponsor]), "");
    let mut bad = post.clone();
    bad.accounts[3] = meta(TOKEN, false, false);
    r.refused("Post canonical: account 3 not the System program", c.send(&[c.transfer(&s, &addr, rent(BOUNTY)), bad], &[&sponsor]), "IncorrectProgramId");
    // someone sent lamports to the address beforehand: it is still posted
    c.fund(&addr, 1);
    let res = c.send(&[c.transfer(&s, &addr, rent(BOUNTY)), post.clone(), c.transfer(&s, &addr, SOL)], &[&sponsor]);
    r.ok("Post canonical SOL: transfer of the rent + Post + the reward's transfer in one transaction, though the address held a lamport already", res);
    let d = c.data(&addr);
    r.check("Post canonical SOL: a 464-byte bounty of the market at the statement's address: OPEN, the sponsor, base = what it held at Post, expiry = now + term, the hashes",
        c.account(&addr).owner == c.market && d.len() == BOUNTY && c.u64_at(&addr, 0) == 0x3259544e424d504c && d[8] == 1 && c.key_at(&addr, 48) == s
            && c.u64_at(&addr, 176) == rent(BOUNTY) + 1 && c.u64_at(&addr, 184) == t + TERM && d[208..240] == h[0] && d[304..336] == h[3] && c.lamports(&addr) == rent(BOUNTY) + 1 + SOL, String::new());
    c.record_account("bountyCanonical", &addr);
    let other = c.wallet();
    let again = post_canonical_sol_ix(c, &other.pubkey(), &m.config, &h);
    r.refused("Post canonical: a second one for the same statement while the first is there", c.send(&[again.clone()], &[&other]), "");
    // a keypair bounty for the same statement stays possible (a custom bounty)
    let kp = Keypair::new();
    let mut custom_ix = post_sol_ix(c, &other.pubkey(), &kp.pubkey(), &m.config, t + DAY);
    custom_ix.data[11..139].copy_from_slice(&post.data[11..139]);
    r.ok("Post: a keypair bounty for the same statement, with its own expiry", c.send(&[c.create_account(&other.pubkey(), &kp.pubkey(), BOUNTY, &c.market), custom_ix], &[&other, &kp]));
    // the canonical vault is funded and refunded like any other; its poster cannot cancel once it has a receipt
    let b = Bounty { key: addr, sponsor, vault: Address::default(), vault_auth: Address::default(), bump: 0, refund_to: s, refund_owner: s };
    let alice = c.wallet();
    let a0 = c.lamports(&alice.pubkey());
    let ra = contribute(c, &m, &b, &alice, None, 2 * SOL).unwrap();
    r.refused("canonical: the poster cannot cancel once anyone has funded", c.send(&[refund_sol_ix(c, &addr, &s, true)], &[&b.sponsor]), &custom(21));
    c.set_now(t + TERM + GRACE);
    c.send(&[refund_contribution_ix(c, &addr, &ra, &alice.pubkey())], &[]).unwrap();
    r.refused("canonical: it cannot be posted again while the expired one is there", c.send(&[again.clone()], &[&other]), "");
    let res = c.send(&[refund_sol_ix(c, &addr, &s, false)], &[]);
    r.check("canonical: after expiry the contributor is whole, the poster refunded, the account gone", res.is_ok() && c.gone(&addr) && c.lamports(&alice.pubkey()) == a0, format!("{res:?}"));
    let res = c.send(&[c.transfer(&other.pubkey(), &addr, rent(BOUNTY)), again.clone()], &[&other]);
    r.check("canonical: and then it is posted again, by another wallet, with a new expiry", res.is_ok() && c.key_at(&addr, 48) == other.pubkey() && c.u64_at(&addr, 184) == c.now() + TERM, format!("{res:?}"));
    // someone closes it and sends lamports to it in the same transaction, so that the emptied account is not
    // deleted and stays the market's: the statement's address must not be lost
    let griefer = c.wallet();
    c.set_now(c.now() + TERM + GRACE);
    let res = c.send(&[refund_sol_ix(c, &addr, &other.pubkey(), false), c.transfer(&griefer.pubkey(), &addr, rent(BOUNTY))], &[&griefer]);
    r.check("canonical: closed and sent lamports in one transaction: an emptied account of the market stays at the address",
        res.is_ok() && c.account(&addr).owner == c.market && c.data(&addr) == vec![0u8; BOUNTY] && c.lamports(&addr) == rent(BOUNTY), format!("{res:?}"));
    let stranger = c.wallet();
    let mut wrong = post_canonical_sol_ix(c, &stranger.pubkey(), &m.config, &h);
    wrong.data[75] ^= 1;
    r.refused("canonical: the emptied account cannot be posted for another statement", c.send(&[wrong], &[&stranger]), "");
    let res = c.send(&[post_canonical_sol_ix(c, &stranger.pubkey(), &m.config, &h)], &[&stranger]);
    r.check("canonical: and is posted again for its own, by anyone", res.is_ok() && c.key_at(&addr, 48) == stranger.pubkey() && state(c, &addr) == 1 && c.u64_at(&addr, 176) == rent(BOUNTY), format!("{res:?}"));
    r.refused("canonical: but not twice", c.send(&[post_canonical_sol_ix(c, &griefer.pubkey(), &m.config, &h)], &[&griefer]), "AccountAlreadyInitialized");
    // an admin that names a statement's canonical address as the fee vault cannot make that vault unpayable (Release
    // names the bounty and the fee vault): the Post is refused; so is a sponsor that is the fee vault or the mint
    {
        let h3: [[u8; 32]; 4] = [[9; 32], [8; 32], [7; 32], [6; 32]];
        let (trap, _) = canonical(c, &m.config, 0, &h3);
        let ix = set_config_ix(c, &m.admin.pubkey(), &m.config, &m.admin.pubkey(), &m.checker.pubkey(), &trap, DELAY, GRACE);
        c.send(&[ix], &[&m.admin]).unwrap();
        let w = c.wallet();
        r.refused("Post canonical: at an address the config names as its fee vault", c.send(&[c.transfer(&w.pubkey(), &trap, rent(BOUNTY)), post_canonical_sol_ix(c, &w.pubkey(), &m.config, &h3)], &[&w]), &custom(7));
        let fv = Keypair::new();
        c.fund(&fv.pubkey(), 10 * SOL);
        let ix = set_config_ix(c, &m.admin.pubkey(), &m.config, &m.admin.pubkey(), &m.checker.pubkey(), &fv.pubkey(), DELAY, GRACE);
        c.send(&[ix], &[&m.admin]).unwrap();
        let kp = Keypair::new();
        let ixs = [c.create_account(&fv.pubkey(), &kp.pubkey(), BOUNTY, &c.market), post_sol_ix(c, &fv.pubkey(), &kp.pubkey(), &m.config, c.now() + DAY)];
        r.refused("Post: a sponsor that is the config's fee vault", c.send(&ixs, &[&fv, &kp]), &custom(7));
        // (a mint whose key signs: the test mint's image under a keypair's address)
        let mk = Keypair::new();
        let img = c.account(&m.mint);
        c.svm.set_account(mk.pubkey(), img).unwrap();
        let admin2 = c.wallet();
        let cfg2 = make_config(c, &admin2, &m.checker.pubkey(), &m.fee_vault, &mk.pubkey()).unwrap().pubkey();
        let kp = Keypair::new();
        let p = c.payer.pubkey();
        let ixs = [c.create_account(&p, &kp.pubkey(), BOUNTY, &c.market), post_sol_ix(c, &mk.pubkey(), &kp.pubkey(), &cfg2, c.now() + DAY)];
        r.refused("Post: a sponsor that is the $LEAN mint", c.send(&ixs, &[&mk, &kp]), &custom(7));
        let ix = set_config_ix(c, &m.admin.pubkey(), &m.config, &m.admin.pubkey(), &m.checker.pubkey(), &m.fee_vault, DELAY, GRACE);
        c.send(&[ix], &[&m.admin]).unwrap();
    }
    // different kind, config or hashes: different addresses
    let m2 = market(c, None);
    let mut h2 = h;
    h2[2][31] ^= 0x80;
    r.check("canonical: the address depends on the config, the kind and each hash",
        canonical(c, &m.config, 1, &h).0 != addr && canonical(c, &m2.config, 0, &h).0 != addr && canonical(c, &m.config, 0, &h2).0 != addr, String::new());

    // canonical $LEAN
    let (addr, bump) = canonical(c, &m.config, 1, &h);
    let (sp, src) = lean_wallet(c, &m, 5_000_000);
    let s = sp.pubkey();
    let (vault_auth, vbump) = Address::find_program_address(&[b"vlt1", addr.as_ref()], &c.market);
    let vault = Chain::ata_address(&TOKEN_2022, &m.mint, &vault_auth);
    let post = Instruction { program_id: c.market, accounts: vec![meta(s, true, false), meta(addr, false, true), meta(m.config, false, false), meta(SYSTEM, false, false), meta(canon_base(c, &m.config).0, false, false),
        meta(s, false, false), meta(vault, false, false), meta(vault_auth, false, true)], data: post_data_of(1, vbump, 0, &h, bump) };
    c.record_ix("PostCanonicalLean", &post, &format!("{{\"sponsor\":\"{s}\",\"bounty\":\"{addr}\",\"config\":\"{}\",\"kind\":1,\"canonical\":true,\"programId\":\"{}\",\"buildHash\":\"{}\",\"statementHash\":\"{}\",\"envHash\":\"{}\",\"canonBase\":\"{}\",\"refundOwner\":\"{s}\",\"vault\":\"{vault}\",\"vaultAuth\":\"{vault_auth}\",\"bump\":{vbump},\"market\":\"{}\",\"leanMint\":\"{}\"}}",
        m.config, hex(&h[0]), hex(&h[1]), hex(&h[2]), hex(&h[3]), canon_base(c, &m.config).0, c.market, m.mint));
    let _ = bump;
    let ixs = [c.transfer(&s, &addr, rent(BOUNTY)), c.create_ata(&TOKEN_2022, &m.mint, &vault_auth), post, c.transfer_checked(&TOKEN_2022, &src, &m.mint, &vault, &s, 5_000_000, 6)];
    let res = c.send(&ixs, &[&sp]);
    r.check("Post canonical $LEAN: the bounty at the statement's $LEAN address, its vault the account of [\"vlt1\", bounty]",
        res.is_ok() && c.data(&addr)[9] == 1 && c.key_at(&addr, 112) == vault && c.key_at(&addr, 80) == s && c.balance(&vault) == 5_000_000, format!("{res:?}"));
    let b = Bounty { key: addr, sponsor: sp, vault, vault_auth, bump: vbump, refund_to: src, refund_owner: s };
    let (alice, aa) = lean_wallet(c, &m, 3_000_000);
    let ra = contribute(c, &m, &b, &alice, None, 3_000_000).unwrap();
    c.set_now(c.now() + TERM + GRACE);
    c.send(&[refund_contribution_lean_ix(c, &b, &ra, &alice.pubkey(), &aa, &m.mint)], &[]).unwrap();
    let res = c.send(&[refund_lean_ix(c, &b, &m.mint, false)], &[]);
    r.check("canonical $LEAN: refunded and closed after expiry", res.is_ok() && c.gone(&addr) && c.balance(&aa) == 3_000_000 && c.balance(&src) == 5_000_000, format!("{res:?}"));
}

// ---------------------------------------------------------------- the treasury's part

fn treasury_vault_tests(r: &mut Report, c: &mut Chain) {
    let m = market(c, None);
    let pool = amm_pool(c, &m.mint, SOL, 100_000_000_000);
    let tconfig = Keypair::new();
    let amm = c.amm;
    let t = make_treasury(c, &tconfig, &m.config, &m.mint, amm, pool).expect("the treasury is made");
    c.mint_to(&TOKEN_2022, &m.mint, &t.lean_acct, 50_000_000);
    let tb = post_lean(c, &m, t.admin.insecure_clone(), Some((t.auth, t.lean_acct)), c.now() + DAY, 0).unwrap();
    r.ok("Fund: a bounty whose refund owner is the treasury's authority", c.send(&[fund_ix(c, &t, &tb, &m.mint, 30_000_000)], &[&t.admin]));
    let own = { let w = t.admin.insecure_clone(); post_lean(c, &m, w, None, c.now() + DAY, 0).unwrap() };
    r.refused("Fund: a bounty whose refund owner is the admin itself", c.send(&[fund_ix(c, &t, &own, &m.mint, 10)], &[&t.admin]), &custom(7));
    // others fund it too; it expires; a stranger sends the treasury's refund into another account of the authority
    let (alice, aa) = lean_wallet(c, &m, 4_000_000);
    let ra = contribute(c, &m, &tb, &alice, None, 4_000_000).unwrap();
    let prover = c.wallet();
    submit(c, &tb, &prover, &prover.pubkey()).unwrap();
    c.set_now(c.now() + DAY + GRACE);
    let stray = Keypair::new();
    let mut init = vec![18u8];
    init.extend_from_slice(t.auth.as_ref());
    let ixs = [c.create_account(&c.payer.pubkey(), &stray.pubkey(), 165, &TOKEN_2022),
        Instruction { program_id: TOKEN_2022, accounts: vec![meta(stray.pubkey(), false, true), meta(m.mint, false, false)], data: init }];
    c.send(&ixs, &[&stray]).unwrap();
    let mut ix = refund_lean_ix(c, &tb, &m.mint, false);
    ix.accounts[2] = meta(stray.pubkey(), false, true);
    let res = c.send(&[ix], &[]);
    r.check("treasury bounty: its refund sent by a stranger into another account of the authority", res.is_ok() && c.balance(&stray.pubkey()) == 30_000_000 && c.balance(&t.lean_acct) == 20_000_000, format!("{res:?}"));
    let ix = sweep_ix(c, &t, &stray.pubkey(), &m.mint);
    c.record_ix("Sweep", &ix, &format!("{{\"tconfig\":\"{}\",\"auth\":\"{}\",\"from\":\"{}\",\"leanAcct\":\"{}\",\"leanMint\":\"{}\"}}", t.tconfig, t.auth, stray.pubkey(), t.lean_acct, m.mint));
    let res = c.send(&[ix], &[]);
    r.check("Sweep: anyone brings it into the treasury's $LEAN account", res.is_ok() && c.balance(&stray.pubkey()) == 0 && c.balance(&t.lean_acct) == 50_000_000, format!("{res:?}"));
    r.refused("Sweep: an account of another owner", c.send(&[sweep_ix(c, &t, &aa, &m.mint)], &[]), "");
    r.refused("Sweep: the pool's vault", { let v = t.pool.vault_b; c.send(&[sweep_ix(c, &t, &v, &m.mint)], &[]) }, "");
    r.refused("Sweep: the treasury's wSOL account", { let v = t.wsol; c.send(&[sweep_ix(c, &t, &v, &m.mint)], &[]) }, &custom(8));
    let mut bad = sweep_ix(c, &t, &stray.pubkey(), &m.mint);
    bad.accounts[3] = meta(aa, false, true);
    r.refused("Sweep: into another account than the treasury's", c.send(&[bad], &[]), &custom(7));
    r.refused("Sweep: the treasury's own account twice", { let v = t.lean_acct; c.send(&[sweep_ix(c, &t, &v, &m.mint)], &[]) }, "InvalidAccountData");
    c.send(&[refund_contribution_lean_ix(c, &tb, &ra, &alice.pubkey(), &aa, &m.mint)], &[]).unwrap();
    r.check("treasury bounty: the contributor is whole", c.balance(&aa) == 4_000_000, String::new());
}

// ---------------------------------------------------------------- the real mint

/// A market whose $LEAN is mainnet's mint, byte for byte (no mint authority: balances are set in place).
pub fn real_market(c: &mut Chain) -> Market {
    let admin = c.wallet();
    let checker = c.wallet();
    let fee_vault = Address::new_unique();
    c.fund(&fee_vault, SOL);
    let config = make_config(c, &admin, &checker.pubkey(), &fee_vault, &LEAN).expect("the config for the real mint").pubkey();
    Market { admin, checker, config, fee_vault, mint: LEAN }
}

// ---------------------------------------------------------------- a long random run against a model

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}
#[derive(Clone, Copy, PartialEq, Debug)]
enum St { Open, Awarded, Refunding, Paid, Closed }
struct MB {
    b: Bounty,
    lean: bool,
    st: St,
    expiry: u64,
    subs: u32,
    /// what the sponsor's side put in (its reward and plain top-ups), still in the vault
    stake: u64,
    /// each wallet's receipt and what it holds
    rec: Vec<Option<(Address, u64)>>,
    award_time: u64,
    winner: usize,
    /// what closing the bounty returns to the sponsor: the bounty's rent and, of a $LEAN bounty, its vault's lamports
    rents: u64,
}

fn random_run(r: &mut Report, c: &mut Chain, m: &Market, steps: u64, seed: u64) {
    let mut rng = Rng(0x9E3779B97F4A7C15 ^ seed.wrapping_mul(0xD1B54A32D192ED03));
    const N: usize = 6;
    let wallets: Vec<Keypair> = (0..N).map(|_| { let k = Keypair::new(); c.fund(&k.pubkey(), 1_000_000 * SOL); k }).collect();
    let mut toks: Vec<Address> = wallets.iter().map(|k| { let a = c.ata(&TOKEN_2022, &m.mint, &k.pubkey()); c.give(&a, 1 << 50); a }).collect();
    // what each wallet should hold: lamports and $LEAN (the test's payer pays every fee)
    let mut lam: Vec<u64> = wallets.iter().map(|k| c.lamports(&k.pubkey())).collect();
    let mut tok: Vec<u64> = toks.iter().map(|a| c.balance(a)).collect();
    let mut fee = c.lamports(&m.fee_vault);
    let mut bs: Vec<MB> = vec![];
    let mut bad = String::new();
    let (mut done, mut refused, mut rotated) = ([0u64; 9], 0u64, 0u64);
    let mut hn = 0u8;
    let unit = |lean: bool, rng: &mut Rng| if lean { MIN_LEAN + rng.below(1 << 30) } else { MIN_SOL + rng.below(1 << 33) };
    for step in 0..steps {
        if !bad.is_empty() { break; }
        let now = c.now();
        let op = rng.below(100);
        let w = rng.below(N as u64) as usize;
        let k = wallets[w].insecure_clone();
        let live_bounties: Vec<usize> = (0..bs.len()).filter(|i| bs[*i].st != St::Closed).collect();
        if live_bounties.len() < 5 || (op < 3 && live_bounties.len() < 9) {
            // post: SOL or $LEAN, keypair or canonical
            let lean = rng.below(2) == 1;
            let canon = rng.below(2) == 1;
            let reward = if rng.below(4) == 0 { 0 } else { unit(lean, &mut rng) };
            let expiry = if canon { now + TERM } else { now + DAY + rng.below(20 * DAY) };
            hn = hn.wrapping_add(1);
            let h: [[u8; 32]; 4] = [[hn; 32], [step as u8; 32], [(step >> 8) as u8; 32], [0xEE; 32]];
            let s = k.pubkey();
            let kp = Keypair::new();
            let (addr, cb) = if canon { canonical(c, &m.config, lean as u8, &h) } else { (kp.pubkey(), 0) };
            let (vault_auth, vb) = Address::find_program_address(&[b"vlt1", addr.as_ref()], &c.market);
            let vault = if lean { Chain::ata_address(&TOKEN_2022, &m.mint, &vault_auth) } else { Address::default() };
            let mut ixs = vec![if canon { c.transfer(&s, &addr, rent(BOUNTY)) } else { c.create_account(&s, &addr, BOUNTY, &c.market) }];
            let mut accounts = vec![meta(s, true, false), meta(addr, !canon, true), meta(m.config, false, false), meta(SYSTEM, false, false), meta(canon_base(c, &m.config).0, false, false)];
            if lean {
                ixs.push(c.create_ata(&TOKEN_2022, &m.mint, &vault_auth));
                accounts.extend([meta(s, false, false), meta(vault, false, false), meta(vault_auth, false, true)]);
            }
            ixs.push(Instruction { program_id: c.market, accounts, data: post_data_of(lean as u8, vb, if canon { 0 } else { expiry }, &h, cb) });
            if reward > 0 { ixs.push(if lean { c.transfer_checked(&TOKEN_2022, &toks[w], &m.mint, &vault, &s, reward, 6) } else { c.transfer(&s, &addr, reward) }); }
            let res = if canon { c.send(&ixs, &[&k]) } else { c.send(&ixs, &[&k, &kp]) };
            if let Err(e) = res { bad = format!("step {step}: post refused: {e}"); break; }
            lam[w] -= rent(BOUNTY);
            if lean { tok[w] -= reward } else { lam[w] -= reward }
            bs.push(MB { b: Bounty { key: addr, sponsor: k, vault, vault_auth, bump: vb, refund_to: toks[w], refund_owner: s }, lean, st: St::Open, expiry, subs: 0, stake: reward,
                rec: vec![None; N], award_time: 0, winner: w, rents: rent(BOUNTY) + if lean { c.lamports(&vault) } else { 0 } });
            done[0] += 1;
        } else {
            let bi = live_bounties[rng.below(live_bounties.len() as u64) as usize];
            let x = &mut bs[bi];
            let sp = wallets.iter().position(|q| q.pubkey() == x.b.sponsor.pubkey()).unwrap();
            let due = now >= x.expiry + GRACE;
            let live = x.rec.iter().flatten().count() as u64;
            match op {
                3..=34 => {
                    // contribute
                    let amount = if rng.below(10) == 0 { rng.below(if x.lean { MIN_LEAN } else { MIN_SOL }) } else { unit(x.lean, &mut rng) };
                    let want = x.st == St::Open && now < x.expiry && amount >= if x.lean { MIN_LEAN } else { MIN_SOL };
                    let res = contribute_from(c, m, &x.b, &k, x.rec[w].map(|q| q.0), amount, Some(toks[w]));
                    if res.is_ok() != want { bad = format!("step {step}: contribute {amount} to bounty {bi} ({:?}) {res:?}, expected {want}", x.st); break; }
                    if let Ok(ra) = res {
                        if x.rec[w].is_none() { lam[w] -= rent(RECEIPT); }
                        if x.lean { tok[w] -= amount } else { lam[w] -= amount }
                        x.rec[w] = Some((ra, x.rec[w].map(|q| q.1).unwrap_or(0) + amount));
                        done[1] += 1;
                    } else { refused += 1; }
                }
                35..=39 => {
                    // a plain transfer into the escrow: the sponsor's side
                    if x.st == St::Open || x.st == St::Awarded {
                        let amount = 1 + rng.below(1 << 20);
                        let ix = if x.lean { c.transfer_checked(&TOKEN_2022, &toks[w], &m.mint, &x.b.vault, &k.pubkey(), amount, 6) } else { c.transfer(&k.pubkey(), &x.b.key, amount) };
                        c.send(&[ix], &[&k]).unwrap();
                        if x.lean { tok[w] -= amount } else { lam[w] -= amount }
                        x.stake += amount;
                    }
                }
                40..=49 => {
                    let payee = k.pubkey();
                    let res = submit(c, &x.b, &k, &payee);
                    let want = x.st == St::Open && now < x.expiry && (x.lean || w != sp);
                    if res.is_ok() != want { bad = format!("step {step}: submit {res:?}, expected {want}"); break; }
                    if want { x.subs += 1; done[2] += 1; } else { refused += 1; }
                }
                50..=59 => {
                    // award to wallet w (a SOL payee that is the sponsor is refused; a $LEAN winner may be anyone)
                    let payee = k.pubkey();
                    let res = award(c, m, &x.b, &payee, 0);
                    let want = x.st == St::Open && x.subs > 0 && now < x.expiry + GRACE && (x.lean || w != sp);
                    if res.is_ok() != want { bad = format!("step {step}: award {res:?}, expected {want}"); break; }
                    if want { x.st = St::Awarded; x.award_time = now; x.winner = w; done[3] += 1; } else { refused += 1; }
                }
                60..=63 => {
                    let res = c.send(&[veto_ix(c, &m.admin.pubkey(), &m.config, &x.b.key)], &[&m.admin]);
                    let want = x.st == St::Awarded && now < x.award_time + DELAY;
                    if res.is_ok() != want { bad = format!("step {step}: veto {res:?}, expected {want}"); break; }
                    if want { x.st = St::Open; done[4] += 1; } else { refused += 1; }
                }
                64..=73 => {
                    let wi = x.winner;
                    let ix = if x.lean { release_lean_ix(c, &x.b, &toks[wi], &m.mint) } else { release_sol_ix(c, &x.b.key, &wallets[wi].pubkey(), &m.fee_vault, &x.b.sponsor.pubkey()) };
                    let res = c.send(&[ix], &[]);
                    let want = x.st == St::Awarded && now >= x.award_time + DELAY;
                    if res.is_ok() != want { bad = format!("step {step}: release {res:?}, expected {want}"); break; }
                    if want {
                        let total = x.stake + x.rec.iter().flatten().map(|q| q.1).sum::<u64>();
                        if x.lean { tok[wi] += total } else { lam[wi] += total - total / 20; fee += total / 20; }
                        x.stake = 0;
                        for q in x.rec.iter_mut().flatten() { q.1 = 0; }
                        if live == 0 { x.st = St::Closed; lam[sp] += x.rents; } else { x.st = St::Paid; }
                        done[5] += 1;
                    } else { refused += 1; }
                }
                74..=83 => {
                    // the sponsor's refund, sometimes signed by the sponsor (a cancel)
                    let signs = rng.below(3) == 0;
                    let mut ix = if x.lean { refund_lean_ix(c, &x.b, &m.mint, signs) } else { refund_sol_ix(c, &x.b.key, &x.b.sponsor.pubkey(), signs) };
                    if x.lean { ix.accounts[2] = meta(toks[sp], false, true); }
                    let res = if signs { c.send(&[ix], &[&x.b.sponsor]) } else { c.send(&[ix], &[]) };
                    let want = match x.st { St::Open => due || (signs && x.subs == 0 && live == 0), St::Refunding | St::Paid => true, _ => false };
                    if res.is_ok() != want { bad = format!("step {step}: refund of bounty {bi} ({:?}, signs {signs}) {res:?}, expected {want}", x.st); break; }
                    
                    if want {
                        if x.lean { tok[sp] += x.stake } else { lam[sp] += x.stake }
                        x.stake = 0;
                        if x.st == St::Open { x.st = St::Refunding; }
                        if live == 0 { x.st = St::Closed; lam[sp] += x.rents; }
                        done[6] += 1;
                    } else { refused += 1; }
                }
                84..=95 => {
                    // settle wallet w's receipt, sent by the payer
                    if let Some((ra, amount)) = x.rec[w] {
                        let ix = if x.lean && (x.st != St::Paid || rng.below(2) == 0) { refund_contribution_lean_ix(c, &x.b, &ra, &k.pubkey(), &toks[w], &m.mint) } else { refund_contribution_ix(c, &x.b.key, &ra, &k.pubkey()) };
                        let res = c.send(&[ix], &[]);
                        let want = x.st == St::Refunding || x.st == St::Paid || (x.st == St::Open && due);
                        if res.is_ok() != want { bad = format!("step {step}: settle {res:?}, expected {want} ({:?})", x.st); break; }
                        if want {
                            lam[w] += rent(RECEIPT);
                            if x.lean { tok[w] += amount } else { lam[w] += amount }
                            x.rec[w] = None;
                            done[7] += 1;
                        } else { refused += 1; }
                    }
                }
                96..=97 => {
                    // wallet w moves its $LEAN to a new token account of its own and closes the old one: every
                    // refund and payout owed to it must still be reachable, in the account it has now
                    let fresh = Keypair::new();
                    let mut init = vec![18u8];
                    init.extend_from_slice(k.pubkey().as_ref());
                    let p = c.payer.pubkey();
                    let mut ixs = vec![c.create_account(&p, &fresh.pubkey(), 165, &TOKEN_2022),
                        Instruction { program_id: TOKEN_2022, accounts: vec![meta(fresh.pubkey(), false, true), meta(m.mint, false, false)], data: init }];
                    if tok[w] > 0 { ixs.push(c.transfer_checked(&TOKEN_2022, &toks[w], &m.mint, &fresh.pubkey(), &k.pubkey(), tok[w], 6)); }
                    ixs.push(Instruction { program_id: TOKEN_2022, accounts: vec![meta(toks[w], false, true), meta(p, false, true), meta(k.pubkey(), true, false)], data: vec![9] });
                    if let Err(e) = c.send(&ixs, &[&fresh, &k]) { bad = format!("step {step}: a wallet could not move its $LEAN: {e}"); break; }
                    toks[w] = fresh.pubkey();
                    rotated += 1;
                }
                _ => { c.set_now(now + rng.below(3 * DAY)); done[8] += 1; }
            }
        }
        let at = format!(" [op {op}, wallet {w}]");
        // the chain against the model, for every bounty and wallet
        for (i, x) in bs.iter().enumerate() {
            if x.st == St::Closed {
                if !c.gone(&x.b.key) { bad = format!("step {step}: bounty {i} should be gone"); }
                continue;
            }
            let sum: u64 = x.rec.iter().flatten().map(|q| q.1).sum();
            let n = x.rec.iter().flatten().count() as u64;
            let held = if x.lean { c.balance(&x.b.vault) } else { c.lamports(&x.b.key) - c.u64_at(&x.b.key, 176) };
            let st = match state(c, &x.b.key) { 1 => St::Open, 2 => St::Awarded, 3 => St::Refunding, 4 => St::Paid, _ => St::Closed };
            if st != x.st || receipts(c, &x.b.key) != n || contributed(c, &x.b.key) != sum || held != x.stake + sum {
                bad = format!("step {step}: bounty {i}: state {st:?} (model {:?}), receipts {} ({n}), contributed {} ({sum}), escrow {held} (the sponsor's {} + the receipts' {sum})",
                    x.st, receipts(c, &x.b.key), contributed(c, &x.b.key), x.stake);
            }
            for q in x.rec.iter().flatten() { if c.u64_at(&q.0, 72) != q.1 && x.st != St::Paid { bad = format!("step {step}: a receipt of bounty {i} holds {} (model {})", c.u64_at(&q.0, 72), q.1); } }
        }
        for i in 0..N {
            if c.lamports(&wallets[i].pubkey()) != lam[i] || c.balance(&toks[i]) != tok[i] {
                bad = format!("step {step}: wallet {i} holds {} lamports (model {}), {} $LEAN (model {})", c.lamports(&wallets[i].pubkey()), lam[i], c.balance(&toks[i]), tok[i]);
            }
        }
        if c.lamports(&m.fee_vault) != fee { bad = format!("step {step}: the fee vault holds {} (model {fee})", c.lamports(&m.fee_vault)); }
        if !bad.is_empty() { bad += &at; }
    }
    r.check(&format!("random run, seed {seed}: {steps} steps over {} bounties ({} posts, {} contributions, {} submissions, {} awards, {} vetoes, {} releases, {} sponsor refunds, {} receipts settled, {rotated} times a wallet closed its $LEAN account for a new one, {refused} refusals as predicted): after every step each escrow holds exactly the sponsor's part plus its receipts, and every wallet what the model says",
        bs.len(), done[0], done[1], done[2], done[3], done[4], done[5], done[6], done[7]), bad.is_empty(), bad.clone());
    if !bad.is_empty() { return; }
    // the end: time passes; awards are released; everything else is refunded; everyone is made whole
    c.set_now(c.now() + 800 * DAY);
    let mut whole = true;
    let mut out_before: Vec<(u64, u64)> = vec![];
    for i in 0..N { out_before.push((c.lamports(&wallets[i].pubkey()), c.balance(&toks[i]))); }
    for x in bs.iter_mut() {
        if x.st == St::Closed { continue; }
        let sp = wallets.iter().position(|q| q.pubkey() == x.b.sponsor.pubkey()).unwrap();
        if x.st == St::Awarded {
            let wi = x.winner;
            let ix = if x.lean { release_lean_ix(c, &x.b, &toks[wi], &m.mint) } else { release_sol_ix(c, &x.b.key, &wallets[wi].pubkey(), &m.fee_vault, &x.b.sponsor.pubkey()) };
            whole &= c.send(&[ix], &[]).is_ok();
            let total = x.stake + x.rec.iter().flatten().map(|q| q.1).sum::<u64>();
            if x.lean { tok[wi] += total } else { lam[wi] += total - total / 20; }
            x.stake = 0;
            for q in x.rec.iter_mut().flatten() { q.1 = 0; }
            if x.rec.iter().flatten().count() == 0 { lam[sp] += x.rents; continue; }
        }
        for w in 0..N {
            if let Some((ra, amount)) = x.rec[w] {
                let ix = if x.lean { refund_contribution_lean_ix(c, &x.b, &ra, &wallets[w].pubkey(), &toks[w], &m.mint) } else { refund_contribution_ix(c, &x.b.key, &ra, &wallets[w].pubkey()) };
                whole &= c.send(&[ix], &[]).is_ok();
                lam[w] += rent(RECEIPT);
                if x.lean { tok[w] += amount } else { lam[w] += amount }
            }
        }
        let mut ix = if x.lean { refund_lean_ix(c, &x.b, &m.mint, false) } else { refund_sol_ix(c, &x.b.key, &x.b.sponsor.pubkey(), false) };
        if x.lean { ix.accounts[2] = meta(toks[sp], false, true); }
        whole &= c.send(&[ix], &[]).is_ok();
        if x.lean { tok[sp] += x.stake } else { lam[sp] += x.stake }
        lam[sp] += x.rents;
        whole &= c.gone(&x.b.key) && (!x.lean || c.gone(&x.b.vault));
    }
    for i in 0..N { whole &= c.lamports(&wallets[i].pubkey()) == lam[i] && c.balance(&toks[i]) == tok[i]; }
    r.check(&format!("random run, seed {seed}: at the end every unawarded bounty refunds each contributor and its sponsor exactly, every award pays the whole vault, every bounty, vault and receipt is closed with its rent returned"), whole, String::new());
}

// ---------------------------------------------------------------- a payout is always reachable

/// From AWARDED past the veto window the winner can always be paid, whatever anyone did to any token account
/// (the red team's F1: a $LEAN payee account closed after the award locked the vault for good), and a SOL payee is
/// an account that can be credited.
fn reachable_tests(r: &mut Report, c: &mut Chain) {
    let m = market(c, None);
    let t = c.now();
    let sponsor = c.wallet();
    let b = post_lean(c, &m, sponsor, None, t + 30 * DAY, 5_000_000).unwrap();
    let (alice, aa) = lean_wallet(c, &m, 3_000_000);
    let ra = contribute(c, &m, &b, &alice, None, 2_000_000).unwrap();
    // the winner is a wallet; it has a $LEAN account at the award and closes it afterwards
    let winner = c.wallet();
    let w = winner.pubkey();
    let payee = c.ata(&TOKEN_2022, &m.mint, &w);
    let prover = c.wallet();
    submit(c, &b, &prover, &w).unwrap();
    award(c, &m, &b, &w, 0).unwrap();
    let close = Instruction { program_id: TOKEN_2022, accounts: vec![meta(payee, false, true), meta(w, false, true), meta(w, true, false)], data: vec![9] };
    c.send(&[close], &[&winner]).unwrap();
    c.set_now(c.now() + DELAY + 1);
    r.refused("F1: the winner closed its $LEAN account after the award: a Release into the closed account is refused", c.send(&[release_lean_ix(c, &b, &payee, &m.mint)], &[]), &custom(7));
    r.refused("F1: nobody can send the payout to an account the winner does not own", c.send(&[release_lean_ix(c, &b, &aa, &m.mint)], &[]), &custom(7));
    r.check("F1: the bounty is still AWARDED with the whole vault", state(c, &b.key) == 2 && c.balance(&b.vault) == 7_000_000, String::new());
    // a stranger makes the winner a new account (not the associated one) and sends Release into it
    let fresh = Keypair::new();
    let mut init = vec![18u8];
    init.extend_from_slice(w.as_ref());
    let ixs = [c.create_account(&c.payer.pubkey(), &fresh.pubkey(), 165, &TOKEN_2022),
        Instruction { program_id: TOKEN_2022, accounts: vec![meta(fresh.pubkey(), false, true), meta(m.mint, false, false)], data: init }];
    c.send(&ixs, &[&fresh]).unwrap();
    let res = c.send(&[release_lean_ix(c, &b, &fresh.pubkey(), &m.mint)], &[]);
    r.check("F1: Release by a stranger into an account a stranger made for the winner: the whole vault is the winner's; the bounty is PAID",
        res.is_ok() && c.balance(&fresh.pubkey()) == 7_000_000 && c.key_at(&fresh.pubkey(), 32) == w && state(c, &b.key) == 4 && c.balance(&b.vault) == 0, format!("{res:?}"));
    r.ok("F1: the receipt is closed afterwards", c.send(&[refund_contribution_ix(c, &b.key, &ra, &alice.pubkey())], &[]));
    // the same with the associated account made again at its old address
    let sponsor = c.wallet();
    let b = post_lean(c, &m, sponsor, None, c.now() + 30 * DAY, 4_000_000).unwrap();
    submit(c, &b, &prover, &w).unwrap();
    award(c, &m, &b, &w, 0).unwrap();
    c.set_now(c.now() + DELAY);
    r.refused("F1: no account of the winner's exists: Release into the address of its associated one is refused", c.send(&[release_lean_ix(c, &b, &payee, &m.mint)], &[]), &custom(7));
    let again = c.ata(&TOKEN_2022, &m.mint, &w);
    let res = c.send(&[release_lean_ix(c, &b, &again, &m.mint)], &[]);
    r.check("F1: the associated account made again, by anyone: the payout goes through and the bounty is closed", res.is_ok() && again == payee && c.balance(&again) == 4_000_000 && c.gone(&b.key), format!("{res:?}"));
    // the winner's wallet may be the sponsor's (it proved its own bounty), or own no account yet at the award
    let sponsor = c.wallet();
    let sk = sponsor.pubkey();
    let b = post_lean(c, &m, sponsor, None, c.now() + 30 * DAY, 1_000_000).unwrap();
    submit(c, &b, &prover, &sk).unwrap();
    r.ok("Award $LEAN: the winner's wallet may be the sponsor's", award(c, &m, &b, &sk, 0));
    c.set_now(c.now() + DELAY);
    r.ok("Release $LEAN: into the sponsor's own account", c.send(&[release_lean_ix(c, &b, &b.refund_to, &m.mint)], &[]));

    // SOL payees
    let sol_case = |c: &mut Chain, payee: &Address, escrow: u64| -> (Bounty, Result<Vec<String>, String>) {
        let sp = c.wallet();
        let b = post_sol(c, &m, sp, c.now() + 30 * DAY, escrow).unwrap();
        let pr = c.wallet();
        submit(c, &b, &pr, payee).unwrap();
        let a = award(c, &m, &b, payee, 0);
        if a.is_err() { return (b, a); }
        c.set_now(c.now() + DELAY);
        let res = c.send(&[release_sol_ix(c, &b.key, payee, &m.fee_vault, &b.sponsor.pubkey())], &[]);
        (b, res)
    };
    // a program's account (executable), an account another program owns with data, a token account
    let exe = c.stub;
    let before = c.lamports(&exe);
    let (_, res) = sol_case(c, &exe, SOL);
    r.check("SOL payee: an executable account (a program's) is paid", res.is_ok() && c.account(&exe).executable && c.lamports(&exe) == before + SOL - SOL / 20, format!("{res:?}"));
    let owned = Address::new_unique();
    c.svm.set_account(owned, Account { lamports: SOL, data: vec![7; 300], owner: c.treasury, ..Default::default() }).unwrap();
    let (_, res) = sol_case(c, &owned, SOL);
    r.check("SOL payee: an account another program owns, with data, is paid", res.is_ok() && c.lamports(&owned) == SOL + SOL - SOL / 20, format!("{res:?}"));
    let (_, res) = sol_case(c, &aa, SOL);
    r.check("SOL payee: a token account is paid lamports", res.is_ok(), format!("{res:?}"));
    // an empty account and a payout below the rent-exempt minimum of an account: refused by the runtime until the
    // account holds something; anyone can send it that, so the payout stays reachable
    let empty = Address::new_unique();
    let (b, res) = sol_case(c, &empty, 100_000);
    r.refused("SOL payee: an empty account and a payout of 95,000 lamports: the runtime refuses to leave it below rent", res, "");
    c.fund(&empty, rent(0));
    let res = c.send(&[release_sol_ix(c, &b.key, &empty, &m.fee_vault, &b.sponsor.pubkey())], &[]);
    r.check("SOL payee: once anyone has sent it the rent of an empty account, the same Release goes through", res.is_ok() && c.lamports(&empty) == rent(0) + 95_000 && c.gone(&b.key), format!("{res:?}"));
    // the fee vault of a config is an account that can be credited
    let admin = c.wallet();
    let p = c.payer.pubkey();
    let try_fee = |c: &mut Chain, fee: &Address, writable: bool| {
        let k = Keypair::new();
        let mut ix = init_config_ix(c, &admin.pubkey(), &k.pubkey(), &m.checker.pubkey(), fee, &m.mint, DELAY, GRACE);
        ix.accounts[3].is_writable = writable;
        let create = c.create_account(&p, &k.pubkey(), CONFIG, &c.market);
        c.send(&[create, ix], &[&admin, &k])
    };
    r.refused("InitConfig: a fee vault not passed writable", try_fee(c, &Address::new_unique(), false), &custom(14));
    r.refused("InitConfig: the System program as the fee vault", try_fee(c, &SYSTEM, true), "");
    r.refused("InitConfig: a sysvar as the fee vault", try_fee(c, &address!("SysvarRent111111111111111111111111111111111"), true), &custom(14));
    let mut ix = set_config_ix(c, &m.admin.pubkey(), &m.config, &m.admin.pubkey(), &m.checker.pubkey(), &SYSTEM, DELAY, GRACE);
    r.refused("SetConfig: the System program as the fee vault", c.send(&[ix.clone()], &[&m.admin]), &custom(14));
    ix.accounts[4] = meta(m.fee_vault, false, false);
    r.refused("SetConfig: a fee vault not passed writable", c.send(&[ix], &[&m.admin]), &custom(14));
}

// ---------------------------------------------------------------- the second red team's fixes, the program's part

fn round3_tests(r: &mut Report, c: &mut Chain) {
    let m = market(c, None);
    let t = c.now();
    let a = m.admin.pubkey();
    // H2: the floor of delay, and what a config change can do at once
    r.refused("floor: SetConfig with delay one second under two days", c.send(&[set_config_ix(c, &a, &m.config, &a, &m.checker.pubkey(), &m.fee_vault, DELAY - 1, GRACE)], &[&m.admin]), &custom(14));
    r.ok("floor: SetConfig with delay exactly two days", c.send(&[set_config_ix(c, &a, &m.config, &a, &m.checker.pubkey(), &m.fee_vault, DELAY, GRACE)], &[&m.admin]));
    // raising the delay and naming a checker in one instruction: the wait is the new, longer delay
    let nc = c.wallet();
    c.send(&[set_config_ix(c, &a, &m.config, &a, &nc.pubkey(), &m.fee_vault, 5 * DAY, GRACE)], &[&m.admin]).unwrap();
    r.check("rotation: with the delay raised in the same instruction the new checker waits the longer, new delay", c.u64_at(&m.config, 192) == t + 5 * DAY, String::new());
    // the pending admin vetoes only from its time; the admin in force until then
    let m = market(c, None);
    let a = m.admin.pubkey();
    let sponsor = c.wallet();
    let b = post_sol(c, &m, sponsor, t + 30 * DAY, SOL).unwrap();
    let p = c.wallet();
    submit(c, &b, &p, &p.pubkey()).unwrap();
    let next = c.wallet();
    c.send(&[set_config_ix(c, &a, &m.config, &next.pubkey(), &m.checker.pubkey(), &m.fee_vault, DELAY, GRACE)], &[&m.admin]).unwrap();
    award(c, &m, &b, &p.pubkey(), 0).unwrap();
    r.refused("handover: the admin named but not yet in force cannot veto", c.send(&[veto_ix(c, &next.pubkey(), &m.config, &b.key)], &[&next]), &custom(6));
    r.ok("handover: the admin in force still vetoes", c.send(&[veto_ix(c, &a, &m.config, &b.key)], &[&m.admin]));
    c.set_now(t + DELAY);
    award(c, &m, &b, &p.pubkey(), 0).unwrap();
    r.refused("handover: from its time the old admin cannot veto", c.send(&[veto_ix(c, &a, &m.config, &b.key)], &[&m.admin]), &custom(6));
    r.ok("handover: and the new admin does (the config still records the old one until the next SetConfig)", c.send(&[veto_ix(c, &next.pubkey(), &m.config, &b.key)], &[&next]));
    c.set_now(t);
    // L3: the fee vault is not a program
    let m = market(c, None);
    let a = m.admin.pubkey();
    let (mk, stub) = (c.market, c.stub);
    r.refused("SetConfig: the market program as the fee vault", c.send(&[set_config_ix(c, &a, &m.config, &a, &m.checker.pubkey(), &mk, DELAY, GRACE)], &[&m.admin]), "");
    r.refused("SetConfig: another program's account (executable) as the fee vault", c.send(&[set_config_ix(c, &a, &m.config, &a, &m.checker.pubkey(), &stub, DELAY, GRACE)], &[&m.admin]), &custom(14));
    let admin = c.wallet();
    let k = Keypair::new();
    let p0 = c.payer.pubkey();
    let ixs = [c.create_account(&p0, &k.pubkey(), CONFIG, &c.market), init_config_ix(c, &admin.pubkey(), &k.pubkey(), &m.checker.pubkey(), &stub, &m.mint, DELAY, GRACE)];
    r.refused("InitConfig: an executable account as the fee vault", c.send(&ixs, &[&admin, &k]), &custom(14));
    // InitConfig: the base of the canonical addresses must be the address its bump derives
    let k = Keypair::new();
    let mut ix = init_config_ix(c, &admin.pubkey(), &k.pubkey(), &m.checker.pubkey(), &m.fee_vault, &m.mint, DELAY, GRACE);
    ix.accounts[5] = meta(Address::new_unique(), false, true);
    r.refused("InitConfig: a canon_base that is not the address of [\"cbs1\", config, bump]", c.send(&[c.create_account(&p0, &k.pubkey(), CONFIG, &c.market), ix], &[&admin, &k]), "PrivilegeEscalation");
    let k = Keypair::new();
    let ix = init_config_ix(c, &admin.pubkey(), &k.pubkey(), &m.checker.pubkey(), &m.fee_vault, &m.mint, DELAY, GRACE);
    let res = c.send(&[c.create_account(&p0, &k.pubkey(), CONFIG, &c.market), ix], &[&admin, &k]);
    r.check("InitConfig: the config records canon_base and its bump", res.is_ok() && c.key_at(&k.pubkey(), 264) == canon_base(c, &k.pubkey()).0 && c.data(&k.pubkey())[137] == canon_base(c, &k.pubkey()).1, format!("{res:?}"));
    // sponsors that Release could not credit
    let kp = Keypair::new();
    let t22 = Keypair::new(); // (nobody holds Token-2022's key: the check is tried with the instruction's own data)
    let _ = t22;
    let mut ix = post_sol_ix(c, &TOKEN_2022, &kp.pubkey(), &m.config, t + DAY);
    ix.accounts[0].is_signer = false;
    r.refused("Post: the Token-2022 program as sponsor (it cannot sign; refused before that would matter)", c.send(&[c.create_account(&p0, &kp.pubkey(), BOUNTY, &c.market), ix], &[&kp]), "");
    // L2 / L4: what Award would refuse is refused at Submit
    let m = market(c, None);
    let sponsor = c.wallet();
    let b = post_sol(c, &m, sponsor, t + 30 * DAY, SOL).unwrap();
    let p = c.wallet();
    r.refused("Submit SOL: payee = the sponsor", submit(c, &b, &p, &b.sponsor.pubkey()), &custom(11));
    r.refused("Submit SOL: payee = the fee vault", submit(c, &b, &p, &m.fee_vault), &custom(11));
    r.refused("Submit SOL: payee = the bounty", submit(c, &b, &p, &b.key), "");
    r.refused("Submit SOL: payee = a sysvar", submit(c, &b, &p, &address!("SysvarC1ock11111111111111111111111111111111")), &custom(11));
    let mut ix = submit_ix(c, &p.pubkey(), &b.key, &Address::new_unique(), &[1; 32]);
    ix.accounts[2].is_writable = false;
    r.refused("Submit SOL: a payee not passed writable", c.send(&[ix], &[&p]), &custom(11));
    r.check("Submit SOL: none of them was counted", c.u32_at(&b.key, 12) == 0, String::new());
    r.ok("Submit SOL: payee = the prover itself", submit(c, &b, &p, &p.pubkey()));
    let lb = { let s = c.wallet(); post_lean(c, &m, s, None, t + 30 * DAY, 5_000_000).unwrap() };
    r.refused("Submit $LEAN: payee = the bounty's vault (a token account)", submit(c, &lb, &p, &lb.vault), &custom(11));
    r.refused("Submit $LEAN: payee = the mint", submit(c, &lb, &p, &m.mint), &custom(11));
    r.refused("Submit $LEAN: payee = the market program", submit(c, &lb, &p, &mk), &custom(11));
    r.ok("Submit $LEAN: payee = a wallet that does not exist yet", submit(c, &lb, &p, &Address::new_unique()));
    let w = c.wallet();
    r.ok("Submit $LEAN: payee = a funded wallet", submit(c, &lb, &p, &w.pubkey()));
    // the wallet is given to a program after the Submit: Award refuses it then
    let mut acc = c.account(&w.pubkey());
    acc.owner = c.treasury;
    c.svm.set_account(w.pubkey(), acc).unwrap();
    r.refused("Award $LEAN: a payee that is no longer a System account", award(c, &m, &lb, &w.pubkey(), 1), &custom(11));
    // L6: a $LEAN bounty that owes its sponsor nothing closes with no token account of the refund owner
    let ghost = Address::new_unique();
    let s = c.wallet();
    let sk = s.pubkey();
    let gb = post_lean(c, &m, s, Some((ghost, sk)), t + DAY, 0).unwrap();
    c.set_now(t + DAY + GRACE);
    let mut ix = refund_lean_ix(c, &gb, &m.mint, false);
    ix.accounts[2] = meta(ghost, false, true);
    let res = c.send(&[ix], &[]);
    r.check("Refund $LEAN: nothing owed and no receipt: closed with the refund owner's wallet in the place of a token account", res.is_ok() && c.gone(&gb.key) && c.gone(&gb.vault), format!("{res:?}"));
    c.set_now(t);
    // the devnet build: the same program with a floor of thirty seconds
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let dev = std::fs::read(root.join("build/market-devnet.so")).expect("build/market-devnet.so (run make)");
    let main = std::fs::read(root.join("build/market.so")).unwrap();
    let differing = main.iter().zip(dev.iter()).filter(|(x, y)| x != y).count();
    let id = Address::new_unique();
    c.svm.add_program(id, &dev).expect("market-devnet.so does not load");
    c.market = id;
    let try_delay = |c: &mut Chain, delay: u64| {
        let k = Keypair::new();
        let ixs = [c.create_account(&p0, &k.pubkey(), CONFIG, &c.market), init_config_ix(c, &admin.pubkey(), &k.pubkey(), &m.checker.pubkey(), &m.fee_vault, &m.mint, delay, GRACE)];
        c.send(&ixs, &[&admin, &k])
    };
    let (d29, d30) = (try_delay(c, 29), try_delay(c, 30));
    c.market = mk;
    let m30 = try_delay(c, 30);
    r.check(&format!("the devnet build (build/market-devnet.so: the same length, {differing} bytes differ) takes delay 30 s and refuses 29; the mainnet build refuses 30"),
        main.len() == dev.len() && differing > 0 && differing < 32 && d30.is_ok() && d29.is_err() && m30.is_err(), format!("{d29:?} {d30:?} {m30:?}"));
}

pub fn all(r: &mut Report, c: &mut Chain, fixtures: &std::path::Path) {
    println!();
    config_tests(r, c, fixtures);
    contribute_tests(r, c);
    let m = market(c, None);
    refund_case(r, c, &m, true);
    refund_case(r, c, &m, false);
    payout_tests(r, c);
    lean_tests(r, c, &m, "test $LEAN");
    let real = real_market(c);
    lean_tests(r, c, &real, "mainnet's $LEAN mint");
    canonical_tests(r, c);
    treasury_vault_tests(r, c);
    reachable_tests(r, c);
    round3_tests(r, c);
    let steps = std::env::var("STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(4000);
    let seed = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let m = market(c, None);
    random_run(r, c, &m, steps, seed);
    let real = real_market(c);
    random_run(r, c, &real, steps / 4, seed + 1);
}
