//! RED TEAM 2, second half: mixed token programs, account-side extensions, economics, the first pass again.
#![allow(clippy::too_many_arguments)]
use super::*;
use crate::rt2::Ctx;

fn obs(s: String) { println!("OBS   {s}"); }
fn snap(c: &Chain, a: &[Address]) -> Vec<Account> { a.iter().map(|x| c.account(x)).collect() }
fn t22(accounts: Vec<AccountMeta>, data: Vec<u8>) -> Instruction { Instruction { program_id: TOKEN_2022, accounts, data } }
fn other(p: &Address) -> Address { if *p == TOKEN { TOKEN_2022 } else { TOKEN } }
fn pname(p: &Address) -> &'static str { if *p == TOKEN { "SPL" } else { "T22" } }

// ================================================================ 4. mixed programs
fn mixed(r: &mut Report, c: &mut Chain, _x: &Ctx) {
    println!("\n==== RT2 4: mixed token programs ====");
    let pk = c.payer.pubkey();
    let mut bad = vec![];
    let mut n = 0;
    let mut zero_ok = vec![];
    for (sp, rp, same) in [(TOKEN, TOKEN, false), (TOKEN, TOKEN_2022, false), (TOKEN_2022, TOKEN, false), (TOKEN_2022, TOKEN_2022, false), (TOKEN_2022, TOKEN_2022, true), (TOKEN, TOKEN, true)] {
        let sm = c.mint_with(&sp, 9, false);
        let rm = if same { sm } else { c.mint_with(&rp, 6, false) };
        let s0 = c.slot() + 10;
        c.set_slot(s0);
        let p = Params { rate: 1_000, start: s0 + 5, end: s0 + 100_000 };
        let name = format!("stake {} / reward {}{}", pname(&sp), pname(&rp), if same { " (one mint)" } else { "" });
        // Open with the wrong program for the reward token
        let o = prepare(c, &sm, &rm, p);
        let ix = open_ix(c, &o.farm.pubkey(), &o.funder.pubkey(), &o.funder_tok, &o.reward_vault, &o.reward_mint, &o.auth, &other(&rp), &o.stake_vault, o.bump, p);
        let before = snap(c, &[o.farm.pubkey(), o.funder_tok, o.reward_vault]);
        let res = c.send(&[ix], &[&o.farm, &o.funder]);
        n += 1;
        if res.is_ok() || snap(c, &[o.farm.pubkey(), o.funder_tok, o.reward_vault]) != before { bad.push(format!("{name}: Open with the other program: {res:?}")); }
        o.send(c).expect("open");
        let f = o.farm();
        let u = make_user(c, &f, 1_000_000);
        let empty = make_user(c, &f, 1_000_000);    // a position with nothing staked
        c.set_slot(p.start);
        stake(c, &f, &u, 400_000).expect("stake");
        stake(c, &f, &empty, 0).expect("stake 0");
        c.set_slot(p.start + 50);
        let watch = [f.key, u.pos.pubkey(), f.stake_vault, f.reward_vault, u.stake_tok, u.reward_tok, empty.pos.pubkey(), empty.stake_tok, empty.reward_tok];
        let sa = stake_accs(&f, &u);
        let ra = reward_accs(&f, &u);
        let tries: Vec<(&str, Instruction)> = vec![
            ("Stake, other program", stake_ix(c, &Accs { tok_prog: other(&sp), ..sa.clone() }, 10)),
            ("Exit, other program", exit_ix(c, &Accs { tok_prog: other(&sp), ..sa.clone() })),
            ("Claim, other program", claim_ix(c, &Accs { tok_prog: other(&rp), ..ra.clone() })),
            ("Stake, reward mint", stake_ix(c, &Accs { mint: rm, ..sa.clone() }, 10)),
            ("Stake, reward mint and its program", stake_ix(c, &Accs { mint: rm, tok_prog: rp, ..sa.clone() }, 10)),
            ("Stake, reward mint, program and the user's reward account", stake_ix(c, &Accs { mint: rm, tok_prog: rp, user_tok: u.reward_tok, ..sa.clone() }, 10)),
            ("Stake, reward vault", stake_ix(c, &Accs { vault: f.reward_vault, mint: rm, tok_prog: rp, user_tok: u.reward_tok, ..sa.clone() }, 10)),
            ("Exit, reward vault", exit_ix(c, &Accs { vault: f.reward_vault, mint: rm, tok_prog: rp, user_tok: u.reward_tok, ..sa.clone() })),
            ("Exit, to the reward account", exit_ix(c, &Accs { user_tok: u.reward_tok, ..sa.clone() })),
            ("Exit, reward mint", exit_ix(c, &Accs { mint: rm, ..sa.clone() })),
            ("Claim, stake vault", claim_ix(c, &Accs { vault: f.stake_vault, mint: sm, tok_prog: sp, user_tok: u.stake_tok, ..ra.clone() })),
            ("Claim, stake mint", claim_ix(c, &Accs { mint: sm, ..ra.clone() })),
            ("Claim, to the stake account", claim_ix(c, &Accs { user_tok: u.stake_tok, ..ra.clone() })),
            ("Exit, the authority replaced by the user", exit_ix(c, &Accs { auth: pk, ..sa.clone() })),
            ("Claim, the authority replaced by the payer", claim_ix(c, &Accs { auth: pk, ..ra.clone() })),
            ("Exit, the mint account as the token program", exit_ix(c, &Accs { tok_prog: sm, ..sa.clone() })),
            ("Exit, the farm program as the token program", exit_ix(c, &Accs { tok_prog: c.prog, ..sa.clone() })),
            ("Exit, the System program as the token program", exit_ix(c, &Accs { tok_prog: SYSTEM, ..sa.clone() })),
            ("Exit, the ATA program as the token program", exit_ix(c, &Accs { tok_prog: ATA, ..sa.clone() })),
        ];
        for (what, ix) in tries {
            if same && (what.contains("reward mint") || what.contains("stake mint") || what.contains("to the")) { continue; }
            n += 1;
            let before = snap(c, &watch);
            let res = c.send(&[ix], &[&u.kp]);
            if res.is_ok() || snap(c, &watch) != before { bad.push(format!("{name}: {what}: {res:?}")); }
        }
        // nothing to move, and the other program named: no token may move; note what goes through
        let bal = |c: &Chain| [f.stake_vault, f.reward_vault, u.stake_tok, u.reward_tok, empty.stake_tok, empty.reward_tok].map(|a| c.balance(&a));
        let b0 = bal(c);
        let ea = stake_accs(&f, &empty);
        for (what, ix, kp) in [
            ("Stake of 0 with the other program", stake_ix(c, &Accs { tok_prog: other(&sp), ..sa.clone() }, 0), &u.kp),
            ("Exit of an empty position with the other program", exit_ix(c, &Accs { tok_prog: other(&sp), ..ea.clone() }), &empty.kp),
            ("Claim of nothing with the other program", claim_ix(c, &Accs { tok_prog: other(&rp), ..reward_accs(&f, &empty) }), &empty.kp),
        ] {
            n += 1;
            let res = c.send(&[ix], &[kp]);
            if bal(c) != b0 { bad.push(format!("{name}: {what}: TOKENS MOVED {res:?}")); }
            if res.is_ok() { zero_ok.push(format!("{name}: {what}")); }
        }
        if same {
            // one mint: a Claim paid into the stake vault and an Exit paid into the reward vault are gifts; no dup allowed
            let before = snap(c, &watch);
            let dup = (c.send(&[exit_ix(c, &Accs { user_tok: f.stake_vault, ..sa.clone() })], &[&u.kp]), c.send(&[claim_ix(c, &Accs { user_tok: f.reward_vault, ..ra.clone() })], &[&u.kp]));
            n += 2;
            if dup.0.is_ok() || dup.1.is_ok() || snap(c, &watch) != before { bad.push(format!("{name}: a vault as its own destination: {dup:?}")); }
            let tot = c.balance(&f.stake_vault) + c.balance(&f.reward_vault);
            let g = (c.send(&[claim_ix(c, &Accs { user_tok: f.stake_vault, ..ra.clone() })], &[&u.kp]), c.send(&[exit_ix(c, &Accs { user_tok: f.reward_vault, ..sa.clone() })], &[&u.kp]));
            n += 2;
            if g.0.is_err() || g.1.is_err() || c.balance(&f.stake_vault) + c.balance(&f.reward_vault) != tot || c.u64_at(&f.key, 136) != 0 { bad.push(format!("{name}: gifts between the vaults: {g:?}")); }
            // Stake from the reward vault (the user does not own it)
            let res = c.send(&[stake_ix(c, &Accs { user_tok: f.reward_vault, ..sa.clone() }, 10)], &[&u.kp]);
            n += 1;
            if res.is_ok() { bad.push(format!("{name}: STAKED FROM THE REWARD VAULT")); }
            stake(c, &f, &u, 1000).expect("restake");
        }
        // and the real path still works, to the unit
        c.set_slot(p.start + 100);
        let b = (c.balance(&u.stake_tok), c.balance(&f.stake_vault));
        let res = (claim(c, &f, &u), exit(c, &f, &u));
        if res.0.is_err() || res.1.is_err() || c.balance(&u.stake_tok) != b.0 + c.u64_at(&f.key, 136) + (b.1 - c.balance(&f.stake_vault)) - c.u64_at(&f.key, 136) { bad.push(format!("{name}: the real path {res:?}")); }
    }
    r.check(&format!("mixed: {n} wrong combinations of token program, mint, vault, destination and authority over six kinds of farm: every one refused or moves nothing; no record changes"), bad.is_empty(), bad.join(" | "));
    if !zero_ok.is_empty() { obs(format!("go through with nothing to move (no token moves): {}", zero_ok.join("; "))); }
}

// ================================================================ account-side extensions of users' accounts
fn user_accounts(r: &mut Report, c: &mut Chain, _x: &Ctx) {
    println!("\n==== RT2 4b: users' Token-2022 accounts with extensions ====");
    let m = c.mint_with(&TOKEN_2022, 6, false);
    let s0 = c.slot() + 10;
    c.set_slot(s0);
    let p = Params { rate: 1_000, start: s0, end: s0 + 100_000 };
    let f = make_farm(c, &m, &m, p);
    let u = make_user(c, &f, 1_000_000);
    stake(c, &f, &u, 500_000).expect("stake");
    c.set_slot(s0 + 20);
    let uk = u.kp.pubkey();
    // an account of the user with the given extensions added by Reallocate (the owner signs), then switched on
    let mut with_ext = |c: &mut Chain, exts: &[u16], on: &[Vec<u8>]| -> Address {
        let a = c.token_account(&m, &uk);
        let mut d = vec![29u8];
        for e in exts { d.extend_from_slice(&e.to_le_bytes()); }
        let mut ixs = vec![t22(vec![meta(a, false, true), meta(c.payer.pubkey(), true, true), meta(SYSTEM, false, false), meta(uk, true, false)], d)];
        for o in on { ixs.push(t22(vec![meta(a, false, true), meta(uk, true, false)], o.clone())); }
        let res = c.send(&ixs, &[&u.kp]);
        if res.is_err() { println!("      account with {exts:?}: {res:?}"); }
        a
    };
    let memo = with_ext(c, &[8], &[vec![30, 0]]);
    let guard = with_ext(c, &[11], &[vec![34, 0]]);
    let both = with_ext(c, &[11], &[]);             // the extension present, switched off
    r.eq("users: accounts with memo-required, CPI guard, and both switched off", (c.exts(&memo), c.exts(&guard), c.exts(&both)), (vec![8], vec![11], vec![]));
    let watch = [f.key, u.pos.pubkey(), f.stake_vault, f.reward_vault, memo, guard];
    let before = snap(c, &watch);
    let ex = c.send(&[exit_ix(c, &Accs { user_tok: memo, ..stake_accs(&f, &u) })], &[&u.kp]);
    let cl = c.send(&[claim_ix(c, &Accs { user_tok: memo, ..reward_accs(&f, &u) })], &[&u.kp]);
    r.check("users: Exit and Claim to an account that requires memos fail and change nothing", ex.is_err() && cl.is_err() && snap(c, &watch) == before, format!("{ex:?} {cl:?}"));
    // a memo instruction first does not help (the transfer is made inside the farm's call): stated, not a defect
    let memo_ix = Instruction { program_id: address!("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr"), accounts: vec![], data: b"hello".to_vec() };
    let ex2 = c.send(&[memo_ix, exit_ix(c, &Accs { user_tok: memo, ..stake_accs(&f, &u) })], &[&u.kp]);
    let went = ex2.is_ok();
    obs(format!("Exit to a memo-required account preceded by a Memo instruction: {}", if went { "goes through".to_string() } else { format!("still refused ({})", ex2.unwrap_err()) }));
    if went { stake(c, &f, &u, 500_000).expect("restake"); }
    c.give(&guard, 1_000);
    let before = snap(c, &watch);
    let st = c.send(&[stake_ix(c, &Accs { user_tok: guard, ..stake_accs(&f, &u) }, 100)], &[&u.kp]);
    r.check("users: Stake from an account with a CPI guard fails and changes nothing", st.is_err() && snap(c, &watch) == before, format!("{st:?}"));
    let b = (c.balance(&guard), c.balance(&both));
    let amt = c.u64_at(&u.pos.pubkey(), 72);
    let cl = c.send(&[claim_ix(c, &Accs { user_tok: guard, ..reward_accs(&f, &u) })], &[&u.kp]);
    let ex = c.send(&[exit_ix(c, &Accs { user_tok: both, ..stake_accs(&f, &u) })], &[&u.kp]);
    r.check("users: the same position claims to the guarded account and exits to another account: exact amounts", cl.is_ok() && ex.is_ok() && c.balance(&guard) > b.0 && c.balance(&both) == b.1 + amt && amt > 0, format!("{cl:?} {ex:?}"));
}

// ================================================================ 5. economics
/// Random operations on one farm, each compared with the model; at the end everybody claims and exits.
fn mini_run(r: &mut Report, c: &mut Chain, name: &str, sm: &Address, rm: &Address, rate: u64, dur: u64, amounts: &[u64], steps: u64, max_dt: u64, seed: u64) {
    let s0 = c.slot() + 10;
    c.set_slot(s0);
    let p = Params { rate, start: s0 + 3, end: s0 + 3 + dur };
    let o = prepare(c, sm, rm, p);
    if c.balance(&o.funder_tok) < p.budget() { c.give(&o.funder_tok, p.budget()); }
    if let Err(e) = o.send(c) { r.check(&format!("econ {name}: opens"), false, e); return; }
    let f = o.farm();
    let users: Vec<User> = (0..4).map(|_| { let u = make_user(c, &f, 0); c.give(&u.stake_tok, u64::MAX); u }).collect();
    let mut m = MFarm::new(p);
    let mut pos = vec![MPos::default(); 4];
    let mut g = Rng(seed | 1);
    let (mut bad, mut refused, mut paid_sum) = (String::new(), 0, 0u128);
    for step in 0..steps {
        let ui = g.below(4) as usize;
        let now = c.slot();
        match g.below(10) {
            0..=3 => {
                let amount = amounts[g.below(amounts.len() as u64) as usize];
                let res = stake(c, &f, &users[ui], amount);
                let want = m.stake(&mut pos[ui], amount, now);
                if res.is_ok() != want.is_some() { bad = format!("step {step}: stake {amount}: chain {res:?} model {want:?}"); break; }
                if res.is_err() { refused += 1; }
            }
            4..=6 => {
                if c.u64_at(&users[ui].pos.pubkey(), 0) == 0 { continue; }
                let before = c.balance(&users[ui].reward_tok);
                let res = claim(c, &f, &users[ui]);
                let mut m2 = m;
                let mut p2 = pos[ui];
                let want = m2.claim(&mut p2, now);
                if res.is_ok() != want.is_some() { bad = format!("step {step}: claim: chain {res:?} model {want:?}"); break; }
                if let Some(w) = want { m = m2; pos[ui] = p2; paid_sum += w as u128; if c.balance(&users[ui].reward_tok) - before != w { bad = format!("step {step}: claim paid {} model {w}", c.balance(&users[ui].reward_tok) - before); break; } } else { refused += 1; }
            }
            7 => {
                if c.u64_at(&users[ui].pos.pubkey(), 0) == 0 { continue; }
                let before = c.balance(&users[ui].stake_tok);
                let res = exit(c, &f, &users[ui]);
                let want = m.exit(&mut pos[ui]).unwrap();
                if res.is_err() || c.balance(&users[ui].stake_tok).wrapping_sub(before) != want { bad = format!("step {step}: EXIT {res:?} want {want}"); break; }
            }
            _ => { let s = c.slot() + 1 + g.below(max_dt); c.set_slot(s); }
        }
        let sum: u128 = pos.iter().map(|p| p.amount as u128).sum();
        if chain_farm(c, &f.key) != m || c.balance(&f.stake_vault) as u128 != sum || c.balance(&f.reward_vault) as u128 != p.budget() as u128 - paid_sum
            || users.iter().zip(&pos).any(|(u, mp)| c.u64_at(&u.pos.pubkey(), 0) != 0 && chain_pos(c, &u.pos.pubkey()) != *mp) {
            bad = format!("step {step}: the chain's records or vaults differ from the model: {:?} vs {m:?}", chain_farm(c, &f.key)); break;
        }
        // what is still owed is in the vault
        let owed: u128 = pos.iter().map(|q| m.accrue(c.slot()).and_then(|(_, acc)| m.settle(q, acc)).unwrap_or(0) as u128).sum();
        if owed > c.balance(&f.reward_vault) as u128 { bad = format!("step {step}: owed {owed} > vault {}", c.balance(&f.reward_vault)); break; }
    }
    // the end: everyone exits (must always work), claims where the model can
    let s = c.slot().max(p.end) + 5;
    c.set_slot(s);
    let mut exits = true;
    for (i, u) in users.iter().enumerate() {
        if c.u64_at(&u.pos.pubkey(), 0) == 0 { continue; }
        let mut m2 = m;
        let mut p2 = pos[i];
        let want = m2.claim(&mut p2, s);
        let res = claim(c, &f, u);
        if res.is_ok() != want.is_some() { bad = format!("final claim {i}: chain {res:?} model {want:?}"); }
        if let Some(w) = want { m = m2; pos[i] = p2; paid_sum += w as u128; }
        let before = c.balance(&u.stake_tok);
        let a = pos[i].amount;
        exits &= exit(c, &f, u).is_ok() && c.balance(&u.stake_tok).wrapping_sub(before) == a;
        m.exit(&mut pos[i]);
    }
    r.check(&format!("econ {name}: {steps} random steps equal the model (rate {rate}, {dur} slots); every Exit returns the stake; paid {paid_sum} <= budget {}; {refused} steps refused by both", p.budget()),
        bad.is_empty() && exits && paid_sum <= p.budget() as u128 && c.balance(&f.stake_vault) == 0 && c.balance(&f.reward_vault) as u128 == p.budget() as u128 - paid_sum, bad);
}

fn economics(r: &mut Report, c: &mut Chain, _x: &Ctx, fixtures: &std::path::Path) {
    println!("\n==== RT2 5: economics ====");
    load_fixture(c, fixtures, &LEAN);
    load_fixture(c, fixtures, &LSOL);
    let supply = c.u64_at(&LEAN, 36);
    let lsol_supply = c.u64_at(&LSOL, 36);
    obs(format!("$LEAN supply {supply} units (6 decimals), lSOL supply {lsol_supply} units (9 decimals)"));
    let steps = std::env::var("ESTEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(1500u64);
    let big = [0, 1, 2, 999, 1_000_000_000, lsol_supply, 1 << 40, 1 << 62, 1 << 63, u64::MAX];
    let real = [0, 1, 1_000, 1_000_000_000, 50 * SOL, lsol_supply / 3];
    // the real pair, a month, the whole $LEAN supply as budget
    let month = 6_480_000u64;
    mini_run(r, c, "lSOL staked, $LEAN paid: the whole supply over a month, real amounts", &LSOL, &LEAN, supply / month, month, &real, steps, month / 300, 11);
    mini_run(r, c, "lSOL staked, $LEAN paid: the whole supply over a month, amounts up to 2^64", &LSOL, &LEAN, supply / month, month, &big, steps, month / 300, 12);
    mini_run(r, c, "$LEAN staked and paid: a tenth of the supply over a week", &LEAN, &LEAN, supply / 10 / 1_512_000, 1_512_000, &[0, 1, 1_000_000, supply / 100, supply / 2, supply], steps, 9000, 13);
    mini_run(r, c, "$LEAN staked, lSOL paid: 100 lSOL over a day", &LEAN, &LSOL, 100 * SOL / 216_000, 216_000, &[1, 1_000_000, supply / 7, supply], steps, 1000, 14);
    // extremes of the scale
    let (a, b) = (c.mint(9), c.mint_with(&TOKEN_2022, 6, false));
    mini_run(r, c, "budget 1 (scale 2^64-1)", &a, &b, 1, 1, &big, steps, 2, 15);
    let b1 = c.mint_with(&TOKEN_2022, 6, false);
    mini_run(r, c, "budget 2^64-1 in one slot (scale 1)", &a, &b1, u64::MAX, 1, &big, steps, 1, 16);
    let b2 = c.mint_with(&TOKEN_2022, 6, false);
    mini_run(r, c, "budget 2^63 (scale 1), two slots", &a, &b2, 1 << 62, 2, &big, steps, 1, 17);
    let b3 = c.mint_with(&TOKEN_2022, 6, false);
    mini_run(r, c, "rate 1 over 2^40 slots", &a, &b3, 1, 1 << 40, &big, steps, 1 << 33, 18);
    let b4 = c.mint_with(&TOKEN_2022, 6, false);
    mini_run(r, c, "rate 3 over 1000 slots", &a, &b4, 3, 1000, &[1, 2, 3, 1000, 1 << 62], steps, 3, 19);
    let b5 = c.mint_with(&TOKEN_2022, 0, false);
    mini_run(r, c, "rate 2^63-1 over 2 slots (budget 2^64-2)", &a, &b5, (1 << 63) - 1, 2, &big, steps, 1, 20);

    // ---- griefing by updates: a staker of one unit claims every slot; what the honest stakers lose
    let mut table = vec![];
    let mut worst_ok = true;
    for (rate, honest) in [(1u64, 1_000_000_000u64), (2, 1_000_000_000), (7, 1_000_000_000), (100, 1_000_000_000), (10_000, 1_000_000_000), (7, 3), (1, 325_000_000_000), (154_000_000, 325_000_000_000)] {
        let n = 1200u64;
        let mut paid = [0u64; 2];
        for (k, grief) in [false, true].into_iter().enumerate() {
            let (sm, rm) = (c.mint(9), c.mint_with(&TOKEN_2022, 6, false));
            let s0 = c.slot() + 10;
            c.set_slot(s0);
            let p = Params { rate, start: s0, end: s0 + n };
            let f = make_farm(c, &sm, &rm, p);
            let h = make_user(c, &f, honest);
            let gr = make_user(c, &f, 10);
            stake(c, &f, &h, honest).expect("honest");
            stake(c, &f, &gr, 1).expect("griefer");
            for s in 1..=n { c.set_slot(s0 + s); if grief { claim(c, &f, &gr).expect("griefer claims"); } }
            claim(c, &f, &h).expect("honest claims");
            paid[k] = c.balance(&h.reward_tok);
        }
        let loss = paid[0] as i128 - paid[1] as i128;
        worst_ok &= loss <= n as i128 + 1;
        table.push(format!("rate {rate}/slot, honest stake {honest}: undisturbed {} griefed {} of budget {} (loss {loss} units = {:.2}% of budget, {n} updates)", paid[0], paid[1], rate * n, 100.0 * loss as f64 / (rate * n) as f64));
    }
    r.check("econ: a one-unit staker claiming every slot costs the others at most one reward unit per update", worst_ok, String::new());
    for t in table { obs(t); }

    // ---- the mint authority of the stake token (lSOL has one): what minting and staking does to the others
    let (sm, rm) = (c.mint(9), c.mint_with(&TOKEN_2022, 6, false));
    let s0 = c.slot() + 10;
    c.set_slot(s0);
    let p = Params { rate: 154_000_000, start: s0, end: s0 + 10_000 };
    let f = make_farm(c, &sm, &rm, p);
    let h = make_user(c, &f, 100 * SOL);
    stake(c, &f, &h, 100 * SOL).expect("honest");
    c.set_slot(s0 + 1_000);
    let w = make_user(c, &f, 1 << 63);              // the mint authority mints 2^63 units and stakes them
    let st = stake(c, &f, &w, 1 << 63);
    c.set_slot(s0 + 9_000);
    let cl = claim(c, &f, &w);
    let exw = exit(c, &f, &w);
    c.set_slot(s0 + 10_001);
    let res = (claim(c, &f, &h), exit(c, &f, &h));
    let (ph, pw) = (c.balance(&h.reward_tok), c.balance(&w.reward_tok));
    r.check("econ (CONFIRMED, by design): whoever can mint the stake token takes the rewards of the time it stakes; the honest staker's stake still exits whole",
        st.is_ok() && cl.is_ok() && exw.is_ok() && res.0.is_ok() && res.1.is_ok() && c.balance(&h.stake_tok) == 100 * SOL && pw > ph, format!("{st:?} {cl:?} {res:?}"));
    obs(format!("minting 2^63 units of the stake token and staking for 80% of the schedule: the minter is paid {pw}, the honest staker of 100 tokens {ph}, of a budget {} ({} left in the vault for ever)", p.budget(), c.balance(&f.reward_vault)));
    // the same without the minter claiming: it exits unclaimed, and the others get that time's rewards back
    let (sm, rm) = (c.mint(9), c.mint_with(&TOKEN_2022, 6, false));
    let s0 = c.slot() + 10;
    c.set_slot(s0);
    let p = Params { rate: 154_000_000, start: s0, end: s0 + 10_000 };
    let f = make_farm(c, &sm, &rm, p);
    let h = make_user(c, &f, 100 * SOL);
    stake(c, &f, &h, 100 * SOL).expect("honest");
    c.set_slot(s0 + 1_000);
    let w = make_user(c, &f, 1 << 63);
    stake(c, &f, &w, 1 << 63).expect("whale");
    c.set_slot(s0 + 9_000);
    exit(c, &f, &w).expect("whale exits unclaimed");
    c.set_slot(s0 + 10_001);
    claim(c, &f, &h).expect("claim");
    obs(format!("a whale that stakes 2^63 and exits WITHOUT claiming (never an update in between): the honest staker is paid {} of {}", c.balance(&h.reward_tok), p.budget()));

    // ---- first and last slots
    let (sm, rm) = (c.mint(9), c.mint_with(&TOKEN_2022, 6, false));
    let s0 = c.slot() + 10;
    c.set_slot(s0);
    let p = Params { rate: 1_000, start: s0, end: s0 + 100 };
    let f = make_farm(c, &sm, &rm, p);
    let (u1, u2, u3) = (make_user(c, &f, 1000), make_user(c, &f, 1000), make_user(c, &f, 1000));
    stake(c, &f, &u1, 1000).expect("at the start slot");
    c.set_slot(s0 + 99);
    stake(c, &f, &u2, 1000).expect("one slot before the end");
    c.set_slot(s0 + 100);
    stake(c, &f, &u3, 1000).expect("at the end");
    c.set_slot(s0 + 5000);
    for u in [&u1, &u2, &u3] { claim(c, &f, u).expect("claim"); exit(c, &f, u).expect("exit"); }
    r.eq("econ: staked at the start slot, one slot before the end, at the end: paid 99 slots + half a slot, half a slot, nothing; all stakes back",
        (c.balance(&u1.reward_tok).div_ceil(10), c.balance(&u2.reward_tok).div_ceil(10), c.balance(&u3.reward_tok), c.balance(&f.stake_vault)), (9_950, 50, 0, 0));
}

// ================================================================ 6. the first pass again
fn first_pass(r: &mut Report, c: &mut Chain, _x: &Ctx) {
    println!("\n==== RT2 6: the first pass again, on this build ====");
    let (sm, rm) = (c.mint_with(&TOKEN_2022, 9, false), c.mint_with(&TOKEN_2022, 6, false));
    let s0 = c.slot() + 10;
    c.set_slot(s0);
    let p = Params { rate: 1_000, start: s0, end: s0 + 100_000 };
    let f = make_farm(c, &sm, &rm, p);
    let u = make_user(c, &f, 1_000_000);
    let v = make_user(c, &f, 1_000_000);
    stake(c, &f, &u, 400_000).expect("stake");
    stake(c, &f, &v, 300_000).expect("stake");
    c.set_slot(s0 + 50);
    let watch = [f.key, u.pos.pubkey(), v.pos.pubkey(), f.stake_vault, f.reward_vault, u.stake_tok, u.reward_tok, v.stake_tok, v.reward_tok];
    let before = snap(c, &watch);
    let mut bad = vec![];
    let mut n = 0;
    // instruction data: every tag with every length but its own; unknown tags
    for tag in 0u8..=255 {
        for len in 1..=40usize {
            let right = matches!((tag, len), (0, 26) | (1, 9) | (2, 1) | (3, 1));
            if right || (tag > 4 && len > 2 && tag != 255) { continue; }
            let mut d = vec![0u8; len];
            d[0] = tag;
            let accs = if tag == 2 { reward_accs(&f, &u) } else { stake_accs(&f, &u) };
            let res = c.send(&[Instruction { program_id: c.prog, accounts: accs.metas(), data: d }], &[&u.kp]);
            n += 1;
            if res.is_ok() || snap(c, &watch) != before { bad.push(format!("tag {tag} len {len}: {res:?}")); }
        }
    }
    // fewer than eight accounts
    for k in 0..8 {
        for (tag, accs) in [(3u8, stake_accs(&f, &u)), (2, reward_accs(&f, &u))] {
            let mut metas = accs.metas();
            metas.truncate(k);
            let signs = k > 2;
            let ix = Instruction { program_id: c.prog, accounts: metas, data: vec![tag] };
            let res = if signs { c.send(&[ix], &[&u.kp]) } else { c.send(&[ix], &[]) };
            n += 1;
            if res.is_ok() || snap(c, &watch) != before { bad.push(format!("tag {tag} with {k} accounts: {res:?}")); }
        }
    }
    // every pair of the eight made the same account
    for (tag, accs) in [(3u8, stake_accs(&f, &u)), (2, reward_accs(&f, &u)), (1, stake_accs(&f, &u))] {
        for i in 0..8 { for j in 0..8 {
            if i == j { continue; }
            let mut metas = accs.metas();
            metas[j] = AccountMeta { pubkey: metas[i].pubkey, is_signer: metas[j].is_signer || metas[i].is_signer, is_writable: metas[j].is_writable || metas[i].is_writable };
            let mut d = vec![tag];
            if tag == 1 { d.extend_from_slice(&5u64.to_le_bytes()); }
            let need_user = metas.iter().any(|m| m.pubkey == u.kp.pubkey() && m.is_signer);
            let extra: Vec<&AccountMeta> = metas.iter().filter(|m| m.is_signer && m.pubkey != u.kp.pubkey()).collect();
            if !extra.is_empty() { continue; }   // would need a signature nobody can give
            let ix = Instruction { program_id: c.prog, accounts: metas, data: d };
            let res = if need_user { c.send(&[ix], &[&u.kp]) } else { c.send(&[ix], &[]) };
            n += 1;
            if res.is_ok() || snap(c, &watch) != before { bad.push(format!("tag {tag}: account {j} = account {i}: {res:?}")); }
        } }
    }
    // the other user's accounts, one at a time, in the user's Exit and Claim
    for (tag, mine, theirs) in [(3u8, stake_accs(&f, &u), stake_accs(&f, &v)), (2, reward_accs(&f, &u), reward_accs(&f, &v))] {
        for (what, a) in [("their position", Accs { pos: theirs.pos, ..mine.clone() }), ("their position, to my account, me signing", Accs { pos: theirs.pos, user_tok: mine.user_tok, ..mine.clone() }),
            ("their user unsigned", Accs { user: theirs.user, user_signs: false, ..mine.clone() }), ("their position and user unsigned, to my account", Accs { pos: theirs.pos, user: theirs.user, user_signs: false, ..mine.clone() })] {
            let ix = Instruction { program_id: c.prog, accounts: a.metas(), data: vec![tag] };
            let res = if a.user_signs { c.send(&[ix], &[&u.kp]) } else { c.send(&[ix], &[]) };
            n += 1;
            if res.is_ok() || snap(c, &watch) != before { bad.push(format!("tag {tag}: {what}: {res:?}")); }
        }
    }
    r.check(&format!("first pass: {n} malformed calls (data lengths, unknown tags, fewer accounts, every repeated pair, another user's accounts): all refused, nothing changes"), bad.is_empty(), bad.iter().take(6).cloned().collect::<Vec<_>>().join(" | "));

    // extra accounts, repeated ones among them: the instruction acts as with eight
    let mut ix = exit_ix(c, &stake_accs(&f, &u));
    for k in [0usize, 1, 3, 4, 4, 7] { let m = ix.accounts[k].clone(); ix.accounts.push(m); }
    ix.accounts.push(meta(v.stake_tok, false, true));
    let b = c.balance(&u.stake_tok);
    let res = c.send(&[ix], &[&u.kp]);
    r.check("first pass: Exit with seven more accounts (six of them repeats of the eight): returns exactly the stake, nothing else moves", res.is_ok() && c.balance(&u.stake_tok) == b + 400_000 && c.balance(&v.stake_tok) == 700_000, format!("{res:?}"));
    stake(c, &f, &u, 400_000).expect("restake");

    // a fresh position account: nobody but its key can make it a position; a third party cannot stake into it
    let victim = make_user(c, &f, 1000);
    let mal = make_user(c, &f, 1000);
    let a = Accs { pos: victim.pos.pubkey(), pos_signs: false, ..stake_accs(&f, &mal) };
    let res = c.send(&[stake_ix(c, &a, 1)], &[&mal.kp]);
    r.check("first pass: a fresh position account cannot be taken by another user (the account must sign)", res.is_err() && c.u64_at(&victim.pos.pubkey(), 0) == 0, format!("{res:?}"));
    r.ok("first pass: its owner then stakes into it", stake(c, &f, &victim, 1000));
    // an existing position signing again does not start anew
    c.set_slot(s0 + 80);
    let before_pos = chain_pos(c, &victim.pos.pubkey());
    let ix = stake_ix(c, &Accs { pos_signs: true, ..stake_accs(&f, &victim) }, 0);
    let res = c.send(&[ix], &[&victim.kp, &victim.pos]);
    r.check("first pass: an existing position that signs again is not reset", res.is_ok() && chain_pos(c, &victim.pos.pubkey()).amount == before_pos.amount && chain_pos(c, &victim.pos.pubkey()).rewards >= before_pos.rewards, format!("{res:?}"));
    // a position used as a farm, a farm as a position, Open on a position, Open on an open farm with new vaults
    let o = prepare(c, &sm, &rm, Params { rate: 1, start: c.slot() + 5, end: c.slot() + 10 });
    let mut ix = open_ix(c, &f.key, &o.funder.pubkey(), &o.funder_tok, &o.reward_vault, &rm, &o.auth, &TOKEN_2022, &o.stake_vault, o.bump, o.p);
    ix.accounts[0].is_signer = false;
    let res = c.send(&[ix], &[&o.funder]);
    r.check("first pass: an open farm cannot be opened again (it cannot even sign)", res.is_err() && c.key_at(&f.key, 16) == f.stake_vault, format!("{res:?}"));

    // someone else's Exit cannot be bricked: gifts to both vaults, dust positions, updates, then the victim exits and claims
    let donor = c.token_account(&sm, &c.payer.pubkey());
    c.mint_to(&sm, &donor, 1_000_000);
    let d = { let mut d = vec![12u8]; d.extend_from_slice(&777u64.to_le_bytes()); d.push(9); d };
    c.send(&[t22(vec![meta(donor, false, true), meta(sm, false, false), meta(f.stake_vault, false, true), meta(c.payer.pubkey(), true, false)], d)], &[]).expect("gift");
    for _ in 0..30 { let m = make_user(c, &f, 10); stake(c, &f, &m, 1).expect("dust"); claim(c, &f, &m).expect("dust claim"); exit(c, &f, &m).expect("dust exit"); let s = c.slot() + 1; c.set_slot(s); }
    let b = (c.balance(&victim.stake_tok), c.balance(&victim.reward_tok));
    let res = (claim(c, &f, &victim), exit(c, &f, &victim));
    r.check("first pass: after gifts, dust positions and updates by others the victim claims and exits whole", res.0.is_ok() && res.1.is_ok() && c.balance(&victim.stake_tok) == b.0 + 1000 && c.balance(&victim.reward_tok) > b.1, format!("{res:?}"));

    // one user, many positions
    let many = make_user(c, &f, 1_000_000);
    let mut poss = vec![];
    for _ in 0..40 { let pos = c.fresh(POS_SIZE, &c.prog.clone()); let mu = User { kp: Keypair::try_from(&many.kp.to_bytes()[..]).unwrap(), stake_tok: many.stake_tok, reward_tok: many.reward_tok, pos }; stake(c, &f, &mu, 1000).expect("stake"); poss.push(mu); }
    let s = c.slot() + 100;
    c.set_slot(s);
    let mut ok = true;
    for mu in &poss { ok &= claim(c, &f, mu).is_ok() && exit(c, &f, mu).is_ok(); }
    r.check("first pass: one user with 40 positions: each claims and exits; the stake is back to the unit", ok && c.balance(&many.stake_tok) == 1_000_000, String::new());
    // cross-farm: a position of this farm in a second farm that shares nothing; vaults of the first in the second
    let f2 = make_farm(c, &sm, &rm, Params { rate: 1, start: c.slot() + 5, end: c.slot() + 10 });
    let before = snap(c, &[f.key, f.stake_vault, f.reward_vault, f2.key, f2.stake_vault, f2.reward_vault]);
    let tries = [
        exit_ix(c, &Accs { farm: f2.key, ..stake_accs(&f, &u) }),
        exit_ix(c, &Accs { farm: f2.key, vault: f2.stake_vault, auth: f2.auth, ..stake_accs(&f, &u) }),
        exit_ix(c, &Accs { vault: f2.stake_vault, ..stake_accs(&f, &u) }),
        exit_ix(c, &Accs { auth: f2.auth, ..stake_accs(&f, &u) }),
        claim_ix(c, &Accs { farm: f2.key, vault: f2.reward_vault, auth: f2.auth, ..reward_accs(&f, &u) }),
        claim_ix(c, &Accs { vault: f2.reward_vault, ..reward_accs(&f, &u) }),
        claim_ix(c, &Accs { auth: f2.auth, ..reward_accs(&f, &u) }),
    ];
    let mut went = 0;
    for ix in tries { if c.send(&[ix], &[&u.kp]).is_ok() { went += 1; } }
    r.check("first pass: a position, a vault or an authority of one farm used with another: refused, nothing changes", went == 0 && snap(c, &[f.key, f.stake_vault, f.reward_vault, f2.key, f2.stake_vault, f2.reward_vault]) == before, format!("{went} went through"));
}

// ================================================================ 5b. staking only when the accumulator ticks
/// The accumulator `acc` is an integer: it rises by one each time `total / scale` reward units have been released, which
/// takes `total * duration / 2^64` slots. A staker present only when it ticks is paid as if it had been staked all along.
fn jit(r: &mut Report, c: &mut Chain, fixtures: &std::path::Path) {
    println!("\n==== RT2 5b: staking only at the accumulator's ticks ====");
    load_fixture(c, fixtures, &LEAN);
    let supply = c.u64_at(&LEAN, 36);
    for (name, sm, budget, dur, honest, att, window) in [
        ("$LEAN staked and paid: budget 10% of supply over a month, 10% of supply staked, attacker 0.2% of supply", LEAN, supply / 10, 6_480_000u64, supply / 10, supply / 500, 12_000u64),
        ("$LEAN staked and paid: budget 1% of supply over a year, 30% of supply staked, attacker 0.3% of supply", LEAN, supply / 100, 78_840_000, supply / 10 * 3, supply / 300, 60_000),
        ("lSOL staked (whole present supply, 325 lSOL), $LEAN paid over a month, attacker 3 lSOL", LSOL, supply / 10, 6_480_000, 325 * SOL, 3 * SOL, 3_000),
    ] {
        load_fixture(c, fixtures, &sm);
        let rate = budget / dur;
        let mut res = vec![];
        for jit in [true, false] {
            let s0 = c.slot() + 10;
            c.set_slot(s0);
            let p = Params { rate, start: s0, end: s0 + dur };
            let o = prepare(c, &sm, &LEAN, p);
            o.send(c).expect("open");
            let f = o.farm();
            let h = make_user(c, &f, honest);
            let a = make_user(c, &f, att);
            stake(c, &f, &h, honest).expect("honest");
            let (mut staked_slots, mut cycles, mut txs) = (0u64, 0u64, 0u64);
            if !jit {
                stake(c, &f, &a, att).expect("attacker, all along");
                c.set_slot(s0 + window);
                staked_slots = window;
            } else {
                // the ticks the 64-bit accumulator had (scale = (2^64 - 1) / budget, one tick every
                // total / scale reward units): the attacker stakes one slot before each and leaves at it
                let scale = (u64::MAX / p.budget()) as u128;
                let period = (((honest as u128 + att as u128).div_ceil(scale)).div_ceil(rate as u128) as u64).max(2);
                let mut k = 1u64;
                loop {
                    let tick = s0 + k * period;
                    if tick >= s0 + window { break; }
                    c.set_slot(tick - 1);
                    stake(c, &f, &a, att).expect("attacker stakes just before the old tick");
                    let dt = 1u64;
                    c.set_slot(tick);
                    k += 1;
                    let ixs = [claim_ix(c, &reward_accs(&f, &a)), exit_ix(c, &stake_accs(&f, &a))];
                    c.send(&ixs, &[&a.kp]).expect("attacker claims and exits at the tick");
                    staked_slots += dt;
                    cycles += 1;
                    txs += 2;
                }
                c.set_slot(s0 + window);
            }
            claim(c, &f, &a).expect("claim");
            claim(c, &f, &h).expect("claim");
            res.push((c.balance(&a.reward_tok), c.balance(&h.reward_tok), staked_slots, cycles, txs));
        }
        let (j, full) = (res[0], res[1]);
        let step_slots = honest as f64 * dur as f64 / 18446744073709551616.0;
        // its share by stake and time, of what the schedule released while it was staked
        let fair = rate as u128 * j.2 as u128 * att as u128 / (honest as u128 + att as u128);
        obs(format!("{name}: the 64-bit accumulator ticked every {step_slots:.2} slots. Over {window} slots a staker present ALL the time is paid {}; the staker present only at those ticks, staked {} of {window} slots ({:.1}% of the time, {} cycles), is paid {} = {:.2}% of the full-time pay; its share by stake and time is {fair}",
            full.0, j.2, 100.0 * j.2 as f64 / window as f64, j.3, j.0, 100.0 * j.0 as f64 / full.0 as f64));
        // each cycle settles once and updates the schedule twice: under three units of rounding a cycle
        r.check(&format!("jit (closed): {name}: staked {:.1}% of the time, paid {} against a share by stake and time of {fair} (under 3 units of rounding a cycle, {} cycles), {:.2}% of a full-time staker's pay", 100.0 * j.2 as f64 / window as f64, j.0, j.3, 100.0 * j.0 as f64 / full.0 as f64),
            (j.0 as u128) <= fair && (j.0 as u128) + 3 * j.3 as u128 + 3 >= fair, String::new());
    }
}

// ================================================================ what the token programs do beyond the assumed spec
fn beyond_spec(r: &mut Report, c: &mut Chain, _x: &Ctx) {
    println!("\n==== RT2 4c: delegates and wrapped SOL (where the token programs do more than the standard assumes) ====");
    for prog in [TOKEN, TOKEN_2022] {
        let m = c.mint_with(&prog, 6, false);
        let s0 = c.slot() + 10;
        c.set_slot(s0);
        let p = Params { rate: 1_000, start: s0, end: s0 + 1000 };
        let f = make_farm(c, &m, &m, p);
        // Olga approves Dan as delegate of her account for 600; Dan stakes from HER account into HIS position
        let olga = make_user(c, &f, 1_000);
        let dan = make_user(c, &f, 0);
        let mut d = vec![4u8];
        d.extend_from_slice(&600u64.to_le_bytes());
        c.send(&[Instruction { program_id: prog, accounts: vec![meta(olga.stake_tok, false, true), meta(dan.kp.pubkey(), false, false), meta(olga.kp.pubkey(), true, false)], data: d }], &[&olga.kp]).expect("approve");
        let ix = stake_ix(c, &Accs { user_tok: olga.stake_tok, pos_signs: true, ..stake_accs(&f, &dan) }, 600);
        let res = c.send(&[ix], &[&dan.kp, &dan.pos]);
        r.check(&format!("delegate ({}): a Stake signed by a DELEGATE of somebody else's account is refused (error 8: the token account is not the signer's own); nothing moves", pname(&prog)),
            res.as_ref().err().is_some_and(|e| e.contains(&custom(8))) && c.balance(&olga.stake_tok) == 1_000 && c.balance(&f.stake_vault) == 0, format!("{res:?}"));
        r.ok(&format!("delegate ({}): the owner herself stakes from that account", pname(&prog)), stake(c, &f, &olga, 600));
        // the same for the funder of an Open
        let p2 = Params { rate: 10, start: c.slot() + 5, end: c.slot() + 15 };
        let o = prepare(c, &m, &m, p2);
        let rich = c.token_account(&m, &olga.kp.pubkey());
        c.mint_to(&m, &rich, 1_000);
        let mut d = vec![4u8];
        d.extend_from_slice(&1_000u64.to_le_bytes());
        c.send(&[Instruction { program_id: prog, accounts: vec![meta(rich, false, true), meta(o.funder.pubkey(), false, false), meta(olga.kp.pubkey(), true, false)], data: d }], &[&olga.kp]).expect("approve");
        let mut ix = o.ix(c);
        ix.accounts[2] = meta(rich, false, true);
        let res = c.send(&[ix], &[&o.farm, &o.funder]);
        r.check(&format!("delegate ({}): an Open funded from an account the funder is only a delegate of is refused (error 8)", pname(&prog)),
            res.as_ref().err().is_some_and(|e| e.contains(&custom(8))) && c.balance(&rich) == 1_000, format!("{res:?}"));
    }
    // wrapped SOL: the native mints of both programs; a real native account as a vault is refused at Open
    let native22 = address!("9pan9bMn5HatX4EJdBwg9VgCa7Uz5HL8N1m5D3NdXejP");
    let made = c.send(&[t22(vec![meta(c.payer.pubkey(), true, true), meta(native22, false, true), meta(SYSTEM, false, false)], vec![31])], &[]);
    let mut out = vec![];
    for (prog, mint) in [(TOKEN_2022, native22), (TOKEN, address!("So11111111111111111111111111111111111111112"))] {
        if c.account(&mint).data.is_empty() {
            // the SPL native mint is not in LiteSVM's genesis: put one (82 bytes, 9 decimals, initialized)
            let mut d = vec![0u8; 82]; d[44] = 9; d[45] = 1;
            c.svm.set_account(mint, Account { lamports: SOL, data: d, owner: prog, ..Default::default() }).unwrap();
        }
        let other_mint = c.mint_with(&prog, 6, false);
        for stake_side in [true, false] {
            let s0 = c.slot() + 10;
            c.set_slot(s0);
            let p = Params { rate: 10, start: s0 + 5, end: s0 + 100 };
            let (sm, rm) = if stake_side { (mint, other_mint) } else { (other_mint, mint) };
            let farm = c.fresh(FARM_SIZE, &c.prog.clone());
            let (auth, bump) = authority(c, &farm.pubkey());
            let (sv, rv) = (c.token_account(&sm, &auth), c.token_account(&rm, &auth));
            let funder = c.wallet();
            let ft = c.token_account(&rm, &funder.pubkey());
            if rm == mint { let mut a = c.account(&ft); a.lamports += p.budget(); c.svm.set_account(ft, a).unwrap(); c.send(&[Instruction { program_id: prog, accounts: vec![meta(ft, false, true)], data: vec![17] }], &[]).expect("sync native"); } else { c.mint_to(&rm, &ft, p.budget()); }
            let native_flag = c.data(if stake_side { &sv } else { &rv })[109];
            let res = c.send(&[open_ix(c, &farm.pubkey(), &funder.pubkey(), &ft, &rv, &rm, &auth, &prog, &sv, bump, p)], &[&farm, &funder]);
            out.push((pname(&prog), stake_side, native_flag, res.as_ref().err().is_some_and(|e| e.contains(&custom(5)))));
        }
    }
    r.check("beyond the spec: a real wrapped-SOL account (native flag set by the token program) as stake or reward vault is refused at Open with error 5, under both programs", made.is_ok() && out.iter().all(|o| o.2 == 1 && o.3), format!("{made:?} {out:?}"));
}

pub fn run(r: &mut Report, c: &mut Chain, x: &Ctx, fixtures: &std::path::Path, want: &dyn Fn(&str) -> bool) {
    if want("beyond") { beyond_spec(r, c, x); }
    if want("jit") { jit(r, c, fixtures); }
    if want("mixed") { mixed(r, c, x); }
    if want("users") { user_accounts(r, c, x); }
    if want("econ") { economics(r, c, x, fixtures); }
    if want("first") { first_pass(r, c, x); }
}
