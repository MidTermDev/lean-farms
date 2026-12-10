//! Second red-team pass, mechanical parts: the alias matrix (item 5) and the dispatch fuzz (item 7).
//!   RT2=1 ONLY=5 MAINNET_ELF=../farm/tests/fixtures/mainnet ./target/release/lean-proof-market-tests
//!   RT2=1 ONLY=7 ...

use super::*;
use super::rt2::{lean_bounty, win, raw_token, st};
use super::vaults::{contribute, lean_wallet, canonical, post_canonical_sol_ix, refund_contribution_ix, refund_contribution_lean_ix,
    contribute_sol_ix, contribute_lean_ix, real_market, load_fixture, sweep_ix, LEAN};

pub struct Case {
    pub name: &'static str,
    pub treasury: bool,
    pub ix: Instruction,
    pub signers: Vec<Keypair>,
    pub snap: LiteSVM,
    pub pos: Vec<&'static str>,
    pub specials: Vec<(&'static str, Address)>,
    pub mint: Address,
}

fn kc(k: &Keypair) -> Keypair { k.insecure_clone() }

/// Sends one instruction; a signer flag is kept only for keys we hold. Never panics on a missing key.
fn try_send(c: &mut Chain, ix: &Instruction, held: &[Keypair]) -> Result<(), String> {
    let mut ix = ix.clone();
    for m in ix.accounts.iter_mut() {
        if m.is_signer && !held.iter().any(|k| k.pubkey() == m.pubkey) { m.is_signer = false; }
    }
    let mut sig: Vec<&Keypair> = vec![];
    for k in held {
        if ix.accounts.iter().any(|m| m.is_signer && m.pubkey == k.pubkey()) && !sig.iter().any(|s| s.pubkey() == k.pubkey()) { sig.push(k); }
    }
    c.send(&[ix], &sig).map(|_| ())
}

fn crash(e: &str) -> bool {
    ["ProgramFailedToComplete", "AccessViolation", "ComputationalBudgetExceeded", "ProgramEnvironmentSetupFailure", "UnsupportedProgramId", "CallDepth", "InvalidRealloc"].iter().any(|k| e.contains(k))
}

pub fn build(c: &mut Chain, fixtures: &std::path::Path) -> Vec<Case> {
    load_fixture(c, fixtures, &LEAN);
    let m = real_market(c);
    let t = c.now();
    // the "other" live accounts every case can be handed
    let os = { let s = c.wallet(); post_sol(c, &m, s, t + 300 * DAY, SOL).unwrap() };
    let carl = c.wallet();
    let rs = contribute(c, &m, &os, &carl, None, MIN_SOL).unwrap();
    let ol = lean_bounty(c, &m, t + 300 * DAY, 5_000_000);
    let (dora, _da) = lean_wallet(c, &m, 9_000_000);
    let rl = contribute(c, &m, &ol, &dora, None, 2_000_000).unwrap();
    // a treasury on a test-mint market
    let mt = market(c, None);
    let pool = amm_pool(c, &mt.mint, SOL, 100_000_000_000);
    let tconfig = Keypair::new();
    let amm = c.amm;
    let tr = make_treasury(c, &tconfig, &mt.config, &mt.mint, amm, pool).expect("treasury");
    c.mint_to(&TOKEN_2022, &mt.mint, &tr.lean_acct, 50_000_000);
    c.fund(&tr.tconfig, 50_000_000);
    let tb = post_lean(c, &mt, tr.admin.insecure_clone(), Some((tr.auth, tr.lean_acct)), c.now() + 300 * DAY, 0).unwrap();
    let base = c.svm.clone();
    let sp_m: Vec<(&'static str, Address)> = vec![("market-program", c.market), ("token2022", TOKEN_2022), ("system", SYSTEM), ("config", m.config),
        ("other-SOL-bounty", os.key), ("other-LEAN-bounty", ol.key), ("other-vault", ol.vault), ("other-SOL-receipt", rs), ("other-LEAN-receipt", rl), ("mint", m.mint)];
    let sp_t: Vec<(&'static str, Address)> = vec![("market-program", c.market), ("treasury-program", c.treasury), ("token2022", TOKEN_2022), ("system", SYSTEM), ("config", mt.config),
        ("tconfig", tr.tconfig), ("treasury-bounty", tb.key), ("treasury-bounty-vault", tb.vault), ("mint", mt.mint), ("treasury-lean-acct", tr.lean_acct)];
    let mut out: Vec<Case> = vec![];
    macro_rules! case {
        ($name:expr, $treasury:expr, $pos:expr, $body:expr) => {{
            c.svm = base.clone();
            c.set_now(t);
            let (ix, signers): (Instruction, Vec<Keypair>) = $body;
            assert_eq!(ix.accounts.len(), $pos.len(), "{}", $name);
            // the unmutated instruction must go through
            let snap = c.svm.clone();
            try_send(c, &ix, &signers).unwrap_or_else(|e| panic!("case {} does not pass unmutated: {e}", $name));
            c.svm = snap.clone();
            out.push(Case { name: $name, treasury: $treasury, ix, signers, snap, pos: $pos, specials: if $treasury { sp_t.clone() } else { sp_m.clone() }, mint: if $treasury { mt.mint } else { m.mint } });
        }};
    }
    // ---- market
    case!("InitConfig", false, vec!["admin", "config", "checker", "fee_vault", "mint", "canon_base", "system"], {
        let admin = c.wallet(); let config = Keypair::new(); let checker = c.wallet(); let fv = c.wallet();
        c.send(&[c.create_account(&c.payer.pubkey(), &config.pubkey(), CONFIG, &c.market)], &[&config]).unwrap();
        (init_config_ix(c, &admin.pubkey(), &config.pubkey(), &checker.pubkey(), &fv.pubkey(), &m.mint, DELAY, GRACE), vec![admin, config])
    });
    case!("SetConfig", false, vec!["admin", "config", "new_admin", "checker", "fee_vault"], {
        let na = c.wallet(); let nc = c.wallet(); let fv = c.wallet();
        (set_config_ix(c, &m.admin.pubkey(), &m.config, &na.pubkey(), &nc.pubkey(), &fv.pubkey(), DELAY, GRACE), vec![kc(&m.admin)])
    });
    case!("PostSol", false, vec!["sponsor", "bounty", "config", "system", "canon_base"], {
        let s = c.wallet(); let b = Keypair::new();
        c.send(&[c.create_account(&s.pubkey(), &b.pubkey(), BOUNTY, &c.market)], &[&s, &b]).unwrap();
        (post_sol_ix(c, &s.pubkey(), &b.pubkey(), &m.config, t + DAY), vec![s, b])
    });
    case!("PostSolCanonical", false, vec!["sponsor", "bounty", "config", "system", "canon_base"], {
        let s = c.wallet();
        let h: [[u8; 32]; 4] = [[9; 32], [8; 32], [7; 32], [6; 32]];
        let (addr, _) = canonical(c, &m.config, 0, &h);
        c.fund(&addr, rent(BOUNTY));
        (post_canonical_sol_ix(c, &s.pubkey(), &m.config, &h), vec![s])
    });
    case!("PostLean", false, vec!["sponsor", "bounty", "config", "system", "canon_base", "refund_owner", "vault", "vault_auth"], {
        let s = c.wallet(); let b = Keypair::new(); let ro = c.wallet();
        let (va, bump) = Address::find_program_address(&[b"vlt1", b.pubkey().as_ref()], &c.market);
        let vault = Chain::ata_address(&TOKEN_2022, &m.mint, &va);
        c.send(&[c.create_account(&s.pubkey(), &b.pubkey(), BOUNTY, &c.market), c.create_ata(&TOKEN_2022, &m.mint, &va)], &[&s, &b]).unwrap();
        (post_lean_ix(c, &s.pubkey(), &b.pubkey(), &m.config, t + DAY, &ro.pubkey(), &vault, &va, bump), vec![s, b])
    });
    case!("Submit", false, vec!["prover", "bounty", "payee"], {
        let s = c.wallet(); let b = post_sol(c, &m, s, t + DAY, SOL).unwrap();
        let p = c.wallet(); let payee = c.wallet();
        (submit_ix(c, &p.pubkey(), &b.key, &payee.pubkey(), &[5; 32]), vec![p])
    });
    case!("AwardSol", false, vec!["checker", "config", "bounty", "payee"], {
        let s = c.wallet(); let b = post_sol(c, &m, s, t + DAY, SOL).unwrap();
        let p = c.wallet(); let payee = c.wallet();
        submit(c, &b, &p, &payee.pubkey()).unwrap();
        (award_ix(c, &m.checker.pubkey(), &m.config, &b.key, &payee.pubkey(), 0, &[5; 32], &[6; 32]), vec![kc(&m.checker)])
    });
    case!("AwardLean", false, vec!["checker", "config", "bounty", "payee"], {
        let b = lean_bounty(c, &m, t + DAY, 5_000_000);
        let p = c.wallet(); let payee = c.wallet();
        submit(c, &b, &p, &payee.pubkey()).unwrap();
        (award_ix(c, &m.checker.pubkey(), &m.config, &b.key, &payee.pubkey(), 0, &[5; 32], &[6; 32]), vec![kc(&m.checker)])
    });
    case!("Veto", false, vec!["admin", "config", "bounty"], {
        let s = c.wallet(); let b = post_sol(c, &m, s, t + DAY, SOL).unwrap();
        let p = c.wallet(); let payee = c.wallet();
        submit(c, &b, &p, &payee.pubkey()).unwrap();
        award(c, &m, &b, &payee.pubkey(), 0).unwrap();
        (veto_ix(c, &m.admin.pubkey(), &m.config, &b.key), vec![kc(&m.admin)])
    });
    case!("ReleaseSol(receipt left)", false, vec!["bounty", "winner", "fee_vault", "sponsor"], {
        let s = c.wallet(); let b = post_sol(c, &m, s, t + DAY, SOL).unwrap();
        let al = c.wallet(); contribute(c, &m, &b, &al, None, MIN_SOL).unwrap();
        let payee = c.wallet(); win(c, &m, &b, &payee.pubkey()).unwrap();
        (release_sol_ix(c, &b.key, &payee.pubkey(), &m.fee_vault, &b.sponsor.pubkey()), vec![])
    });
    case!("ReleaseSol(closes)", false, vec!["bounty", "winner", "fee_vault", "sponsor"], {
        let s = c.wallet(); let b = post_sol(c, &m, s, t + DAY, SOL).unwrap();
        let payee = c.wallet(); win(c, &m, &b, &payee.pubkey()).unwrap();
        (release_sol_ix(c, &b.key, &payee.pubkey(), &m.fee_vault, &b.sponsor.pubkey()), vec![])
    });
    case!("ReleaseLean(closes)", false, vec!["bounty", "to", "sponsor", "vault", "vault_auth", "mint", "token_program"], {
        let b = lean_bounty(c, &m, t + DAY, 5_000_000);
        let payee = c.wallet(); win(c, &m, &b, &payee.pubkey()).unwrap();
        let to = c.ata(&TOKEN_2022, &m.mint, &payee.pubkey());
        (release_lean_ix(c, &b, &to, &m.mint), vec![])
    });
    case!("ReleaseLean(receipt left)", false, vec!["bounty", "to", "sponsor", "vault", "vault_auth", "mint", "token_program"], {
        let b = lean_bounty(c, &m, t + DAY, 5_000_000);
        let (al, _) = lean_wallet(c, &m, 3_000_000); contribute(c, &m, &b, &al, None, 2_000_000).unwrap();
        let payee = c.wallet(); win(c, &m, &b, &payee.pubkey()).unwrap();
        let to = c.ata(&TOKEN_2022, &m.mint, &payee.pubkey());
        (release_lean_ix(c, &b, &to, &m.mint), vec![])
    });
    case!("RefundSol(expired, receipt left)", false, vec!["bounty", "sponsor"], {
        let s = c.wallet(); let b = post_sol(c, &m, s, t + DAY, SOL).unwrap();
        let al = c.wallet(); contribute(c, &m, &b, &al, None, MIN_SOL).unwrap();
        c.set_now(t + DAY + GRACE + 1);
        (refund_sol_ix(c, &b.key, &b.sponsor.pubkey(), false), vec![])
    });
    case!("RefundSol(cancel)", false, vec!["bounty", "sponsor"], {
        let s = c.wallet(); let b = post_sol(c, &m, s, t + DAY, SOL).unwrap();
        (refund_sol_ix(c, &b.key, &b.sponsor.pubkey(), true), vec![kc(&b.sponsor)])
    });
    case!("RefundLean(expired, closes)", false, vec!["bounty", "sponsor", "to", "vault", "vault_auth", "mint", "token_program"], {
        let b = lean_bounty(c, &m, t + DAY, 5_000_000);
        c.set_now(t + DAY + GRACE + 1);
        (refund_lean_ix(c, &b, &m.mint, false), vec![])
    });
    case!("RefundLean(expired, receipt left)", false, vec!["bounty", "sponsor", "to", "vault", "vault_auth", "mint", "token_program"], {
        let b = lean_bounty(c, &m, t + DAY, 5_000_000);
        let (al, _) = lean_wallet(c, &m, 3_000_000); contribute(c, &m, &b, &al, None, 2_000_000).unwrap();
        c.set_now(t + DAY + GRACE + 1);
        (refund_lean_ix(c, &b, &m.mint, false), vec![])
    });
    case!("ContributeSol(new receipt)", false, vec!["contributor", "bounty", "receipt", "config", "system"], {
        let s = c.wallet(); let b = post_sol(c, &m, s, t + DAY, SOL).unwrap();
        let al = c.wallet(); let rk = Keypair::new();
        c.send(&[c.create_account(&al.pubkey(), &rk.pubkey(), RECEIPT, &c.market)], &[&al, &rk]).unwrap();
        (contribute_sol_ix(c, &al.pubkey(), &b.key, &rk.pubkey(), &m.config, MIN_SOL), vec![al])
    });
    case!("ContributeLean(new receipt)", false, vec!["contributor", "bounty", "receipt", "config", "from", "vault", "mint", "token_program"], {
        let b = lean_bounty(c, &m, t + DAY, 5_000_000);
        let (al, aa) = lean_wallet(c, &m, 3_000_000); let rk = Keypair::new();
        c.send(&[c.create_account(&al.pubkey(), &rk.pubkey(), RECEIPT, &c.market)], &[&al, &rk]).unwrap();
        (contribute_lean_ix(c, &al.pubkey(), &b, &rk.pubkey(), &m.config, &aa, &m.mint, 2_000_000), vec![al])
    });
    case!("RefundContributionSol", false, vec!["bounty", "receipt", "contributor"], {
        let s = c.wallet(); let b = post_sol(c, &m, s, t + DAY, SOL).unwrap();
        let al = c.wallet(); let ra = contribute(c, &m, &b, &al, None, MIN_SOL).unwrap();
        c.set_now(t + DAY + GRACE + 1);
        (refund_contribution_ix(c, &b.key, &ra, &al.pubkey()), vec![])
    });
    case!("RefundContributionLean", false, vec!["bounty", "receipt", "contributor", "to", "vault", "vault_auth", "mint", "token_program"], {
        let b = lean_bounty(c, &m, t + DAY, 5_000_000);
        let (al, aa) = lean_wallet(c, &m, 3_000_000); let ra = contribute(c, &m, &b, &al, None, 2_000_000).unwrap();
        c.set_now(t + DAY + GRACE + 1);
        (refund_contribution_lean_ix(c, &b, &ra, &al.pubkey(), &aa, &m.mint), vec![])
    });
    // ---- treasury
    case!("T.Init", true, vec!["admin", "tconfig", "auth", "wsol", "lean_acct", "lean_mint", "market_program", "market_config", "amm_program", "pool", "buyback_authority", "system"], {
        let admin = c.wallet(); let bb = c.wallet(); let tk = Keypair::new();
        let (auth, bump) = Address::find_program_address(&[b"trs1", tk.pubkey().as_ref()], &c.treasury);
        let wsol = c.ata(&TOKEN, &NATIVE_MINT, &auth);
        let la = c.ata(&TOKEN_2022, &mt.mint, &auth);
        c.send(&[c.create_account(&c.payer.pubkey(), &tk.pubkey(), 336, &c.treasury)], &[&tk]).unwrap();
        (t_init_ix(c, &admin.pubkey(), &tk.pubkey(), &auth, &wsol, &la, &mt.mint, &mt.config, &tr.amm, &tr.pool.key, &bb.pubkey(), bump, MAX_IN, INTERVAL), vec![admin, tk])
    });
    case!("T.Set", true, vec!["admin", "tconfig", "new_admin", "buyback_authority"], {
        let na = c.wallet(); let nb = c.wallet();
        (t_set_ix(c, &tr.admin.pubkey(), &tr.tconfig, &na.pubkey(), &nb.pubkey(), MAX_IN, INTERVAL), vec![kc(&tr.admin)])
    });
    case!("T.Buyback", true, vec!["buyback_authority", "tconfig", "auth", "wsol", "lean_acct", "amm_program", "pool", "amm_auth", "native_mint", "lean_mint", "amm_vault_in", "amm_vault_out", "token_program", "token_2022", "system"], {
        (buyback_ix(c, &tr, &mt.mint, 1_000_000, 1), vec![kc(&tr.buyback)])
    });
    case!("T.Fund", true, vec!["admin", "tconfig", "auth", "lean_acct", "bounty", "vault", "lean_mint", "token_2022"], {
        (fund_ix(c, &tr, &tb, &mt.mint, 10_000_000), vec![kc(&tr.admin)])
    });
    case!("T.Sweep", true, vec!["tconfig", "auth", "from", "lean_acct", "lean_mint", "token_2022"], {
        let stray = raw_token(c, &mt.mint, &tr.auth).unwrap();
        c.mint_to(&TOKEN_2022, &mt.mint, &stray, 3_000_000);
        (sweep_ix(c, &tr, &stray, &mt.mint), vec![])
    });
    c.svm = base;
    out
}

type Snap = Vec<(Address, u64, Vec<u8>, Address)>;
fn snap_of(c: &Chain, keys: &[Address]) -> Snap { keys.iter().map(|k| { let a = c.account(k); (*k, a.lamports, a.data, a.owner) }).collect() }

/// Conservation and the escrow invariant over the watched accounts, before and after.
fn invariants(c: &Chain, pre: &Snap, post: &Snap, mint: &Address) -> Result<(), String> {
    let lam = |s: &Snap| s.iter().map(|x| x.1 as u128).sum::<u128>();
    if lam(pre) != lam(post) { return Err(format!("lamports not conserved over the named accounts: {} -> {}", lam(pre), lam(post))); }
    let tok = |s: &Snap| s.iter().filter(|x| x.3 == TOKEN_2022 && x.2.len() >= 165 && x.2[0..32] == *mint.as_ref() && x.2[108] != 0)
        .map(|x| u64::from_le_bytes(x.2[64..72].try_into().unwrap()) as u128).sum::<u128>();
    if tok(pre) != tok(post) { return Err(format!("$LEAN not conserved over the named accounts: {} -> {}", tok(pre), tok(post))); }
    for x in post {
        if x.3 == c.market && x.2.len() == BOUNTY && x.2[0..8] == 0x3259544e424d504cu64.to_le_bytes() && (1..=3).contains(&x.2[8]) {
            let u = |o: usize| u64::from_le_bytes(x.2[o..o + 8].try_into().unwrap());
            if x.2[9] == 0 {
                if (x.1 as u128) < u(176) as u128 + u(456) as u128 { return Err(format!("SOL bounty {} holds {} < base {} + contributed {}", x.0, x.1, u(176), u(456))); }
            } else {
                let v = Address::try_from(&x.2[112..144]).unwrap();
                let va = c.account(&v);
                let amt = if va.data.len() >= 72 { u64::from_le_bytes(va.data[64..72].try_into().unwrap()) } else { 0 };
                if amt < u(456) { return Err(format!("$LEAN bounty {} vault holds {} < contributed {}", x.0, amt, u(456))); }
            }
        }
    }
    Ok(())
}

pub fn matrix(r: &mut Report, c: &mut Chain, fixtures: &std::path::Path) {
    println!("\n---- item 5: alias matrix ----");
    let cases = build(c, fixtures);
    let verbose = std::env::var("VERBOSE").is_ok();
    let (mut tot_ref, mut tot_same, mut tot_other, mut tot_crash, mut tot_bad) = (0u32, 0u32, 0u32, 0u32, 0u32);
    let mut errs: std::collections::BTreeMap<String, u32> = Default::default();
    println!("{:<34} {:>3} {:>9} {:>8} {:>14} {:>14} {:>9} {:>6}", "instruction", "n", "mutations", "refused", "ok=baseline", "ok,differs", "inv.fail", "crash");
    let mut review: Vec<String> = vec![];
    for cs in &cases {
        let n = cs.ix.accounts.len();
        let mut watch: Vec<Address> = cs.ix.accounts.iter().map(|m| m.pubkey).collect();
        for (_, k) in &cs.specials { if !watch.contains(k) { watch.push(*k); } }
        // baseline
        c.svm = cs.snap.clone();
        let pre = snap_of(c, &watch);
        try_send(c, &cs.ix, &cs.signers).unwrap();
        let base_post = snap_of(c, &watch);
        if let Err(e) = invariants(c, &pre, &base_post, &cs.mint) { review.push(format!("BASELINE {} breaks an invariant: {e}", cs.name)); }
        // mutations
        let mut muts: Vec<(String, Instruction)> = vec![];
        for i in 0..n { for j in 0..n { if i != j && cs.ix.accounts[i].pubkey != cs.ix.accounts[j].pubkey {
            let mut ix = cs.ix.clone();
            ix.accounts[j].pubkey = cs.ix.accounts[i].pubkey;
            muts.push((format!("{}[{j}] := {}[{i}]", cs.pos[j], cs.pos[i]), ix));
        } } }
        for p in 0..n { for (sn, sk) in &cs.specials { if cs.ix.accounts[p].pubkey != *sk {
            let mut ix = cs.ix.clone();
            ix.accounts[p].pubkey = *sk;
            muts.push((format!("{}[{p}] := <{sn}>", cs.pos[p]), ix));
        } } }
        let (mut n_ref, mut n_same, mut n_other, mut n_crash, mut n_bad) = (0u32, 0u32, 0u32, 0u32, 0u32);
        for (what, ix) in &muts {
            c.svm = cs.snap.clone();
            match try_send(c, ix, &cs.signers) {
                Err(e) => {
                    let post = snap_of(c, &watch);
                    if post != pre { n_bad += 1; review.push(format!("STATE CHANGED BY A FAILED TX  {} | {what} | {e}", cs.name)); }
                    if crash(&e) { n_crash += 1; review.push(format!("CRASH  {} | {what} | {e}", cs.name)); } else { n_ref += 1; }
                    let key = e.split("InstructionError(").nth(1).map(|s| s.splitn(2, ", ").nth(1).unwrap_or(s).trim_end_matches(')').to_string()).unwrap_or(e.clone());
                    *errs.entry(key).or_default() += 1;
                    if verbose { println!("   refused  {} | {what} | {e}", cs.name); }
                }
                Ok(()) => {
                    let post = snap_of(c, &watch);
                    let inv = invariants(c, &pre, &post, &cs.mint);
                    if let Err(e) = &inv { n_bad += 1; review.push(format!("INVARIANT  {} | {what} | {e}", cs.name)); }
                    if post == base_post { n_same += 1; } else {
                        n_other += 1;
                        let mut diffs = vec![];
                        for (i, x) in post.iter().enumerate() {
                            if *x != pre[i] {
                                let nm = cs.ix.accounts.iter().position(|m| m.pubkey == x.0).map(|p| cs.pos[p].to_string())
                                    .or(cs.specials.iter().find(|s| s.1 == x.0).map(|s| format!("<{}>", s.0))).unwrap_or("?".into());
                                diffs.push(format!("{nm}:{:+}{}", x.1 as i128 - pre[i].1 as i128, if x.2 != pre[i].2 { " data" } else { "" }));
                            }
                        }
                        review.push(format!("OK-DIFFERS  {} | {what} | inv {} | changed: {}", cs.name, if inv.is_ok() { "ok" } else { "FAIL" }, diffs.join(", ")));
                    }
                }
            }
        }
        println!("{:<34} {:>3} {:>9} {:>8} {:>14} {:>14} {:>9} {:>6}", cs.name, n, muts.len(), n_ref, n_same, n_other, n_bad, n_crash);
        tot_ref += n_ref; tot_same += n_same; tot_other += n_other; tot_crash += n_crash; tot_bad += n_bad;
    }
    println!("{:<34} {:>3} {:>9} {:>8} {:>14} {:>14} {:>9} {:>6}", "TOTAL", "", tot_ref + tot_same + tot_other + tot_crash, tot_ref, tot_same, tot_other, tot_bad, tot_crash);
    println!("\nrefusal reasons: {errs:?}");
    println!("\nfor review ({}):", review.len());
    for l in &review { println!("   {l}"); }
    r.check("5 alias matrix: no crash, no state change by a failed transaction, no broken conservation/escrow invariant", tot_crash == 0 && tot_bad == 0, format!("crash={tot_crash} bad={tot_bad}"));
    c.svm = cases[0].snap.clone();
    let _ = st;
}

fn described(treasury: bool, tag: u8, n: usize, len: usize) -> bool {
    if treasury { matches!((tag, n, len), (0, 12, 18) | (1, 4, 17) | (2, 15, 17) | (3, 8, 9) | (4, 6, 1)) }
    else { matches!((tag, n, len), (0, 7, 42) | (1, 5, 41) | (2, 5, 139) | (2, 8, 139) | (3, 3, 33) | (4, 4, 69) | (5, 3, 1) | (6, 4, 1) | (6, 7, 1) | (7, 2, 1) | (7, 7, 1) | (8, 5, 9) | (8, 8, 9) | (9, 3, 1) | (9, 8, 1)) }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

pub fn fuzz(r: &mut Report, c: &mut Chain, fixtures: &std::path::Path) {
    println!("\n---- item 7: dispatch fuzz ----");
    let cases = build(c, fixtures);
    let mut rng = Rng(0x9E3779B97F4A7C15);
    let (mut sent, mut refused, mut ok_described, mut ok_undescribed, mut crashes, mut changed) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut notes: Vec<String> = vec![];
    let mut ok_shapes: std::collections::BTreeMap<String, u32> = Default::default();
    // A: each live instruction's own accounts and signers, every tag 0..255 x every data length 0..64
    for cs in &cases {
        let n = cs.ix.accounts.len();
        let watch: Vec<Address> = { let mut w: Vec<Address> = cs.ix.accounts.iter().map(|m| m.pubkey).collect(); for (_, k) in &cs.specials { if !w.contains(k) { w.push(*k); } } w };
        c.svm = cs.snap.clone();
        let pre = snap_of(c, &watch);
        let (orig_tag, orig_len) = (cs.ix.data[0], cs.ix.data.len());
        let mut run = |c: &mut Chain, ix: &Instruction, tag: u8, n: usize, len: usize, kind: &str, rng_note: &mut Vec<String>| {
            sent += 1;
            match try_send(c, ix, &cs.signers) {
                Err(e) => { if crash(&e) { crashes += 1; rng_note.push(format!("CRASH {kind} {} tag {tag} n {n} len {len}: {e}", cs.name)); } else { refused += 1; } }
                Ok(()) => {
                    let d = described(cs.treasury, tag, n, len);
                    *ok_shapes.entry(format!("{}{}/{}/{}", if cs.treasury { "T" } else { "M" }, tag, n, len)).or_default() += 1;
                    if d { ok_described += 1; } else { ok_undescribed += 1; rng_note.push(format!("UNDESCRIBED INPUT ACCEPTED {kind} {} tag {tag} n {n} len {len}", cs.name)); }
                    if !(tag == orig_tag && len == orig_len && n == cs.ix.accounts.len()) { rng_note.push(format!("note: {kind} {}: accepted as tag {tag} n {n} len {len} (another described instruction over the same accounts)", cs.name)); }
                    c.svm = cs.snap.clone();
                }
            }
        };
        for tag in 0..=255u8 {
            for len in 0..=64usize {
                let mut ix = cs.ix.clone();
                ix.data.resize(len, 0);
                if len > 0 { ix.data[0] = tag; }
                run(c, &ix, if len > 0 { tag } else { 0 }, n, len, "A", &mut notes);
            }
            // and at the instruction's own length and every described length, with this tag
            for len in [orig_len, 69, 140, 141, 139, 18, 17] {
                if len <= 64 { continue; }
                let mut ix = cs.ix.clone();
                ix.data.resize(len, 0);
                ix.data[0] = tag;
                run(c, &ix, tag, n, len, "A", &mut notes);
            }
        }
        // B: account counts 0..16 (truncated, or extended with fresh keys / with repeats of its own), tags 0..11 and 255, described lengths
        for cnt in 0..=16usize {
            for tag in (0..=11u8).chain([255u8]) {
                for len in [orig_len, 1, 9, 17, 18, 33, 41, 69, 140] {
                    for variant in 0..2 {
                        let mut ix = cs.ix.clone();
                        ix.accounts.truncate(cnt);
                        while ix.accounts.len() < cnt {
                            let k = if variant == 0 { Address::new_unique() } else { cs.ix.accounts[rng.below(n as u64) as usize].pubkey };
                            ix.accounts.push(meta(k, false, true));
                        }
                        ix.data.resize(len, 0);
                        ix.data[0] = tag;
                        run(c, &ix, tag, cnt, len, "B", &mut notes);
                    }
                }
            }
        }
        let post = snap_of(c, &watch);
        if post != pre { changed += 1; notes.push(format!("STATE CHANGED across refused inputs: {}", cs.name)); }
    }
    println!("A+B (each live instruction's accounts; tags x lengths; counts): sent {sent}, refused {refused}, accepted+described {ok_described}, accepted+UNDESCRIBED {ok_undescribed}, crashes {crashes}, state changes by refused inputs {changed}");
    // C: random accounts from the live pool, every tag x count x length once per program, random data
    let (mut c_sent, mut c_ref, mut c_ok, mut c_bad, mut c_crash) = (0u64, 0u64, 0u64, 0u64, 0u64);
    for treasury in [false, true] {
        let pool_cases: Vec<&Case> = cases.iter().filter(|x| x.treasury == treasury).collect();
        let mut svms: Vec<LiteSVM> = pool_cases.iter().map(|x| x.snap.clone()).collect();
        let prog = if treasury { c.treasury } else { c.market };
        for tag in 0..=255u8 { for cnt in 0..=16usize { for len in 0..=64usize {
            let ci = rng.below(pool_cases.len() as u64) as usize;
            let cs = pool_cases[ci];
            let mut pool: Vec<Address> = cs.ix.accounts.iter().map(|m| m.pubkey).collect();
            for (_, k) in &cs.specials { pool.push(*k); }
            let mut accounts = vec![];
            for i in 0..cnt {
                // mostly the instruction's own account in its own place, sometimes anything from the pool
                let k = if i < cs.ix.accounts.len() && rng.below(4) != 0 { cs.ix.accounts[i].pubkey } else { pool[rng.below(pool.len() as u64) as usize] };
                accounts.push(meta(k, true, rng.below(8) != 0));
            }
            let mut data: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
            if len > 0 { data[0] = tag; }
            let ix = Instruction { program_id: prog, accounts, data };
            std::mem::swap(&mut c.svm, &mut svms[ci]);
            c_sent += 1;
            match try_send(c, &ix, &cs.signers) {
                Err(e) => { if crash(&e) { c_crash += 1; notes.push(format!("CRASH C tag {tag} n {cnt} len {len}: {e}")); } else { c_ref += 1; } }
                Ok(()) => {
                    if described(treasury, tag, cnt, len) { c_ok += 1; } else { c_bad += 1; notes.push(format!("UNDESCRIBED INPUT ACCEPTED C {} tag {tag} n {cnt} len {len}", cs.name)); }
                    c.svm = cs.snap.clone();
                }
            }
            std::mem::swap(&mut c.svm, &mut svms[ci]);
        } } }
    }
    println!("C (random accounts and data; 2 programs x 256 tags x 17 counts x 65 lengths): sent {c_sent}, refused {c_ref}, accepted+described {c_ok}, accepted+UNDESCRIBED {c_bad}, crashes {c_crash}");
    println!("accepted shapes (program tag/accounts/length -> times): {ok_shapes:?}");
    notes.sort(); notes.dedup();
    println!("notes ({}):", notes.len());
    for l in notes.iter().take(200) { println!("   {l}"); }
    r.check("7 dispatch fuzz: nothing outside the described (tag, account count, data length) table is accepted; no crash; refused inputs change nothing",
        ok_undescribed == 0 && c_bad == 0 && crashes == 0 && c_crash == 0 && changed == 0, String::new());
    c.svm = cases[0].snap.clone();
}
