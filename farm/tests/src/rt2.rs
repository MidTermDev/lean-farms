//! RED TEAM 2: attacks on the Token-2022 build of the farm (build/lean_farms.so), with the real token programs.
//!     RT2=1 cargo run --release --manifest-path tests/Cargo.toml         (FEATURES=all | legacy to vary the runtime)
#![allow(clippy::too_many_arguments)]
use super::*;

pub fn svm_with(fs: agave_feature_set::FeatureSet) -> LiteSVM {
    LiteSVM::default().with_feature_set(fs).with_builtins().with_lamports(1_000_000u64.wrapping_mul(SOL)).with_sysvars()
        .with_feature_accounts().with_default_programs().with_sigverify(true).with_blockhash_check(true)
}

fn obs(s: String) { println!("OBS   {s}"); }

/// Send and return the result with the compute units used.
fn send_cu(c: &mut Chain, ixs: &[Instruction], signers: &[&Keypair]) -> (Result<(), String>, u64) {
    c.svm.expire_blockhash();
    let msg = Message::new(ixs, Some(&c.payer.pubkey()));
    let mut all: Vec<&Keypair> = vec![&c.payer];
    all.extend_from_slice(signers);
    let tx = Transaction::new(&all, msg, c.svm.latest_blockhash());
    match c.svm.send_transaction(tx) {
        Ok(m) => (Ok(()), m.compute_units_consumed),
        Err(e) => (Err(format!("{:?} {:?}", e.err, e.meta.logs.iter().rev().take(3).collect::<Vec<_>>())), e.meta.compute_units_consumed),
    }
}
fn snap(c: &Chain, a: &[Address]) -> Vec<Account> { a.iter().map(|x| c.account(x)).collect() }
fn t22(accounts: Vec<AccountMeta>, data: Vec<u8>) -> Instruction { Instruction { program_id: TOKEN_2022, accounts, data } }
fn tok(prog: &Address, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Instruction { Instruction { program_id: *prog, accounts, data } }
fn bstr(s: &[u8]) -> Vec<u8> { let mut v = (s.len() as u32).to_le_bytes().to_vec(); v.extend_from_slice(s); v }

const MD_INIT: [u8; 8] = [210, 225, 30, 162, 88, 184, 77, 141];
const MD_UPDATE: [u8; 8] = [221, 233, 49, 45, 181, 202, 220, 200];
const MD_REMOVE: [u8; 8] = [234, 18, 32, 56, 89, 141, 37, 181];
const MD_AUTH: [u8; 8] = [215, 228, 166, 228, 84, 100, 86, 123];
const GR_INIT: [u8; 8] = [121, 113, 108, 39, 54, 51, 0, 4];
const GR_MAX: [u8; 8] = [108, 37, 171, 143, 248, 30, 18, 110];
const GR_MEMBER: [u8; 8] = [152, 32, 222, 176, 223, 237, 116, 134];

/// A Token-2022 mint made by the real program: `pointers` among 39 (metadata), 40 (group), 41 (member), each pointing
/// to the mint itself with the payer as authority; `slack` more zero bytes; payer is mint authority; optional freeze.
fn mint22(c: &mut Chain, pointers: &[u8], slack: usize, decimals: u8, freeze: bool) -> Address {
    let pk = c.payer.pubkey();
    let mint = Address::new_unique();
    let len = if pointers.is_empty() && slack == 0 { 82 } else { 166 + 68 * pointers.len() + slack };
    c.svm.set_account(mint, Account { lamports: 200 * SOL, data: vec![0; len], owner: TOKEN_2022, ..Default::default() }).unwrap();
    let mut ixs: Vec<Instruction> = pointers.iter().map(|t| t22(vec![meta(mint, false, true)], ext_init(*t, &[pk.as_ref(), mint.as_ref()]))).collect();
    let mut d = vec![20u8, decimals];
    d.extend_from_slice(pk.as_ref());
    if freeze { d.push(1); d.extend_from_slice(pk.as_ref()); } else { d.push(0); }
    ixs.push(t22(vec![meta(mint, false, true)], d));
    c.send(&ixs, &[]).expect("mint22");
    mint
}
fn md_init(c: &Chain, m: &Address) -> Instruction {
    let pk = c.payer.pubkey();
    let mut d = MD_INIT.to_vec();
    for t in ["Name", "SYM", "https://example.invalid/m.json"] { d.extend(bstr(t.as_bytes())); }
    t22(vec![meta(*m, false, true), meta(pk, false, false), meta(*m, false, false), meta(pk, true, false)], d)
}
/// More heap and compute for a transaction (Token-2022 needs both to rewrite a long metadata entry).
fn budget_ixs() -> Vec<Instruction> {
    let cb = address!("ComputeBudget111111111111111111111111111111");
    vec![Instruction { program_id: cb, accounts: vec![], data: [vec![1u8], (256u32 * 1024).to_le_bytes().to_vec()].concat() },
        Instruction { program_id: cb, accounts: vec![], data: [vec![2u8], 1_400_000u32.to_le_bytes().to_vec()].concat() }]
}
fn md_update(c: &Chain, m: &Address, key: &[u8], val: &[u8]) -> Instruction {
    let mut d = MD_UPDATE.to_vec();
    d.push(3);
    d.extend(bstr(key));
    d.extend(bstr(val));
    t22(vec![meta(*m, false, true), meta(c.payer.pubkey(), true, false)], d)
}
fn md_remove(c: &Chain, m: &Address, key: &[u8]) -> Instruction {
    let mut d = MD_REMOVE.to_vec();
    d.push(0);
    d.extend(bstr(key));
    t22(vec![meta(*m, false, true), meta(c.payer.pubkey(), true, false)], d)
}
fn gr_init(c: &Chain, m: &Address, max: u64) -> Instruction {
    let pk = c.payer.pubkey();
    let mut d = GR_INIT.to_vec();
    d.extend_from_slice(pk.as_ref());
    d.extend_from_slice(&max.to_le_bytes());
    t22(vec![meta(*m, false, true), meta(*m, false, false), meta(pk, true, false)], d)
}
fn gr_member(c: &Chain, member: &Address, group: &Address) -> Instruction {
    let pk = c.payer.pubkey();
    t22(vec![meta(*member, false, true), meta(*member, false, false), meta(pk, true, false), meta(*group, false, true), meta(pk, true, false)], GR_MEMBER.to_vec())
}

/// The farm's check as a model: true when the program accepts the mint bytes.
fn model_accepts(d: &[u8]) -> bool {
    let (mut off, mut fuel) = (166usize, 8);
    loop {
        if fuel == 0 { return false; }
        if d.len() < off + 4 { return true; }
        let t = u16::from_le_bytes([d[off], d[off + 1]]);
        if t == 0 { return true; }
        if !(18..=23).contains(&t) { return false; }
        off += 4 + u16::from_le_bytes([d[off + 2], d[off + 3]]) as usize;
        fuel -= 1;
    }
}
/// Token-2022's own walk (extension/mod.rs get_tlv_data_info, 8.0.1) over a mint account: Some(types) when it parses.
fn t22_types(d: &[u8]) -> Option<Vec<u16>> {
    if d.len() == 82 { return if d[45] == 1 { Some(vec![]) } else { None }; }
    if d.len() == 355 || d.len() < 166 || d[45] != 1 || d[165] != 1 || d[82..165].iter().any(|b| *b != 0) { return None; }
    let tlv = &d[166..];
    let (mut s, mut v) = (0usize, vec![]);
    while s < tlv.len() {
        if tlv.len() < s + 2 { return Some(v); }
        let t = u16::from_le_bytes([tlv[s], tlv[s + 1]]);
        if t == 0 { return Some(v); }
        if t > 28 { return None; }
        if tlv.len() < s + 4 { return None; }
        v.push(t);
        let e = s + 4 + u16::from_le_bytes([tlv[s + 2], tlv[s + 3]]) as usize;
        if e > tlv.len() { return None; }
        s = e;
    }
    Some(v)
}

pub struct Ctx { pub good: Farm, pub gu: User, pub plain: Address, pub spl: Address }

fn setup(c: &mut Chain) -> Ctx {
    c.set_slot(1000);
    let plain = c.mint_with(&TOKEN_2022, 6, false);
    let spl = c.mint(6);
    let good = make_farm(c, &plain, &spl, Params { rate: 5_000, start: 1010, end: 1_000_000 });
    let gu = make_user(c, &good, 1_000_000_000);
    stake(c, &good, &gu, 1000).expect("gu stakes");
    Ctx { good, gu, plain, spl }
}

// ================================================================ 1. the TLV walk
fn tlv(r: &mut Report, c: &mut Chain, x: &Ctx) {
    println!("\n==== RT2 1: the TLV walk ====");
    let base82 = c.data(&x.plain);
    let farm_accepts = |c: &mut Chain, d: Vec<u8>, prog: &Address, owner: &Address| -> (bool, String) {
        let m = c.put(d, owner);
        let ix = stake_ix(c, &Accs { mint: m, tok_prog: *prog, ..stake_accs(&x.good, &x.gu) }, 10);
        let res = c.send(&[ix], &[&x.gu.kp]);
        let e = res.clone().err().unwrap_or_default();
        (!e.contains(&custom(7)), if res.is_ok() { "WENT THROUGH".into() } else { e })
    };
    let t22_parses = |c: &mut Chain, d: Vec<u8>| -> bool {
        let m = c.put(d, &TOKEN_2022);
        c.send(&[t22(vec![meta(m, false, false)], vec![21])], &[]).is_ok()
    };
    let mk = |pad: &[u8], ty: u8, entries: &[(u16, u16, usize)], trail: usize| -> Vec<u8> {
        let mut d = base82.clone();
        d.extend_from_slice(pad);
        d.resize(165, 0);
        d.push(ty);
        for (t, l, real) in entries { d.extend_from_slice(&t.to_le_bytes()); d.extend_from_slice(&l.to_le_bytes()); d.resize(d.len() + real, 0); }
        d.resize(d.len() + trail, 0);
        d
    };
    let before = snap(c, &[x.good.key, x.good.stake_vault, x.gu.stake_tok, x.gu.pos.pubkey()]);
    // named edge cases: (name, bytes, the farm must accept?)
    let mut cases: Vec<(String, Vec<u8>)> = vec![
        ("82 bytes".into(), base82.clone()),
        ("165 bytes, no type byte".into(), { let mut d = base82.clone(); d.resize(165, 0); d }),
        ("166 bytes".into(), mk(&[], 1, &[], 0)),
        ("169 bytes: 3 bytes of a refused type".into(), { let mut d = mk(&[], 1, &[], 0); d.extend_from_slice(&[14, 0, 64]); d }),
        ("170 bytes: a refused type with length 0".into(), mk(&[], 1, &[(14, 0, 0)], 0)),
        ("account type 2 (an account), entry 7 (immutable owner)".into(), mk(&[], 2, &[(7, 0, 0)], 0)),
        ("account type 2, entry 18".into(), mk(&[], 2, &[(18, 64, 64)], 0)),
        ("account type 0, entry 14".into(), mk(&[], 0, &[(14, 64, 64)], 0)),
        ("nonzero padding 82..165, entry 18".into(), mk(&[1; 83], 1, &[(18, 64, 64)], 0)),
        ("a refused entry hidden in the padding (offset 100), allowed after 166".into(), { let mut d = mk(&[], 1, &[(18, 64, 64)], 0); d[100] = 14; d[102] = 64; d }),
        ("zero-length allowed entries then refused".into(), mk(&[], 1, &[(18, 0, 0), (19, 0, 0), (12, 32, 32)], 0)),
        ("an allowed entry whose length runs past the account".into(), mk(&[], 1, &[(19, 5000, 10)], 0)),
        ("an allowed entry of length 65535 then a refused one".into(), mk(&[], 1, &[(19, 65535, 65535), (14, 64, 64)], 0)),
        ("an allowed entry of length 65535 alone".into(), mk(&[], 1, &[(19, 65535, 65535)], 0)),
        ("type 0 then a refused entry (nothing is written after an unused entry)".into(), mk(&[], 1, &[(0, 0, 0), (14, 64, 64)], 0)),
        ("type 0 with a length, then refused".into(), mk(&[], 1, &[(0, 8, 8), (12, 32, 32)], 0)),
        ("allowed, type 0, refused".into(), mk(&[], 1, &[(18, 64, 64), (0, 0, 0), (12, 32, 32)], 0)),
        ("six allowed".into(), mk(&[], 1, &[(18, 64, 64), (19, 90, 90), (20, 64, 64), (21, 80, 80), (22, 64, 64), (23, 72, 72)], 0)),
        ("eight allowed (the cap)".into(), mk(&[], 1, &[(18, 0, 0); 8], 0)),
        ("eight allowed and the ninth refused".into(), mk(&[], 1, &[(18, 0, 0), (18, 0, 0), (18, 0, 0), (18, 0, 0), (18, 0, 0), (18, 0, 0), (18, 0, 0), (18, 0, 0), (14, 64, 64)], 0)),
        ("eight allowed then exactly the end".into(), mk(&[], 1, &[(23, 1, 1); 8], 0)),
        ("seven allowed then 3 stray bytes".into(), mk(&[], 1, &[(23, 1, 1); 7], 3)),
        ("multisig size 355".into(), { let mut d = mk(&[], 1, &[(18, 64, 64)], 0); d.resize(355, 0); d }),
        ("355 with a refused entry at the end".into(), { let mut d = mk(&[], 1, &[(18, 64, 64), (19, 113, 113), (14, 0, 0)], 0); assert_eq!(d.len(), 355); d.truncate(355); d }),
        ("357 (the multisig adjustment)".into(), { let mut d = mk(&[], 1, &[(18, 64, 64), (19, 117, 117)], 2); assert_eq!(d.len(), 357); d.truncate(357); d }),
        ("type 0x0112 (high byte set over 18)".into(), mk(&[], 1, &[(0x0112, 0, 0)], 0)),
        ("type 0x1200".into(), mk(&[], 1, &[(0x1200, 0, 0)], 0)),
        ("type 17".into(), mk(&[], 1, &[(17, 0, 0)], 0)),
        ("type 24".into(), mk(&[], 1, &[(24, 0, 0)], 0)),
        ("type 28 (permissioned burn)".into(), mk(&[], 1, &[(28, 32, 32)], 0)),
        ("1 MiB of zeros after an allowed entry".into(), mk(&[], 1, &[(18, 64, 64)], 1 << 20)),
        ("10 MiB mint, allowed entry then zeros".into(), { let mut d = mk(&[], 1, &[(18, 64, 64)], 0); d.resize(10 * 1024 * 1024, 0); d }),
        ("10 MiB mint, a refused entry at the very end".into(), { let mut d = mk(&[], 1, &[(19, 65535, 65535)], 0); let n = 10 * 1024 * 1024; d.resize(n, 0); d[n - 4] = 14; d }),
    ];
    // a token ACCOUNT of Token-2022 as the mint, and the vault itself
    cases.push(("a Token-2022 token account (165 bytes) as the mint".into(), c.data(&x.good.stake_vault)));
    let (mut bad, mut n) = (vec![], 0);
    for (name, d) in &cases {
        let want = model_accepts(d);
        let (got, e) = farm_accepts(c, d.clone(), &TOKEN_2022, &TOKEN_2022);
        let types = t22_types(d);
        let real = t22_parses(c, d.clone());
        n += 1;
        // the farm's verdict is the model's; nothing went through; and if Token-2022 reads the account as a mint and the
        // farm accepts it, every type Token-2022 lists is allowed
        let sound = !(got && real && types.clone().is_some_and(|v| v.iter().any(|t| !(18..=23).contains(t))));
        if got != want || e == "WENT THROUGH" || !sound || real != types.is_some() { bad.push(format!("{name}: farm accepts={got} model={want} t22 parses={real} port={types:?} {e}")); }
    }
    r.check(&format!("tlv: {n} named edge cases: the build's verdict is the source's, nothing moves, and no account Token-2022 reads as a mint with a refused type is accepted"), bad.is_empty(), bad.join(" | "));
    // the same bytes owned by SPL Token and offered with either program
    let d = mk(&[], 1, &[(14, 64, 64)], 0);
    let res = [farm_accepts(c, d.clone(), &TOKEN, &TOKEN).0, farm_accepts(c, d.clone(), &TOKEN_2022, &TOKEN).0, farm_accepts(c, d.clone(), &TOKEN, &TOKEN_2022).0];
    r.eq("tlv: a hook mint's bytes are refused whichever program owns them or is named", res, [false, false, false]);

    // random accounts
    let mut g = Rng(0x9E3779B97F4A7C15);
    let (mut mism, mut unsound, mut through, mut accepted, mut parsed, mut portdiff) = (0, 0, 0, 0, 0, vec![]);
    let total = std::env::var("FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(6000u64);
    for _ in 0..total {
        let ne = g.below(11) as usize;
        let mut entries = vec![];
        for _ in 0..ne {
            let t = match g.below(10) { 0 => 0, 1 => g.below(30) as u16, 2 => g.next() as u16, 3 => 18 + 256 * g.below(3) as u16, _ => 18 + g.below(6) as u16 };
            let real = match g.below(5) { 0 => 0, 1 => g.below(4) as usize, _ => g.below(120) as usize };
            let l = match g.below(12) { 0 => real as u16 + 1 + g.below(300) as u16, 1 => 65535, 2 => (real as u16).saturating_sub(1), _ => real as u16 };
            entries.push((t, l, real));
        }
        let pad: Vec<u8> = if g.below(15) == 0 { vec![g.next() as u8; 83] } else { vec![] };
        let ty = if g.below(12) == 0 { g.below(4) as u8 } else { 1 };
        let mut d = mk(&pad, ty, &entries, g.below(7) as usize);
        match g.below(25) { 0 => d.truncate(82 + g.below(100) as usize), 1 => d.resize(355, 0), 2 => d.resize(357, 0), _ => {} }
        let want = model_accepts(&d);
        let (got, e) = farm_accepts(c, d.clone(), &TOKEN_2022, &TOKEN_2022);
        let types = t22_types(&d);
        let real = t22_parses(c, d.clone());
        if got != want { mism += 1; }
        if e == "WENT THROUGH" { through += 1; }
        if got { accepted += 1; }
        if real { parsed += 1; }
        if real != types.is_some() && portdiff.len() < 3 { portdiff.push(format!("len {} real {real} port {types:?}", d.len())); }
        if got && real && types.is_some_and(|v| v.iter().any(|t| !(18..=23).contains(t))) { unsound += 1; }
    }
    r.check(&format!("tlv: {total} random mint accounts ({accepted} accepted by the farm, {parsed} read as mints by Token-2022): verdict = source's walk; none with a refused type accepted; nothing moved"),
        mism == 0 && unsound == 0 && through == 0 && portdiff.is_empty(), format!("mismatch {mism} unsound {unsound} through {through} port/real differences {portdiff:?}"));
    r.check("tlv: after all of it the farm, the vault, the user's account and position are unchanged", snap(c, &[x.good.key, x.good.stake_vault, x.gu.stake_tok, x.gu.pos.pubkey()]) == before, String::new());
}

// ================================================================ 2. extensions after init
fn later_extensions(r: &mut Report, c: &mut Chain, x: &Ctx) {
    println!("\n==== RT2 2: extensions added or changed after init ====");
    let pk = c.payer.pubkey();
    let zero = [0u8; 32];
    let two = Address::new_unique();
    // a group to be a member of
    let group = mint22(c, &[40], 0, 0, false);
    r.ok("ext: a group mint: the group is initialized after the mint (type 21 added later)", c.send(&[gr_init(c, &group, 1000)], &[]));
    // the mint under attack: three pointers to itself, payer is every authority, then all three later additions
    let m = mint22(c, &[39, 40, 41], 0, 6, false);
    r.eq("ext: a mint with the three pointers", c.exts(&m), vec![18, 20, 22]);
    let p = Params { rate: 1_000, start: c.slot() + 5, end: c.slot() + 100_000 };
    let f = make_farm(c, &m, &m, p);
    let u = make_user(c, &f, 1_000_000);
    c.set_slot(p.start);
    r.ok("ext: staked while the mint lists 18, 20, 22", stake(c, &f, &u, 500_000));
    let l0 = c.data(&m).len();
    let res = (c.send(&[md_init(c, &m)], &[]), c.send(&[gr_init(c, &m, 10)], &[]), c.send(&[gr_member(c, &m, &group)], &[]));
    let mut e = c.exts(&m);
    e.sort();
    r.check("ext: the mint authority adds metadata (19), a group (21) and a membership (23) by the real program: all six types, made by Token-2022 itself",
        res.0.is_ok() && res.1.is_ok() && res.2.is_ok() && e == vec![18, 19, 20, 21, 22, 23], format!("{res:?} {:?} len {l0} -> {}", c.exts(&m), c.data(&m).len()));
    c.set_slot(p.start + 100);
    let b = (c.balance(&u.reward_tok), c.balance(&u.stake_tok));
    let res = (stake(c, &f, &u, 7), claim(c, &f, &u), exit(c, &f, &u));
    r.check("ext: with all six extensions Stake, Claim and Exit go through and move exact amounts",
        res.0.is_ok() && res.1.is_ok() && res.2.is_ok() && c.balance(&u.stake_tok) == b.1 + 500_000 && c.balance(&u.reward_tok) > b.0 && c.balance(&f.stake_vault) == 0, format!("{res:?}"));
    r.ok("ext: staked again", stake(c, &f, &u, 500_000));

    // every other initializer, sent to the initialized mint by its mint authority, with room in the account: refused
    // (Token-2022 itself refuses to initialize a mint whose account is longer than its extensions need; the spare room
    // is written here directly, to give every initializer the room it would want)
    let over = Address::new_unique();
    c.svm.set_account(over, Account { lamports: 200 * SOL, data: vec![0; 166 + 68 + 4096], owner: TOKEN_2022, ..Default::default() }).unwrap();
    let mut dd = vec![20u8, 6];
    dd.extend_from_slice(pk.as_ref());
    dd.push(0);
    let res = c.send(&[t22(vec![meta(over, false, true)], ext_init(39, &[pk.as_ref(), over.as_ref()])), t22(vec![meta(over, false, true)], dd.clone())], &[]);
    r.check("ext: Token-2022 refuses to initialize a mint whose account has spare bytes (so no real mint has unused room)", res.is_err(), format!("{res:?}"));
    let slack = mint22(c, &[39], 0, 6, true);
    { let mut a = c.account(&slack); a.data.resize(166 + 68 + 4096, 0); c.svm.set_account(slack, a).unwrap(); }
    let f2 = make_farm(c, &slack, &x.spl, Params { rate: 1_000, start: c.slot() + 5, end: c.slot() + 100_000 });
    let u2 = make_user(c, &f2, 1_000_000);
    r.ok("ext: a mint with 4096 spare zero bytes is accepted and staked", stake(c, &f2, &u2, 1000));
    let fee = { let mut v = vec![1u8]; v.extend_from_slice(pk.as_ref()); v.push(1); v.extend_from_slice(pk.as_ref()); v.extend_from_slice(&100u16.to_le_bytes()); v.extend_from_slice(&1_000u64.to_le_bytes()); v };
    let inits: Vec<(&str, Vec<u8>)> = vec![
        ("transfer fee", ext_init(26, &[&fee])),
        ("mint close authority", [vec![25u8, 1], pk.as_ref().to_vec()].concat()),
        ("confidential transfers", ext_init(27, &[pk.as_ref(), &[1], &zero])),
        ("default account state", ext_init(28, &[&[2]])),
        ("non-transferable", vec![32u8]),
        ("interest-bearing", ext_init(33, &[pk.as_ref(), &100i16.to_le_bytes()])),
        ("permanent delegate", [vec![35u8], pk.as_ref().to_vec()].concat()),
        ("transfer hook", ext_init(36, &[pk.as_ref(), two.as_ref()])),
        ("confidential transfer fee", ext_init(37, &[pk.as_ref(), &zero])),
        ("confidential mint/burn", ext_init(42, &[&zero, &[0u8; 36]])),
        ("scaled UI amount", ext_init(43, &[pk.as_ref(), &2.0f64.to_le_bytes()])),
        ("pausable", ext_init(44, &[pk.as_ref()])),
        ("permissioned burn", ext_init(46, &[pk.as_ref()])),
        ("metadata pointer again", ext_init(39, &[pk.as_ref(), slack.as_ref()])),
        ("group pointer", ext_init(40, &[pk.as_ref(), slack.as_ref()])),
        ("group member pointer", ext_init(41, &[pk.as_ref(), slack.as_ref()])),
        ("InitializeMint2 again", { let mut d = vec![20u8, 6]; d.extend_from_slice(pk.as_ref()); d.push(0); d }),
    ];
    for target in [slack, m] {
        let before = c.account(&target);
        let mut went = vec![];
        for (name, d) in &inits {
            // plain, then with the authority also signing, then inside a Batch
            let a = c.send(&[t22(vec![meta(target, false, true)], d.clone())], &[]);
            let b = c.send(&[t22(vec![meta(target, false, true), meta(pk, true, false)], d.clone())], &[]);
            let mut bd = vec![255u8, 1, d.len() as u8];
            bd.extend_from_slice(d);
            let bt = c.send(&[t22(vec![meta(target, false, true)], bd)], &[]);
            if a.is_ok() || b.is_ok() || bt.is_ok() { went.push(*name); }
        }
        r.check(&format!("ext: {} initializers sent to an initialized mint ({} bytes) by its mint authority, plain, signed and batched: none goes through, the mint is unchanged", inits.len(), before.data.len()),
            went.is_empty() && c.account(&target) == before, format!("went through: {went:?}"));
    }
    // metadata on the slack mint: later, by the authority; and group on a mint without the pointer: refused
    let res = c.send(&[md_init(c, &slack)], &[]);
    r.check("ext: metadata added to the staked mint with spare room", res.is_ok() && c.exts(&slack) == vec![18, 19], format!("{res:?} {:?}", c.exts(&slack)));
    let res = c.send(&[gr_init(c, &slack, 10)], &[]);
    r.check("ext: a group cannot be added to a mint without a group pointer", res.is_err() && c.exts(&slack) == vec![18, 19], format!("{res:?}"));
    let res = c.send(&[md_init(c, &x.plain)], &[]);
    r.check("ext: nothing can be added to a mint without pointers (82 bytes)", res.is_err() && c.data(&x.plain).len() == 82, format!("{res:?}"));
    r.ok("ext: Exit of the slack mint after the changes", exit(c, &f2, &u2));
    r.ok("ext: Stake again", stake(c, &f2, &u2, 1000));

    // everything the authorities of 18..23 can do, while staked: then the exact amounts still move
    let k2 = Address::new_unique();
    let set_auth = |t: u8, new: Option<Address>| { let mut d = vec![6u8, t]; match new { Some(a) => { d.push(1); d.extend_from_slice(a.as_ref()); } None => d.push(0) } d };
    let acts: Vec<(&str, Instruction)> = vec![
        ("metadata pointer: update the address", t22(vec![meta(m, false, true), meta(pk, true, false)], [vec![39u8, 1], k2.as_ref().to_vec()].concat())),
        ("group pointer: update the address", t22(vec![meta(m, false, true), meta(pk, true, false)], [vec![40u8, 1], k2.as_ref().to_vec()].concat())),
        ("member pointer: update the address", t22(vec![meta(m, false, true), meta(pk, true, false)], [vec![41u8, 1], k2.as_ref().to_vec()].concat())),
        ("metadata: update a field", md_update(c, &m, b"k", &[b'x'; 700])),
        ("metadata: rename (field 0)", { let mut d = MD_UPDATE.to_vec(); d.push(0); d.extend(bstr(&[b'N'; 300])); t22(vec![meta(m, false, true), meta(pk, true, false)], d) }),
        ("metadata: remove a key", md_remove(c, &m, b"k")),
        ("metadata: give the update authority away", t22(vec![meta(m, false, true), meta(pk, true, false)], [MD_AUTH.to_vec(), k2.as_ref().to_vec()].concat())),
        ("group: change max size", t22(vec![meta(m, false, true), meta(pk, true, false)], [GR_MAX.to_vec(), 5u64.to_le_bytes().to_vec()].concat())),
        ("pointer authority (12) given away", t22(vec![meta(m, false, true), meta(pk, true, false)], set_auth(12, Some(k2)))),
        ("pointer authority (13) removed", t22(vec![meta(m, false, true), meta(pk, true, false)], set_auth(13, None))),
        ("pointer authority (14) removed", t22(vec![meta(m, false, true), meta(pk, true, false)], set_auth(14, None))),
    ];
    let mut fails = vec![];
    for (name, ix) in acts {
        let res = c.send(&[ix], &[]);
        let mut e = c.exts(&m);
        e.sort();
        let s = c.slot() + 3;
        c.set_slot(s);
        let b = (c.balance(&u.stake_tok), c.balance(&f.stake_vault), c.balance(&u.reward_tok), c.balance(&f.reward_vault));
        let st = stake(c, &f, &u, 11);
        let mid = (c.balance(&u.stake_tok), c.balance(&f.stake_vault));
        let cl = claim(c, &f, &u);
        let paid = c.balance(&u.reward_tok) - b.2;
        let ex = exit(c, &f, &u);
        let ok = res.is_ok() && e == vec![18, 19, 20, 21, 22, 23] && st.is_ok() && cl.is_ok() && ex.is_ok() && mid == (b.0 - 11, b.1 + 11) && paid > 0 && c.balance(&f.reward_vault) == b.3 - paid
            && c.balance(&f.stake_vault) == 0 && c.balance(&u.stake_tok) == b.0 + b.1;
        if !ok { fails.push(format!("{name}: act {res:?} exts {e:?} stake {st:?} claim {cl:?} exit {ex:?}")); }
        stake(c, &f, &u, 500_000).expect("restake");
    }
    r.check("ext: after each act of a pointer, metadata or group authority the mint still lists exactly 18..23 and Stake, Claim, Exit move exact amounts", fails.is_empty(), fails.join(" | "));
    // members added to the group mint change the group's own account (its size counter): a farm staking the GROUP mint
    let fg = make_farm(c, &group, &x.spl, Params { rate: 10, start: c.slot() + 5, end: c.slot() + 1000 });
    let ug = make_user(c, &fg, 100);
    r.ok("ext: the group mint staked", stake(c, &fg, &ug, 100));
    let m3 = mint22(c, &[41], 0, 0, false);
    let res = c.send(&[gr_member(c, &m3, &group)], &[]);
    r.check("ext: a member joins the group (the group mint's data changes); its Exit still goes through", res.is_ok() && exit(c, &fg, &ug).is_ok() && c.balance(&ug.stake_tok) == 100, format!("{res:?}"));
}

// ================================================================ 1b. growth of a mint
fn growth(r: &mut Report, c: &mut Chain, x: &Ctx) {
    println!("\n==== RT2 1b: a mint that grows after the stake ====");
    let m = mint22(c, &[39, 40, 41], 0, 6, false);
    let g = mint22(c, &[40], 0, 0, false);
    c.send(&[gr_init(c, &g, 10)], &[]).expect("group");
    c.send(&[md_init(c, &m), gr_init(c, &m, 10), gr_member(c, &m, &g)], &[]).expect("all six");
    let p = Params { rate: 1_000, start: c.slot() + 5, end: c.slot() + 1_000_000 };
    let f = make_farm(c, &m, &m, p);
    let u = make_user(c, &f, 1_000_000);
    c.set_slot(p.start);
    stake(c, &f, &u, 500_000).expect("stake");
    let cu = |c: &mut Chain, f: &Farm, u: &User| -> (u64, u64, u64, bool) {
        let s = c.slot() + 2;
        c.set_slot(s);
        let (a, ca) = send_cu(c, &[stake_ix(c, &stake_accs(f, u), 1)], &[&u.kp]);
        let (b, cb) = send_cu(c, &[claim_ix(c, &reward_accs(f, u))], &[&u.kp]);
        let (e, ce) = send_cu(c, &[exit_ix(c, &stake_accs(f, u))], &[&u.kp]);
        let ok = a.is_ok() && b.is_ok() && e.is_ok() && c.balance(&f.stake_vault) == 0;
        if !ok { println!("      {a:?} {b:?} {e:?}"); }
        stake(c, f, u, 500_000).expect("restake");
        (ca, cb, ce, ok)
    };
    let (l0, base) = (c.data(&m).len(), cu(c, &f, &u));
    // grow: keys with 900-byte values until Token-2022 refuses
    let (mut i, mut last_err, mut all_ok) = (0, String::new(), base.3);
    loop {
        let (res, used) = send_cu(c, &[budget_ixs(), vec![md_update(c, &m, format!("key{i}").as_bytes(), &[b'v'; 900])]].concat(), &[]);
        if let Err(e) = res { last_err = format!("{e} after {used} CU"); break; }
        i += 1;
        if i % 12 == 0 { all_ok &= cu(c, &f, &u).3; }
        if i > 200 { break; }
    }
    // then to the last byte with smaller values
    for step in [400usize, 100, 20, 1] {
        loop {
            let res = c.send(&[budget_ixs(), vec![md_update(c, &m, format!("s{step}_{i}").as_bytes(), &vec![b'w'; step])]].concat(), &[]);
            if res.is_err() { break; }
            i += 1;
        }
    }
    let top = cu(c, &f, &u);
    let lmax = c.data(&m).len();
    let d = c.data(&m);
    let md_len = { let (mut o, mut l) = (166, 0); while o + 4 <= d.len() { let t = u16::from_le_bytes([d[o], d[o + 1]]); let n = u16::from_le_bytes([d[o + 2], d[o + 3]]) as usize; if t == 19 { l = n; } if t == 0 { break; } o += 4 + n; } l };
    r.check(&format!("growth: metadata grown by its authority until Token-2022 refuses: the mint goes from {l0} to {lmax} bytes (metadata entry {md_len} of at most 65535), {i} fields; Stake, Claim, Exit work at every size"),
        all_ok && top.3 && lmax > 25_000, format!("first refusal: {last_err}"));
    obs(format!("compute units Stake/Claim/Exit: mint of {l0} bytes {:?}; of {lmax} bytes {:?}", (base.0, base.1, base.2), (top.0, top.1, top.2)));
    // shrink again
    let res = c.send(&[budget_ixs(), vec![md_remove(c, &m, b"key0"), md_remove(c, &m, b"key1")]].concat(), &[]);
    let after = cu(c, &f, &u);
    r.check("growth: and after it shrinks again", res.is_ok() && c.data(&m).len() < lmax && after.3, format!("{res:?}"));

    // the largest a metadata entry can be on paper (its length is 16 bits): written directly, since Token-2022's own
    // 32 KiB heap stops the real program near 28 KB
    let m4 = mint22(c, &[39], 0, 6, false);
    c.send(&[md_init(c, &m4)], &[]).expect("metadata");
    let p4 = Params { rate: 1_000, start: c.slot() + 5, end: c.slot() + 1_000_000 };
    let f4 = make_farm(c, &m4, &m4, p4);
    let u4 = make_user(c, &f4, 1_000_000);
    c.set_slot(p4.start);
    stake(c, &f4, &u4, 500_000).expect("stake");
    { let mut a = c.account(&m4); let o = 166 + 68; assert_eq!(u16::from_le_bytes([a.data[o], a.data[o + 1]]), 19); a.data[o + 2] = 255; a.data[o + 3] = 255; a.data.resize(o + 4 + 65535, 0); c.svm.set_account(m4, a).unwrap(); }
    let t4 = cu(c, &f4, &u4);
    r.check(&format!("growth: a metadata entry of 65535 bytes (mint of {} bytes, the most the 16-bit length allows): Stake, Claim, Exit work", c.data(&m4).len()), t4.3, format!("{t4:?}"));
    // a mint made 10 MiB long from the start (zeros after the base): what the farm does with it
    let big = Address::new_unique();
    let n = 10 * 1024 * 1024;
    c.svm.set_account(big, Account { lamports: 100 * SOL, data: vec![0; n], owner: TOKEN_2022, ..Default::default() }).unwrap();
    let mut dd = vec![20u8, 6];
    dd.extend_from_slice(c.payer.pubkey().as_ref());
    dd.push(0);
    let made = c.send(&[t22(vec![meta(big, false, true)], dd)], &[]);
    if made.is_ok() {
        let p = Params { rate: 1_000, start: c.slot() + 5, end: c.slot() + 1_000_000 };
        let o = prepare(c, &big, &x.spl, p);
        let opened = o.send(c);
        let fb = o.farm();
        let ub = make_user(c, &fb, 1_000);
        let (st, c1) = send_cu(c, &[stake_ix(c, &Accs { pos_signs: true, ..stake_accs(&fb, &ub) }, 500)], &[&ub.kp, &ub.pos]);
        let (ex, c2) = send_cu(c, &[exit_ix(c, &stake_accs(&fb, &ub))], &[&ub.kp]);
        r.check("growth: a 10 MiB mint (the largest an account can be): if a Stake of it is accepted, the Exit is too", opened.is_ok() && (st.is_err() || (ex.is_ok() && c.balance(&ub.stake_tok) == 1_000)), format!("open {opened:?} stake {st:?} exit {ex:?}"));
        obs(format!("10 MiB mint: Stake {} ({c1} CU), Exit {} ({c2} CU)", if st.is_ok() { "ok" } else { "refused" }, if ex.is_ok() { "ok" } else { "refused" }));
    } else { obs(format!("Token-2022 does not make a 10 MiB mint: {made:?}")); }
}

// ================================================================ 3. the vaults
fn vaults(r: &mut Report, c: &mut Chain, x: &Ctx, fixtures: &std::path::Path) {
    println!("\n==== RT2 3: the vaults ====");
    load_fixture(c, fixtures, &LEAN);
    load_fixture(c, fixtures, &LSOL);
    let pk = c.payer.pubkey();
    let p = Params { rate: 1_000, start: c.slot() + 5, end: c.slot() + 100_000 };
    // farms: lSOL (SPL) staked / $LEAN (2022) paid with ATA vaults (165 and 170 bytes); and plain 165-byte Token-2022 vaults
    let o = prepare_ata(c, &LSOL, &LEAN, p);
    o.send(c).expect("open");
    let f = o.farm();
    let u = make_user_ata(c, &f, 10_000 * SOL);
    stake(c, &f, &u, 1_000 * SOL).expect("stake");
    let fz = mint22(c, &[39], 0, 6, true);   // a Token-2022 mint with a freeze authority (the payer)
    let f2 = make_farm(c, &fz, &fz, p);
    let u2 = make_user(c, &f2, 1_000_000);
    stake(c, &f2, &u2, 500_000).expect("stake");
    let mal = c.wallet();
    let mk = mal.pubkey();
    let mal_tok = [c.token_account(&LSOL, &mk), c.token_account(&LEAN, &mk), c.token_account(&fz, &mk)];
    let mut n = 0;
    let mut went = vec![];
    for (vault, mint, dest) in [(f.stake_vault, LSOL, mal_tok[0]), (f.reward_vault, LEAN, mal_tok[1]), (f2.stake_vault, fz, mal_tok[2]), (f2.reward_vault, fz, mal_tok[2])] {
        let prog = c.prog_of(&mint);
        let mut acc = c.account(&vault);
        acc.lamports += SOL;     // spare lamports in the vault, to be withdrawn if anyone can
        c.svm.set_account(vault, acc).unwrap();
        let before = c.account(&vault);
        let w = |a: Address| meta(a, false, true);
        let s = |a: Address| meta(a, true, false);
        let ro = |a: Address| meta(a, false, false);
        let amt = |t: u8, a: u64| { let mut d = vec![t]; d.extend_from_slice(&a.to_le_bytes()); d };
        let mut tries: Vec<(&str, Vec<AccountMeta>, Vec<u8>)> = vec![
            ("Transfer", vec![w(vault), w(dest), s(mk)], amt(3, 1)),
            ("Approve", vec![w(vault), ro(mk), s(mk)], amt(4, u64::MAX)),
            ("Revoke", vec![w(vault), s(mk)], vec![5]),
            ("SetAuthority owner", vec![w(vault), s(mk)], [vec![6u8, 2, 1], mk.as_ref().to_vec()].concat()),
            ("SetAuthority close", vec![w(vault), s(mk)], [vec![6u8, 3, 1], mk.as_ref().to_vec()].concat()),
            ("Burn", vec![w(vault), w(mint), s(mk)], amt(8, 1)),
            ("CloseAccount", vec![w(vault), w(mk), s(mk)], vec![9]),
            ("FreezeAccount", vec![w(vault), ro(mint), s(mk)], vec![10]),
            ("TransferChecked", vec![w(vault), ro(mint), w(dest), s(mk)], [amt(12, 1), vec![c.data(&mint)[44]]].concat()),
            ("ApproveChecked", vec![w(vault), ro(mint), ro(mk), s(mk)], [amt(13, 1), vec![c.data(&mint)[44]]].concat()),
            ("BurnChecked", vec![w(vault), w(mint), s(mk)], [amt(15, 1), vec![c.data(&mint)[44]]].concat()),
            ("SyncNative", vec![w(vault)], vec![17]),
            ("InitializeAccount3", vec![w(vault), ro(mint)], [vec![18u8], mk.as_ref().to_vec()].concat()),
            ("InitializeAccount", vec![w(vault), ro(mint), ro(mk), ro(address!("SysvarRent111111111111111111111111111111111"))], vec![1]),
            ("InitializeImmutableOwner", vec![w(vault)], vec![22]),
            ("Reallocate memo+cpi guard", vec![w(vault), meta(mk, true, true), ro(SYSTEM), s(mk)], vec![29, 8, 0, 11, 0]),
            ("Reallocate, payer only", vec![w(vault), meta(mk, true, true), ro(SYSTEM), ro(c.payer.pubkey())], vec![29, 8, 0]),
            ("MemoTransfer enable", vec![w(vault), s(mk)], vec![30, 0]),
            ("CpiGuard enable", vec![w(vault), s(mk)], vec![34, 0]),
            ("WithdrawExcessLamports", vec![w(vault), w(mk), s(mk)], vec![38]),
            ("UnwrapLamports", vec![w(vault), w(mk), s(mk)], vec![45, 0]),
            ("ConfidentialTransfer ApproveAccount", vec![w(vault), ro(mint), s(mk)], vec![27, 3]),
            ("TransferFee harvest to mint", vec![w(mint), w(vault)], vec![26, 4]),
            ("Batch(Approve)", vec![w(vault), ro(mk), s(mk)], [vec![255u8, 3, 9], amt(4, u64::MAX)].concat()),
            ("Batch(CloseAccount)", vec![w(vault), w(mk), s(mk)], vec![255u8, 3, 1, 9]),
            ("Batch(Transfer)", vec![w(vault), w(dest), s(mk)], [vec![255u8, 3, 9], amt(3, 1)].concat()),
        ];
        // the same with the vault's real owner (the authority) named but not signing, and with the payer (mint authority of fz)
        let auth = c.key_at(&vault, 32);
        tries.push(("Approve, the authority named unsigned", vec![w(vault), ro(mk), ro(auth)], amt(4, u64::MAX)));
        tries.push(("CloseAccount, the authority named unsigned", vec![w(vault), w(mk), ro(auth)], vec![9]));
        tries.push(("SetAuthority, the authority named unsigned", vec![w(vault), ro(auth)], [vec![6u8, 2, 1], mk.as_ref().to_vec()].concat()));
        tries.push(("Transfer, the authority named unsigned", vec![w(vault), w(dest), ro(auth)], amt(3, 1)));
        for (name, accounts, data) in tries {
            n += 1;
            let signs = accounts.iter().any(|a| a.pubkey == mk && a.is_signer);
            let res = if signs { c.send(&[tok(&prog, accounts, data)], &[&mal]) } else { c.send(&[tok(&prog, accounts, data)], &[]) };
            if c.account(&vault) != before { went.push(format!("{name} CHANGED the vault ({} bytes, {res:?})", before.data.len())); c.svm.set_account(vault, before.clone()).unwrap(); }
            else if res.is_ok() { obs(format!("{name} on a {}-byte vault of {} returns Ok and changes nothing", before.data.len(), if prog == TOKEN { "SPL Token" } else { "Token-2022" })); }
        }
    }
    r.check(&format!("vaults: {n} attempts by an outsider on four vaults (SPL Token 165, Token-2022 ATA 170, Token-2022 165 x2): transfer, approve, set authority, burn, close, freeze, re-initialize, reallocate, extensions, lamports, batch: no vault changes by a byte or a lamport"), went.is_empty(), went.join(" | "));

    // the freeze authority (the known, stated risk): confirm what it does and that it is the only lever
    let b = c.balance(&u2.stake_tok);
    let fr = c.send(&[t22(vec![meta(f2.stake_vault, false, true), meta(fz, false, false), meta(pk, true, false)], vec![10])], &[]);
    let ex = exit(c, &f2, &u2);
    r.check("vaults (CONFIRMED RISK): the freeze authority of the stake mint freezes the stake vault: Exit fails, the stake is held", fr.is_ok() && ex.is_err() && c.balance(&u2.stake_tok) == b, format!("{fr:?} {ex:?}"));
    let th = c.send(&[t22(vec![meta(f2.stake_vault, false, true), meta(fz, false, false), meta(pk, true, false)], vec![11])], &[]);
    r.check("vaults: thawed, the Exit returns everything", th.is_ok() && exit(c, &f2, &u2).is_ok() && c.balance(&u2.stake_tok) == b + 500_000, String::new());
    // the real mints have no freeze authority: freezing lSOL's / $LEAN's vaults is impossible for anyone
    r.eq("vaults: lSOL and $LEAN have no freeze authority (bytes 46..50 of the fixtures)", (c.data(&LSOL)[46..50].to_vec(), c.data(&LEAN)[46..50].to_vec()), (vec![0; 4], vec![0; 4]));

    // lookalikes at Open
    let spl = x.spl;
    let m22 = x.plain;
    let mut bad = vec![];
    let mut try_vault = |c: &mut Chain, name: &str, stake_side: bool, f: &dyn Fn(&mut Chain, &Address, &Address) -> Address| {
        let s = c.slot() + 10;
        c.set_slot(s);
        let p = Params { rate: 10, start: s + 5, end: s + 100 };
        let mut o = prepare(c, &m22, &m22, p);
        let v = f(c, &o.auth, &o.funder.pubkey());
        if stake_side { o.stake_vault = v } else { o.reward_vault = v }
        let res = o.send(c);
        if res.is_ok() { bad.push(format!("{name} ({}): OPENED", if stake_side { "stake" } else { "reward" })); }
    };
    for side in [true, false] {
        // 170 bytes, type byte 2, but another extension in place of immutable owner
        for (name, ext, tyb) in [("170 bytes with CpiGuard(11) len 1", vec![11u8, 0, 1, 0, 1], 2u8), ("170 bytes with MemoTransfer(8) len 1", vec![8, 0, 1, 0, 1], 2), ("170 bytes, type byte 1", vec![7, 0, 0, 0], 1),
            ("170 bytes, type byte 0", vec![7, 0, 0, 0], 0), ("170 bytes, entry 7 with length 1", vec![7, 0, 1, 0], 2), ("170 bytes, type 0x0107", vec![7, 1, 0, 0], 2)] {
            try_vault(c, name, side, &|c, auth, _| { let a = c.token_account(&m22, auth); let mut d = c.data(&a); d.push(tyb); d.extend_from_slice(&ext); d.resize(170, 0); c.put(d, &TOKEN_2022) });
        }
        for len in [166usize, 167, 169, 171, 174, 175, 355] {
            try_vault(c, &format!("{len} bytes"), side, &|c, auth, _| { let a = c.token_account(&m22, auth); let mut d = c.data(&a); d.push(2); d.extend_from_slice(&[7, 0, 0, 0]); d.resize(len, 0); c.put(d, &TOKEN_2022) });
        }
        try_vault(c, "a delegate set", side, &|c, auth, _| { let a = c.token_account(&m22, auth); c.set_bytes(&a, 72, &[1, 0, 0, 0]); a });
        try_vault(c, "a close authority set", side, &|c, auth, _| { let a = c.token_account(&m22, auth); c.set_bytes(&a, 129, &[1, 0, 0, 0]); a });
        try_vault(c, "frozen", side, &|c, auth, _| { let a = c.token_account(&m22, auth); c.set_bytes(&a, 108, &[2]); a });
        try_vault(c, "uninitialized", side, &|c, auth, _| { let a = c.token_account(&m22, auth); c.set_bytes(&a, 108, &[0]); a });
        try_vault(c, "native flag", side, &|c, auth, _| { let a = c.token_account(&m22, auth); c.set_bytes(&a, 109, &[1, 0, 0, 0]); a });
        try_vault(c, "owned by the funder", side, &|c, _, funder| c.token_account(&m22, funder));
        try_vault(c, "a token account's bytes under the System program", side, &|c, auth, _| { let a = c.token_account(&m22, auth); let d = c.data(&a); c.put(d, &SYSTEM) });
        try_vault(c, "a token account's bytes under the farm program", side, &|c, auth, _| { let a = c.token_account(&m22, auth); let d = c.data(&a); let p = c.prog; c.put(d, &p) });
        try_vault(c, "another farm's vault", side, &|_, _, _| if side { x.good.stake_vault } else { x.good.reward_vault });
    }
    r.check("vaults: 42 lookalike vaults at Open (wrong 170-byte forms, odd sizes, delegate, close authority, frozen, native, wrong owner or program, another farm's vault), on either side: none opens", bad.is_empty(), bad.join(" | "));
    // the stake vault of another mint than the opener says / of another program than the reward's: opens (by design)
    let s = c.slot() + 10;
    c.set_slot(s);
    let o = prepare(c, &spl, &m22, Params { rate: 10, start: s + 5, end: s + 100 });
    r.ok("vaults: the two vaults of one farm on different programs", o.send(c));
    let _ = pk;
}

pub fn run(r: &mut Report, so: &[u8], fixtures: &std::path::Path) {
    let only = std::env::var("ONLY").unwrap_or_default();
    let want = |k: &str| only.is_empty() || only.split(',').any(|o| o == k);
    let mut c = Chain::new(so);
    let x = setup(&mut c);
    if want("tlv") { tlv(r, &mut c, &x); }
    if want("ext") { later_extensions(r, &mut c, &x); }
    if want("growth") { growth(r, &mut c, &x); }
    if want("vaults") { vaults(r, &mut c, &x, fixtures); }
    crate::rt2b::run(r, &mut c, &x, fixtures, &want);
}
