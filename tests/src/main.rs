//! The farm program in LiteSVM: Agave's runtime with the real SPL Token and Token-2022 programs. Every instruction's
//! success path and every refusal is tried, amounts are compared with a model of the farm written here (128-bit
//! arithmetic), and a long run of random operations checks after every step that the chain's records equal the
//! model's, that each stake vault holds at least the sum of its positions, each reward vault at least what is still
//! owed, and that what a farm has paid never exceeds its budget.
//!
//!     cargo run --release --manifest-path tests/Cargo.toml [STEPS=6000] [SEED=1]

use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::{address, Address},
    solana_clock::Clock,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

const TOKEN: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN_2022: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const SYSTEM: Address = address!("11111111111111111111111111111111");
const SOL: u64 = 1_000_000_000;
const FARM_SIZE: usize = 152;
const POS_SIZE: usize = 96;
const FARM_MAGIC: u64 = 0x3130304d5241464c;
const POS_MAGIC: u64 = 0x313030534f50464c;

fn rent(len: usize) -> u64 { (128 + len as u64) * 6960 }
fn meta(k: Address, signer: bool, writable: bool) -> AccountMeta {
    if writable { AccountMeta::new(k, signer) } else { AccountMeta::new_readonly(k, signer) }
}

// ---------------------------------------------------------------- the chain

struct Chain {
    svm: LiteSVM,
    payer: Keypair,
    prog: Address,
}

impl Chain {
    fn new(so: &[u8]) -> Chain {
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        let prog = Address::new_unique();
        svm.add_program(prog, so).expect("lean_farms.so does not load");
        svm.set_account(payer.pubkey(), Account { lamports: 1_000_000 * SOL, owner: SYSTEM, ..Default::default() }).unwrap();
        let mut c = Chain { svm, payer, prog };
        c.set_slot(1000);
        c
    }

    fn slot(&self) -> u64 { self.svm.get_sysvar::<Clock>().slot }
    fn set_slot(&mut self, s: u64) {
        let mut clock = self.svm.get_sysvar::<Clock>();
        clock.slot = s;
        self.svm.set_sysvar(&clock);
    }

    fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<(), String> {
        self.svm.expire_blockhash();
        let msg = Message::new(ixs, Some(&self.payer.pubkey()));
        let mut all: Vec<&Keypair> = vec![&self.payer];
        all.extend_from_slice(signers);
        let tx = Transaction::new(&all, msg, self.svm.latest_blockhash());
        match self.svm.send_transaction(tx) {
            Ok(_) => Ok(()),
            Err(e) => Err(if std::env::var("LOGS").is_ok() { format!("{:?} {:?}", e.err, e.meta.logs) } else { format!("{:?}", e.err) }),
        }
    }

    fn account(&self, a: &Address) -> Account { self.svm.get_account(a).unwrap_or_default() }
    fn data(&self, a: &Address) -> Vec<u8> { self.account(a).data }
    fn u64_at(&self, a: &Address, o: usize) -> u64 { u64::from_le_bytes(self.data(a)[o..o + 8].try_into().unwrap()) }
    fn key_at(&self, a: &Address, o: usize) -> Address { Address::try_from(&self.data(a)[o..o + 32]).unwrap() }
    fn balance(&self, a: &Address) -> u64 { self.u64_at(a, 64) }
    fn set_u64(&mut self, a: &Address, o: usize, v: u64) {
        let mut acc = self.account(a);
        acc.data[o..o + 8].copy_from_slice(&v.to_le_bytes());
        self.svm.set_account(*a, acc).unwrap();
    }
    fn set_bytes(&mut self, a: &Address, o: usize, v: &[u8]) {
        let mut acc = self.account(a);
        acc.data[o..o + v.len()].copy_from_slice(v);
        self.svm.set_account(*a, acc).unwrap();
    }
    fn wallet(&mut self) -> Keypair {
        let k = Keypair::new();
        self.svm.set_account(k.pubkey(), Account { lamports: 10 * SOL, owner: SYSTEM, ..Default::default() }).unwrap();
        k
    }

    fn create_account(&self, to: &Address, len: usize, owner: &Address) -> Instruction {
        let mut d = vec![0u8; 4];
        d.extend_from_slice(&rent(len).to_le_bytes());
        d.extend_from_slice(&(len as u64).to_le_bytes());
        d.extend_from_slice(owner.as_ref());
        Instruction { program_id: SYSTEM, accounts: vec![meta(self.payer.pubkey(), true, true), meta(*to, true, true)], data: d }
    }
    /// A fresh account of `len` zero bytes owned by `owner` (as a System CreateAccount leaves it).
    fn fresh(&mut self, len: usize, owner: &Address) -> Keypair {
        let k = Keypair::new();
        let ix = self.create_account(&k.pubkey(), len, owner);
        self.send(&[ix], &[&k]).expect("the account is not created");
        k
    }

    // ------------------------------------------------ tokens

    /// A mint of `prog` with the payer as mint authority and, if asked, as freeze authority.
    fn mint_with(&mut self, prog: &Address, decimals: u8, freeze: bool) -> Address {
        let mint = Address::new_unique();
        self.svm.set_account(mint, Account { lamports: SOL, data: vec![0; 82], owner: *prog, ..Default::default() }).unwrap();
        let mut d = vec![20u8, decimals];
        d.extend_from_slice(self.payer.pubkey().as_ref());
        if freeze { d.push(1); d.extend_from_slice(self.payer.pubkey().as_ref()); } else { d.push(0); }
        self.send(&[Instruction { program_id: *prog, accounts: vec![meta(mint, false, true)], data: d }], &[]).expect("the mint is not made");
        mint
    }
    fn mint(&mut self, decimals: u8) -> Address { self.mint_with(&TOKEN, decimals, false) }
    /// A token account of `prog` for `mint`, owned by `owner` (InitializeAccount3).
    fn token_account_of(&mut self, prog: &Address, mint: &Address, owner: &Address) -> Address {
        let a = Address::new_unique();
        self.svm.set_account(a, Account { lamports: rent(165), data: vec![0; 165], owner: *prog, ..Default::default() }).unwrap();
        let mut d = vec![18u8];
        d.extend_from_slice(owner.as_ref());
        self.send(&[Instruction { program_id: *prog, accounts: vec![meta(a, false, true), meta(*mint, false, false)], data: d }], &[])
            .expect("the token account is not made");
        a
    }
    fn token_account(&mut self, mint: &Address, owner: &Address) -> Address { self.token_account_of(&TOKEN, mint, owner) }
    fn mint_to_of(&mut self, prog: &Address, mint: &Address, to: &Address, amount: u64) {
        let mut d = vec![7u8];
        d.extend_from_slice(&amount.to_le_bytes());
        let ix = Instruction { program_id: *prog, accounts: vec![meta(*mint, false, true), meta(*to, false, true), meta(self.payer.pubkey(), true, false)], data: d };
        self.send(&[ix], &[]).expect("tokens are not minted");
    }
    fn mint_to(&mut self, mint: &Address, to: &Address, amount: u64) { self.mint_to_of(&TOKEN, mint, to, amount) }
}

// ---------------------------------------------------------------- the farm's instructions

#[derive(Clone, Copy)]
struct Params { rate: u64, start: u64, end: u64 }
impl Params {
    fn budget(&self) -> u64 { self.rate * (self.end - self.start) }
    /// The scale the program gives a farm: the largest with budget * scale < 2^64.
    fn scale(&self) -> u64 { u64::MAX / self.budget() }
}

#[allow(clippy::too_many_arguments)]
fn open_ix(c: &Chain, farm: &Address, funder: &Address, funder_tok: &Address, reward_vault: &Address, reward_mint: &Address,
    auth: &Address, tok_prog: &Address, stake_vault: &Address, bump: u8, p: Params) -> Instruction {
    let mut d = vec![0u8, bump];
    for v in [p.rate, p.start, p.end] { d.extend_from_slice(&v.to_le_bytes()); }
    Instruction {
        program_id: c.prog,
        accounts: vec![meta(*farm, true, true), meta(*funder, true, false), meta(*funder_tok, false, true), meta(*reward_vault, false, true),
            meta(*reward_mint, false, false), meta(*auth, false, false), meta(*tok_prog, false, false), meta(*stake_vault, false, false)],
        data: d,
    }
}

/// The accounts of Stake, Claim and Exit: farm, position, user, the user's token account, the vault, the mint, the
/// authority, the token program.
#[derive(Clone)]
struct Accs { farm: Address, pos: Address, user: Address, user_tok: Address, vault: Address, mint: Address, auth: Address, tok_prog: Address, pos_signs: bool, user_signs: bool }

impl Accs {
    fn metas(&self) -> Vec<AccountMeta> {
        vec![meta(self.farm, false, true), meta(self.pos, self.pos_signs, true), meta(self.user, self.user_signs, false), meta(self.user_tok, false, true),
            meta(self.vault, false, true), meta(self.mint, false, false), meta(self.auth, false, false), meta(self.tok_prog, false, false)]
    }
}
fn stake_ix(c: &Chain, a: &Accs, amount: u64) -> Instruction {
    let mut d = vec![1u8];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: c.prog, accounts: a.metas(), data: d }
}
fn claim_ix(c: &Chain, a: &Accs) -> Instruction { Instruction { program_id: c.prog, accounts: a.metas(), data: vec![2] } }
fn exit_ix(c: &Chain, a: &Accs) -> Instruction { Instruction { program_id: c.prog, accounts: a.metas(), data: vec![3] } }

// ---------------------------------------------------------------- setup

struct Farm { key: Address, auth: Address, bump: u8, stake_mint: Address, reward_mint: Address, stake_vault: Address, reward_vault: Address, p: Params }

impl Farm {
    fn budget(&self) -> u64 { self.p.rate * (self.p.end - self.p.start) }
}

fn authority(c: &Chain, farm: &Address) -> (Address, u8) { Address::find_program_address(&[b"farm", farm.as_ref()], &c.prog) }

/// The pieces of an Open, so that a test can spoil one before sending.
struct Opening { farm: Keypair, funder: Keypair, funder_tok: Address, auth: Address, bump: u8, stake_mint: Address, reward_mint: Address, stake_vault: Address, reward_vault: Address, p: Params }

fn prepare(c: &mut Chain, stake_mint: &Address, reward_mint: &Address, p: Params) -> Opening {
    let farm = c.fresh(FARM_SIZE, &c.prog.clone());
    let (auth, bump) = authority(c, &farm.pubkey());
    let stake_vault = c.token_account(stake_mint, &auth);
    let reward_vault = c.token_account(reward_mint, &auth);
    let funder = c.wallet();
    let funder_tok = c.token_account(reward_mint, &funder.pubkey());
    c.mint_to(reward_mint, &funder_tok, p.rate.saturating_mul(p.end.saturating_sub(p.start)));
    Opening { farm, funder, funder_tok, auth, bump, stake_mint: *stake_mint, reward_mint: *reward_mint, stake_vault, reward_vault, p }
}
impl Opening {
    fn ix(&self, c: &Chain) -> Instruction {
        open_ix(c, &self.farm.pubkey(), &self.funder.pubkey(), &self.funder_tok, &self.reward_vault, &self.reward_mint, &self.auth, &TOKEN, &self.stake_vault, self.bump, self.p)
    }
    fn send(&self, c: &mut Chain) -> Result<(), String> { let ix = self.ix(c); c.send(&[ix], &[&self.farm, &self.funder]) }
    fn farm(&self) -> Farm {
        Farm { key: self.farm.pubkey(), auth: self.auth, bump: self.bump, stake_mint: self.stake_mint, reward_mint: self.reward_mint, stake_vault: self.stake_vault, reward_vault: self.reward_vault, p: self.p }
    }
}
fn make_farm(c: &mut Chain, stake_mint: &Address, reward_mint: &Address, p: Params) -> Farm {
    let o = prepare(c, stake_mint, reward_mint, p);
    o.send(c).expect("the farm does not open");
    o.farm()
}

struct User { kp: Keypair, stake_tok: Address, reward_tok: Address, pos: Keypair }

/// A user of farm `f` with `tokens` stake tokens and a fresh position account.
fn make_user(c: &mut Chain, f: &Farm, tokens: u64) -> User {
    let kp = c.wallet();
    let stake_tok = c.token_account(&f.stake_mint, &kp.pubkey());
    let reward_tok = c.token_account(&f.reward_mint, &kp.pubkey());
    c.mint_to(&f.stake_mint, &stake_tok, tokens);
    let pos = c.fresh(POS_SIZE, &c.prog.clone());
    User { kp, stake_tok, reward_tok, pos }
}
fn stake_accs(f: &Farm, u: &User) -> Accs {
    Accs { farm: f.key, pos: u.pos.pubkey(), user: u.kp.pubkey(), user_tok: u.stake_tok, vault: f.stake_vault, mint: f.stake_mint, auth: f.auth, tok_prog: TOKEN, pos_signs: false, user_signs: true }
}
fn reward_accs(f: &Farm, u: &User) -> Accs {
    Accs { user_tok: u.reward_tok, vault: f.reward_vault, mint: f.reward_mint, ..stake_accs(f, u) }
}
/// Stake; the position signs when it is new.
fn stake(c: &mut Chain, f: &Farm, u: &User, amount: u64) -> Result<(), String> {
    let new = c.u64_at(&u.pos.pubkey(), 0) == 0;
    let ix = stake_ix(c, &Accs { pos_signs: new, ..stake_accs(f, u) }, amount);
    if new { c.send(&[ix], &[&u.kp, &u.pos]) } else { c.send(&[ix], &[&u.kp]) }
}
fn claim(c: &mut Chain, f: &Farm, u: &User) -> Result<(), String> { let ix = claim_ix(c, &reward_accs(f, u)); c.send(&[ix], &[&u.kp]) }
fn exit(c: &mut Chain, f: &Farm, u: &User) -> Result<(), String> { let ix = exit_ix(c, &stake_accs(f, u)); c.send(&[ix], &[&u.kp]) }

// ---------------------------------------------------------------- the model

#[derive(Clone, Copy, PartialEq, Debug)]
struct MFarm { rate: u64, start: u64, end: u64, scale: u64, last: u64, acc: u64, carry: u64, total: u64, paid: u64 }
#[derive(Clone, Copy, PartialEq, Debug, Default)]
struct MPos { amount: u64, mark: u64, rewards: u64 }

impl MFarm {
    fn new(p: Params) -> MFarm { MFarm { rate: p.rate, start: p.start, end: p.end, scale: p.scale(), last: p.start, acc: 0, carry: 0, total: 0, paid: 0 } }
    fn budget(&self) -> u64 { self.rate * (self.end - self.start) }
    /// `last`, `acc`, `carry` at slot `now`; None where the program fails.
    fn accrue(&self, now: u64) -> Option<(u64, u64, u64)> {
        let t = now.min(self.end);
        if t <= self.last { return Some((self.last, self.acc, self.carry)); }
        if self.total == 0 { return Some((t, self.acc, self.carry)); }
        let r = self.carry.checked_add(self.rate.checked_mul(t - self.last)?)?;
        let inc = u64::try_from(r as u128 * self.scale as u128 / self.total as u128).ok()?;
        let used = u64::try_from((inc as u128 * self.total as u128).div_ceil(self.scale as u128)).ok()?;
        Some((t, self.acc.checked_add(inc)?, r.checked_sub(used)?))
    }
    fn settle(&self, p: &MPos, acc: u64) -> Option<u64> {
        let earned = u64::try_from(p.amount as u128 * acc.checked_sub(p.mark)? as u128 / self.scale as u128).ok()?;
        p.rewards.checked_add(earned)
    }
    fn stake(&mut self, p: &mut MPos, amount: u64, now: u64) -> Option<()> {
        let (last, acc, carry) = self.accrue(now)?;
        let rewards = self.settle(p, acc)?;
        let a = p.amount.checked_add(amount)?;
        let total = self.total.checked_add(amount)?;
        (self.last, self.acc, self.carry, self.total) = (last, acc, carry, total);
        *p = MPos { amount: a, mark: acc, rewards };
        Some(())
    }
    /// What a Claim pays.
    fn claim(&mut self, p: &mut MPos, now: u64) -> Option<u64> {
        let (last, acc, carry) = self.accrue(now)?;
        let due = self.settle(p, acc)?;
        let paid = self.paid.checked_add(due)?;
        (self.last, self.acc, self.carry, self.paid) = (last, acc, carry, paid);
        p.mark = acc;
        p.rewards = 0;
        Some(due)
    }
    /// What an Exit returns.
    fn exit(&mut self, p: &mut MPos) -> Option<u64> {
        let a = p.amount;
        self.total = self.total.checked_sub(a)?;
        p.amount = 0;
        Some(a)
    }
    /// What a Claim at `now` would pay the position.
    fn owed(&self, p: &MPos, now: u64) -> u64 {
        let (_, acc, _) = self.accrue(now).expect("the model's schedule overflows");
        self.settle(p, acc).expect("the model's settlement overflows")
    }
}

fn chain_farm(c: &Chain, f: &Address) -> MFarm {
    MFarm { rate: c.u64_at(f, 80), start: c.u64_at(f, 88), end: c.u64_at(f, 96), scale: c.u64_at(f, 104), last: c.u64_at(f, 112),
        acc: c.u64_at(f, 120), carry: c.u64_at(f, 128), total: c.u64_at(f, 136), paid: c.u64_at(f, 144) }
}
fn chain_pos(c: &Chain, p: &Address) -> MPos { MPos { amount: c.u64_at(p, 72), mark: c.u64_at(p, 80), rewards: c.u64_at(p, 88) } }

// ---------------------------------------------------------------- reporting

struct Report { passed: u32, failed: u32 }

impl Report {
    fn check(&mut self, what: &str, ok: bool, detail: String) {
        if ok { self.passed += 1 } else { self.failed += 1 }
        println!("{}  {what}{}", if ok { "ok  " } else { "FAIL" }, if detail.is_empty() { String::new() } else { format!(" ({detail})") });
    }
    fn ok(&mut self, what: &str, res: Result<(), String>) -> bool {
        let ok = res.is_ok();
        self.check(what, ok, if let Err(e) = res { e } else { String::new() });
        ok
    }
    /// Refused, with an error whose text contains `want`.
    fn refused(&mut self, what: &str, res: Result<(), String>, want: &str) {
        match res {
            Ok(_) => self.check(what, false, "it went through".into()),
            Err(e) => self.check(what, e.contains(want), format!("refused: {e}")),
        }
    }
    fn eq<T: PartialEq + std::fmt::Debug>(&mut self, what: &str, got: T, want: T) {
        let ok = got == want;
        self.check(what, ok, if ok { String::new() } else { format!("got {got:?}, want {want:?}") });
    }
}
fn custom(n: u32) -> String { format!("Custom({n})") }

const P: Params = Params { rate: 1_000, start: 2_000, end: 12_000 };

// ---------------------------------------------------------------- Open

fn open_tests(r: &mut Report, c: &mut Chain) {
    let (sm, rm) = (c.mint(6), c.mint(9));
    let o = prepare(c, &sm, &rm, P);
    let before = c.balance(&o.funder_tok);
    r.ok("open: a farm opens", o.send(c));
    let f = o.farm();
    r.check("open: the record holds the vaults, the schedule and an empty state",
        c.u64_at(&f.key, 0) == FARM_MAGIC && c.u64_at(&f.key, 8) == f.bump as u64 && c.key_at(&f.key, 16) == f.stake_vault
            && c.key_at(&f.key, 48) == f.reward_vault && chain_farm(c, &f.key) == MFarm::new(P), String::new());
    r.eq("open: the whole budget moved from the funder to the reward vault", (c.balance(&f.reward_vault), before - c.balance(&o.funder_tok)), (f.budget(), f.budget()));
    r.eq("open: the stake vault is untouched", c.balance(&f.stake_vault), 0);
    r.refused("open: an opened farm is not opened again", o.send(c), "AccountAlreadyInitialized");

    // the same mint for stake and rewards: two vaults all the same
    let o = prepare(c, &sm, &sm, P);
    r.ok("open: stake mint = reward mint", o.send(c));
    r.check("open: its two vaults are different accounts", o.stake_vault != o.reward_vault && c.balance(&o.reward_vault) == o.farm().budget() && c.balance(&o.stake_vault) == 0, String::new());

    // who must sign
    let o = prepare(c, &sm, &rm, P);
    let mut ix = o.ix(c);
    ix.accounts[0] = meta(o.farm.pubkey(), false, true);
    r.refused("open: the farm account must sign", c.send(&[ix], &[&o.funder]), "MissingRequiredSignature");
    let mut ix = o.ix(c);
    ix.accounts[1] = meta(o.funder.pubkey(), false, false);
    r.refused("open: the funder must sign", c.send(&[ix], &[&o.farm]), "MissingRequiredSignature");
    let mut ix = o.ix(c);
    ix.accounts[0] = meta(o.farm.pubkey(), true, false);
    r.refused("open: the farm account must be writable", c.send(&[ix], &[&o.farm, &o.funder]), "InvalidAccountData");

    // the farm account
    let other = c.fresh(FARM_SIZE, &SYSTEM);
    let mut ix = o.ix(c);
    ix.accounts[0] = meta(other.pubkey(), true, true);
    r.refused("open: a farm account of another program", c.send(&[ix], &[&other, &o.funder]), "IllegalOwner");
    for len in [FARM_SIZE - 8, FARM_SIZE + 8] {
        let small = c.fresh(len, &c.prog.clone());
        let mut ix = o.ix(c);
        ix.accounts[0] = meta(small.pubkey(), true, true);
        r.refused(&format!("open: a farm account of {len} bytes"), c.send(&[ix], &[&small, &o.funder]), "InvalidAccountData");
    }

    // the authority
    let (_, canonical) = authority(c, &o.farm.pubkey());
    let mut ix = o.ix(c);
    ix.data[1] = canonical.wrapping_sub(1);
    let res = c.send(&[ix], &[&o.farm, &o.funder]);
    r.check("open: a bump that does not derive the authority", res.is_err(), format!("{res:?}"));
    // a key pair as the authority, signing: it could empty the vaults
    let key_auth = c.wallet();
    let (sv, rv) = (c.token_account(&sm, &key_auth.pubkey()), c.token_account(&rm, &key_auth.pubkey()));
    let mut ix = o.ix(c);
    (ix.accounts[3], ix.accounts[5], ix.accounts[7]) = (meta(rv, false, true), meta(key_auth.pubkey(), true, false), meta(sv, false, false));
    r.refused("open: an authority that signs", c.send(&[ix], &[&o.farm, &o.funder, &key_auth]), &custom(6));
    let mut ix = o.ix(c);
    (ix.accounts[3], ix.accounts[5], ix.accounts[7]) = (meta(rv, false, true), meta(key_auth.pubkey(), false, false), meta(sv, false, false));
    let res = c.send(&[ix], &[&o.farm, &o.funder]);
    r.check("open: a key pair as authority, not signing: the program cannot sign for it", res.is_err(), format!("{res:?}"));

    // the vaults
    let stranger = c.wallet();
    let foreign = c.token_account(&sm, &stranger.pubkey());
    let mut ix = o.ix(c);
    ix.accounts[7] = meta(foreign, false, false);
    r.refused("open: a stake vault the authority does not own", c.send(&[ix], &[&o.farm, &o.funder]), &custom(5));
    let foreign = c.token_account(&rm, &stranger.pubkey());
    let mut ix = o.ix(c);
    ix.accounts[3] = meta(foreign, false, true);
    r.refused("open: a reward vault the authority does not own", c.send(&[ix], &[&o.farm, &o.funder]), &custom(5));
    // a delegate, a close authority, a frozen account, a native account, an uninitialized one: bytes set directly
    // (the authority cannot sign the token program's instructions that would set them)
    let spoil: [(&str, usize, Vec<u8>); 5] = [
        ("with a delegate", 72, vec![1, 0, 0, 0]),
        ("with a close authority", 129, vec![1, 0, 0, 0]),
        ("that is frozen", 108, vec![2]),
        ("that is native", 109, vec![1, 0, 0, 0]),
        ("that is not initialized", 108, vec![0]),
    ];
    for (which, idx, mint) in [("stake", 7usize, sm), ("reward", 3usize, rm)] {
        for (what, off, bytes) in &spoil {
            let v = c.token_account(&mint, &o.auth);
            c.set_bytes(&v, *off, bytes);
            let mut ix = o.ix(c);
            ix.accounts[idx] = meta(v, false, idx == 3);
            r.refused(&format!("open: a {which} vault {what}"), c.send(&[ix], &[&o.farm, &o.funder]), &custom(5));
        }
    }
    let mut ix = o.ix(c);
    ix.accounts[7] = meta(o.reward_vault, false, false);
    let res = c.send(&[ix], &[&o.farm, &o.funder]);
    r.check("open: one account as both vaults", res.is_err(), format!("{res:?}"));
    let mut ix = o.ix(c);
    ix.accounts[2] = meta(o.reward_vault, false, true);
    let res = c.send(&[ix], &[&o.farm, &o.funder]);
    r.check("open: the reward vault as the funder's account", res.is_err(), format!("{res:?}"));

    // Token-2022: its accounts are not vaults, and it is not called
    let m22 = c.mint_with(&TOKEN_2022, 6, false);
    let v22 = c.token_account_of(&TOKEN_2022, &m22, &o.auth);
    let mut ix = o.ix(c);
    ix.accounts[7] = meta(v22, false, false);
    r.refused("open: a Token-2022 account as stake vault", c.send(&[ix], &[&o.farm, &o.funder]), &custom(5));
    let mut ix = o.ix(c);
    ix.accounts[6] = meta(TOKEN_2022, false, false);
    r.refused("open: Token-2022 as the token program", c.send(&[ix], &[&o.farm, &o.funder]), "IncorrectProgramId");
    let f22 = c.token_account_of(&TOKEN_2022, &m22, &o.funder.pubkey());
    c.mint_to_of(&TOKEN_2022, &m22, &f22, 1 << 40);
    let mut ix = o.ix(c);
    (ix.accounts[2], ix.accounts[3], ix.accounts[4], ix.accounts[6]) = (meta(f22, false, true), meta(v22, false, true), meta(m22, false, false), meta(TOKEN_2022, false, false));
    r.refused("open: a whole Token-2022 farm", c.send(&[ix], &[&o.farm, &o.funder]), "IncorrectProgramId");
    let mut ix = o.ix(c);
    ix.accounts[6] = meta(SYSTEM, false, false);
    r.refused("open: another program as the token program", c.send(&[ix], &[&o.farm, &o.funder]), "IncorrectProgramId");

    // the reward mint and the funder's account
    let mut ix = o.ix(c);
    ix.accounts[2] = meta(rm, false, true);
    r.refused("open: a mint as the funder's token account", c.send(&[ix], &[&o.farm, &o.funder]), "InvalidAccountData");
    let mut ix = o.ix(c);
    ix.accounts[4] = meta(sm, false, false);
    let res = c.send(&[ix], &[&o.farm, &o.funder]);
    r.check("open: another mint than the reward vault's", res.is_err(), format!("{res:?}"));
    let poor = c.token_account(&rm, &o.funder.pubkey());
    c.mint_to(&rm, &poor, o.farm().budget() - 1);
    let mut ix = o.ix(c);
    ix.accounts[2] = meta(poor, false, true);
    let res = c.send(&[ix], &[&o.farm, &o.funder]);
    r.check("open: a funder one unit short of the budget", res.is_err(), format!("{res:?}"));

    // the schedule
    let now = c.slot();
    let bad: [(&str, Params, String); 6] = [
        ("a start before now", Params { start: now - 1, ..P }, custom(4)),
        ("an end equal to the start", Params { end: P.start, ..P }, custom(4)),
        ("an end before the start", Params { end: P.start - 1, ..P }, custom(4)),
        ("a rate of 0 (no budget)", Params { rate: 0, ..P }, custom(4)),
        ("a budget over 64 bits", Params { rate: u64::MAX / 2, ..P }, "ArithmeticOverflow".into()),
        ("a budget just over 64 bits", Params { rate: u64::MAX / (P.end - P.start) + 1, ..P }, "ArithmeticOverflow".into()),
    ];
    for (what, p, want) in bad {
        let ix = open_ix(c, &o.farm.pubkey(), &o.funder.pubkey(), &o.funder_tok, &o.reward_vault, &o.reward_mint, &o.auth, &TOKEN, &o.stake_vault, o.bump, p);
        r.refused(&format!("open: {what}"), c.send(&[ix], &[&o.farm, &o.funder]), &want);
    }
    // the instruction data and the accounts
    for len in [25usize, 27, 34] {
        let mut ix = o.ix(c);
        ix.data.resize(len, 0);
        r.refused(&format!("open: {len} bytes of data"), c.send(&[ix], &[&o.farm, &o.funder]), "InvalidInstructionData");
    }
    let mut ix = o.ix(c);
    ix.accounts.pop();
    r.refused("open: seven accounts", c.send(&[ix], &[&o.farm, &o.funder]), "NotEnoughAccountKeys");
    let mut ix = o.ix(c);
    ix.data = vec![9];
    r.refused("an unknown instruction", c.send(&[ix], &[&o.farm, &o.funder]), "InvalidInstructionData");
    let mut ix = o.ix(c);
    ix.data = vec![];
    r.refused("no instruction data", c.send(&[ix], &[&o.farm, &o.funder]), "InvalidInstructionData");
    // after all these refusals the farm still opens, here starting at the current slot
    let p = Params { start: now, ..P };
    c.mint_to(&rm, &o.funder_tok, p.budget());
    let ix = open_ix(c, &o.farm.pubkey(), &o.funder.pubkey(), &o.funder_tok, &o.reward_vault, &o.reward_mint, &o.auth, &TOKEN, &o.stake_vault, o.bump, p);
    r.ok("open: starting at the current slot", c.send(&[ix], &[&o.farm, &o.funder]));
    r.eq("open: the scale is the largest with budget * scale < 2^64", (c.u64_at(&o.farm.pubkey(), 104), c.balance(&o.reward_vault)), (u64::MAX / p.budget(), p.budget()));
    // the largest budget there is: scale 1
    let p = Params { rate: u64::MAX / 10, start: now, end: now + 10 };
    let big = c.mint(0);
    let o = prepare(c, &sm, &big, p);
    r.ok("open: the largest budget 64 bits hold", o.send(c));
    r.eq("open: its scale is 1", c.u64_at(&o.farm.pubkey(), 104), 1);
}

// ---------------------------------------------------------------- Stake, Claim, Exit

fn flow_tests(r: &mut Report, c: &mut Chain) {
    c.set_slot(1000);
    let (sm, rm) = (c.mint(6), c.mint(9));
    let f = make_farm(c, &sm, &rm, P);
    let g = make_farm(c, &sm, &rm, P);
    let (alice, bob) = (make_user(c, &f, 1_000_000), make_user(c, &f, 1_000_000));
    let mut m = MFarm::new(P);
    let (mut ma, mut mb) = (MPos::default(), MPos::default());

    // ---- Stake: refusals first
    let good = Accs { pos_signs: true, ..stake_accs(&f, &alice) };
    let ix = stake_ix(c, &Accs { pos_signs: false, ..good.clone() }, 500);
    r.refused("stake: a new position must sign", c.send(&[ix], &[&alice.kp]), "MissingRequiredSignature");
    let ix = stake_ix(c, &Accs { user_signs: false, ..good.clone() }, 500);
    r.refused("stake: the user must sign", c.send(&[ix], &[&alice.pos]), "MissingRequiredSignature");
    let ix = stake_ix(c, &Accs { vault: f.reward_vault, ..good.clone() }, 500);
    r.refused("stake: the reward vault as the vault", c.send(&[ix], &[&alice.kp, &alice.pos]), &custom(1));
    let ix = stake_ix(c, &Accs { vault: g.stake_vault, ..good.clone() }, 500);
    r.refused("stake: another farm's vault", c.send(&[ix], &[&alice.kp, &alice.pos]), &custom(1));
    let mine = c.token_account(&sm, &alice.kp.pubkey());
    let ix = stake_ix(c, &Accs { vault: mine, ..good.clone() }, 500);
    r.refused("stake: the user's own account as the vault", c.send(&[ix], &[&alice.kp, &alice.pos]), &custom(1));
    let ix = stake_ix(c, &Accs { tok_prog: TOKEN_2022, ..good.clone() }, 500);
    r.refused("stake: Token-2022 as the token program", c.send(&[ix], &[&alice.kp, &alice.pos]), "IncorrectProgramId");
    let ix = stake_ix(c, &Accs { mint: rm, ..good.clone() }, 500);
    let res = c.send(&[ix], &[&alice.kp, &alice.pos]);
    r.check("stake: another mint", res.is_err(), format!("{res:?}"));
    let ix = stake_ix(c, &Accs { user_tok: bob.stake_tok, ..good.clone() }, 500);
    let res = c.send(&[ix], &[&alice.kp, &alice.pos]);
    r.check("stake: from another user's token account", res.is_err(), format!("{res:?}"));
    let ix = stake_ix(c, &Accs { user_tok: f.stake_vault, ..good.clone() }, 500);
    let res = c.send(&[ix], &[&alice.kp, &alice.pos]);
    r.check("stake: the vault as the user's token account (a repeated account)", res.is_err(), format!("{res:?}"));
    // an account that is not 165 bytes long is no token account: here a mint (82 bytes), then one of the program's own
    // records (a farm, 152 bytes), which the token program must never be asked to write
    let ix = stake_ix(c, &Accs { user_tok: sm, ..good.clone() }, 500);
    r.refused("stake: a mint as the user's token account", c.send(&[ix], &[&alice.kp, &alice.pos]), "InvalidAccountData");
    let ix = stake_ix(c, &Accs { user_tok: g.key, ..good.clone() }, 500);
    r.refused("stake: another farm's record as the user's token account", c.send(&[ix], &[&alice.kp, &alice.pos]), "InvalidAccountData");
    let ix = stake_ix(c, &Accs { farm: alice.pos.pubkey(), ..good.clone() }, 500);
    let res = c.send(&[ix], &[&alice.kp, &alice.pos]);
    r.check("stake: the position as the farm (a repeated account)", res.is_err(), format!("{res:?}"));
    let unopened = c.fresh(FARM_SIZE, &c.prog.clone());
    let ix = stake_ix(c, &Accs { farm: unopened.pubkey(), ..good.clone() }, 500);
    r.refused("stake: a farm that was never opened", c.send(&[ix], &[&alice.kp, &alice.pos]), "UninitializedAccount");
    let fake = c.fresh(FARM_SIZE, &SYSTEM);
    let ix = stake_ix(c, &Accs { farm: fake.pubkey(), ..good.clone() }, 500);
    r.refused("stake: a farm of another program", c.send(&[ix], &[&alice.kp, &alice.pos]), "IllegalOwner");
    let fake = c.fresh(POS_SIZE, &SYSTEM);
    let ix = stake_ix(c, &Accs { pos: fake.pubkey(), ..good.clone() }, 500);
    r.refused("stake: a position of another program", c.send(&[ix], &[&alice.kp, &fake]), "IllegalOwner");
    let big = c.fresh(POS_SIZE + 8, &c.prog.clone());
    let ix = stake_ix(c, &Accs { pos: big.pubkey(), ..good.clone() }, 500);
    r.refused("stake: a position account of another size", c.send(&[ix], &[&alice.kp, &big]), "InvalidAccountData");
    let ix = stake_ix(c, &Accs { pos: f.key, pos_signs: false, ..good.clone() }, 500);
    let res = c.send(&[ix], &[&alice.kp]);
    r.check("stake: the farm as the position", res.is_err(), format!("{res:?}"));
    let ix = stake_ix(c, &good, 1_000_001);
    let res = c.send(&[ix], &[&alice.kp, &alice.pos]);
    r.check("stake: more than the user holds", res.is_err(), format!("{res:?}"));
    let mut ix = stake_ix(c, &good, 500);
    ix.data.pop();
    r.refused("stake: 8 bytes of data", c.send(&[ix], &[&alice.kp, &alice.pos]), "InvalidInstructionData");
    r.check("stake: after the refusals nothing has changed",
        chain_farm(c, &f.key) == m && c.data(&alice.pos.pubkey()) == vec![0; POS_SIZE] && c.balance(&f.stake_vault) == 0 && c.balance(&alice.stake_tok) == 1_000_000, String::new());

    // ---- before the start: stakes are taken, nothing accrues
    r.ok("stake: a new position, before the farm starts", stake(c, &f, &alice, 600));
    m.stake(&mut ma, 600, c.slot()).unwrap();
    r.check("stake: the position holds its farm, its owner and the amount",
        c.u64_at(&alice.pos.pubkey(), 0) == POS_MAGIC && c.key_at(&alice.pos.pubkey(), 8) == f.key && c.key_at(&alice.pos.pubkey(), 40) == alice.kp.pubkey()
            && chain_pos(c, &alice.pos.pubkey()) == ma && ma.amount == 600, String::new());
    r.eq("stake: the tokens moved to the stake vault", (c.balance(&f.stake_vault), c.balance(&alice.stake_tok)), (600, 999_400));
    r.eq("stake: the farm's total", chain_farm(c, &f.key), m);
    c.set_slot(1500);
    r.ok("claim: before the start", claim(c, &f, &alice));
    r.eq("claim: before the start pays nothing", (c.balance(&alice.reward_tok), c.u64_at(&f.key, 144), c.u64_at(&f.key, 112)), (0, 0, P.start));

    // ---- an existing position
    let ix = stake_ix(c, &Accs { pos_signs: false, user: bob.kp.pubkey(), user_tok: bob.stake_tok, ..stake_accs(&f, &alice) }, 10);
    r.refused("stake: into another user's position", c.send(&[ix], &[&bob.kp]), &custom(3));
    let ix = stake_ix(c, &Accs { pos_signs: false, farm: g.key, vault: g.stake_vault, auth: g.auth, ..stake_accs(&f, &alice) }, 10);
    r.refused("stake: a position passed with another farm", c.send(&[ix], &[&alice.kp]), &custom(2));
    let ix = stake_ix(c, &Accs { pos_signs: false, user_signs: false, ..stake_accs(&f, &alice) }, 10);
    r.refused("stake: an existing position, the user not signing", c.send(&[ix], &[]), "MissingRequiredSignature");
    // (account 6, the authority, is not used by Stake: any account will do)
    let ix = stake_ix(c, &Accs { pos_signs: false, auth: SYSTEM, ..stake_accs(&f, &alice) }, 400);
    r.ok("stake: more into an existing position, which need not sign", c.send(&[ix], &[&alice.kp]));
    m.stake(&mut ma, 400, c.slot()).unwrap();
    r.eq("stake: amounts add up", (chain_pos(c, &alice.pos.pubkey()), chain_farm(c, &f.key), c.balance(&f.stake_vault)), (ma, m, 1000));

    // ---- rewards: alice alone for 100 slots, then bob joins with three times her stake
    c.set_slot(2100);
    r.ok("stake: a second user", stake(c, &f, &bob, 3000));
    m.stake(&mut mb, 3000, 2100).unwrap();
    r.eq("stake: the schedule is brought up to now", chain_farm(c, &f.key), m);
    c.set_slot(2200);
    let owed = (m.owed(&ma, 2200), m.owed(&mb, 2200));
    r.eq("rewards: alone 100 slots, then a quarter of 100 slots; the other three quarters", owed, (100_000 + 25_000, 75_000));
    r.ok("claim: the first user", claim(c, &f, &alice));
    let paid = m.claim(&mut ma, 2200).unwrap();
    r.eq("claim: pays what is owed, from the reward vault", (c.balance(&alice.reward_tok), c.balance(&f.reward_vault)), (paid, f.budget() - paid));
    r.eq("claim: the records", (chain_farm(c, &f.key), chain_pos(c, &alice.pos.pubkey())), (m, ma));
    r.ok("claim: again at once", claim(c, &f, &alice));
    r.eq("claim: again at once pays nothing more", c.balance(&alice.reward_tok), paid);

    // ---- Claim's refusals
    let good = reward_accs(&f, &bob);
    let ix = claim_ix(c, &Accs { user_signs: false, ..good.clone() });
    r.refused("claim: the user must sign", c.send(&[ix], &[]), "MissingRequiredSignature");
    let ix = claim_ix(c, &Accs { user: alice.kp.pubkey(), user_tok: alice.reward_tok, ..good.clone() });
    r.refused("claim: another user's position", c.send(&[ix], &[&alice.kp]), &custom(3));
    let ix = claim_ix(c, &Accs { vault: f.stake_vault, mint: sm, user_tok: bob.stake_tok, ..good.clone() });
    r.refused("claim: from the stake vault", c.send(&[ix], &[&bob.kp]), &custom(1));
    let ix = claim_ix(c, &Accs { vault: g.reward_vault, ..good.clone() });
    r.refused("claim: from another farm's reward vault", c.send(&[ix], &[&bob.kp]), &custom(1));
    let ix = claim_ix(c, &Accs { farm: g.key, vault: g.reward_vault, auth: g.auth, ..good.clone() });
    r.refused("claim: a position passed with another farm", c.send(&[ix], &[&bob.kp]), &custom(2));
    let ix = claim_ix(c, &Accs { auth: g.auth, ..good.clone() });
    let res = c.send(&[ix], &[&bob.kp]);
    r.check("claim: another farm's authority", res.is_err(), format!("{res:?}"));
    let ix = claim_ix(c, &Accs { auth: bob.kp.pubkey(), ..good.clone() });
    let res = c.send(&[ix], &[&bob.kp]);
    r.check("claim: the user as the authority (a repeated account)", res.is_err(), format!("{res:?}"));
    let ix = claim_ix(c, &Accs { tok_prog: TOKEN_2022, ..good.clone() });
    r.refused("claim: Token-2022 as the token program", c.send(&[ix], &[&bob.kp]), "IncorrectProgramId");
    let ix = claim_ix(c, &Accs { mint: sm, ..good.clone() });
    let res = c.send(&[ix], &[&bob.kp]);
    r.check("claim: another mint", res.is_err(), format!("{res:?}"));
    let empty = c.fresh(POS_SIZE, &c.prog.clone());
    let ix = claim_ix(c, &Accs { pos: empty.pubkey(), ..good.clone() });
    r.refused("claim: a position never staked", c.send(&[ix], &[&bob.kp]), "UninitializedAccount");
    let ix = claim_ix(c, &Accs { user_tok: alice.pos.pubkey(), ..good.clone() });
    r.refused("claim: another user's position as the account to pay", c.send(&[ix], &[&bob.kp]), "InvalidAccountData");
    let mut ix = claim_ix(c, &good);
    ix.data.push(0);
    r.refused("claim: 2 bytes of data", c.send(&[ix], &[&bob.kp]), "InvalidInstructionData");
    r.eq("claim: after the refusals nothing has changed", (chain_farm(c, &f.key), chain_pos(c, &bob.pos.pubkey()), c.balance(&bob.reward_tok)), (m, mb, 0));
    // a claim may be paid to any token account of the reward mint the user names
    let elsewhere = c.token_account(&rm, &alice.kp.pubkey());
    c.set_slot(2300);
    let ix = claim_ix(c, &Accs { user_tok: elsewhere, ..good.clone() });
    r.ok("claim: to another token account the user names", c.send(&[ix], &[&bob.kp]));
    let paid_b = m.claim(&mut mb, 2300).unwrap();
    r.eq("claim: it received what was owed", (c.balance(&elsewhere), paid_b), (150_000, 150_000));

    // ---- Exit
    let good = stake_accs(&f, &alice);
    let ix = exit_ix(c, &Accs { user_signs: false, ..good.clone() });
    r.refused("exit: the user must sign", c.send(&[ix], &[]), "MissingRequiredSignature");
    let ix = exit_ix(c, &Accs { user: bob.kp.pubkey(), user_tok: bob.stake_tok, ..good.clone() });
    r.refused("exit: another user's position", c.send(&[ix], &[&bob.kp]), &custom(3));
    let ix = exit_ix(c, &Accs { vault: f.reward_vault, mint: rm, user_tok: alice.reward_tok, ..good.clone() });
    r.refused("exit: from the reward vault", c.send(&[ix], &[&alice.kp]), &custom(1));
    let ix = exit_ix(c, &Accs { farm: g.key, vault: g.stake_vault, auth: g.auth, ..good.clone() });
    r.refused("exit: a position passed with another farm", c.send(&[ix], &[&alice.kp]), &custom(2));
    let ix = exit_ix(c, &Accs { auth: g.auth, ..good.clone() });
    let res = c.send(&[ix], &[&alice.kp]);
    r.check("exit: another farm's authority", res.is_err(), format!("{res:?}"));
    let ix = exit_ix(c, &Accs { tok_prog: TOKEN_2022, ..good.clone() });
    r.refused("exit: Token-2022 as the token program", c.send(&[ix], &[&alice.kp]), "IncorrectProgramId");
    let ix = exit_ix(c, &Accs { user_tok: bob.pos.pubkey(), ..good.clone() });
    r.refused("exit: another user's position as the account to pay", c.send(&[ix], &[&alice.kp]), "InvalidAccountData");
    let mut ix = exit_ix(c, &good);
    ix.accounts[0] = meta(f.key, false, false);
    r.refused("exit: the farm not writable", c.send(&[ix], &[&alice.kp]), "InvalidAccountData");
    let mut ix = exit_ix(c, &good);
    ix.accounts[1] = meta(alice.pos.pubkey(), false, false);
    r.refused("exit: the position not writable", c.send(&[ix], &[&alice.kp]), "InvalidAccountData");
    c.set_slot(2400);
    let forfeited = m.owed(&ma, 2400);
    r.ok("exit: the whole stake comes back", exit(c, &f, &alice));
    let back = m.exit(&mut ma).unwrap();
    r.eq("exit: amounts", (back, c.balance(&alice.stake_tok), c.balance(&f.stake_vault)), (1000, 1_000_000, 3000));
    r.eq("exit: the records: only the amount and the total changed", (chain_farm(c, &f.key), chain_pos(c, &alice.pos.pubkey())), (m, ma));
    r.check("exit: rewards not claimed before are forfeited", forfeited > 0 && m.owed(&ma, 2400) == 0, format!("{forfeited} forfeited"));
    r.ok("exit: again", exit(c, &f, &alice));
    r.eq("exit: again returns nothing", (c.balance(&alice.stake_tok), chain_farm(c, &f.key)), (1_000_000, m));
    r.ok("claim: after an exit", claim(c, &f, &alice));
    m.claim(&mut ma, 2400).unwrap();
    r.eq("claim: after an exit pays nothing", (c.balance(&alice.reward_tok), chain_pos(c, &alice.pos.pubkey())), (paid, ma));
    // what the one who left forfeits goes to those who stay (bob holds the whole total now)
    c.set_slot(2500);
    let before = c.balance(&bob.reward_tok);
    r.ok("claim: the remaining user", claim(c, &f, &bob));
    let got = m.claim(&mut mb, 2500).unwrap();
    r.check("claim: the remaining user gets the whole of the slots since the farm was last brought up to date (less rounding)",
        c.balance(&bob.reward_tok) - before == got && (199_999..=200_000).contains(&got), format!("{got}"));
    r.ok("stake: again into a position that was exited", stake(c, &f, &alice, 250));
    m.stake(&mut ma, 250, 2500).unwrap();
    r.eq("stake: again: the records", (chain_farm(c, &f.key), chain_pos(c, &alice.pos.pubkey())), (m, ma));

    // ---- Claim then Exit in one transaction: nothing is forfeited
    c.set_slot(2600);
    let (owed, before) = (m.owed(&ma, 2600), c.balance(&alice.reward_tok));
    let ixs = [claim_ix(c, &reward_accs(&f, &alice)), exit_ix(c, &stake_accs(&f, &alice))];
    r.ok("claim + exit in one transaction", c.send(&ixs, &[&alice.kp]));
    m.claim(&mut ma, 2600).unwrap();
    m.exit(&mut ma).unwrap();
    r.check("claim + exit: rewards and stake both paid", owed > 0 && c.balance(&alice.reward_tok) - before == owed && c.balance(&alice.stake_tok) == 1_000_000, String::new());
    r.eq("claim + exit: the records", (chain_farm(c, &f.key), chain_pos(c, &alice.pos.pubkey())), (m, ma));

    // ---- the end of the schedule
    c.set_slot(P.end + 500);
    r.ok("claim: after the end", claim(c, &f, &bob));
    m.claim(&mut mb, P.end + 500).unwrap();
    r.eq("claim: after the end the schedule stops at the end slot", (chain_farm(c, &f.key).last, chain_farm(c, &f.key)), (P.end, m));
    let before = c.balance(&bob.reward_tok);
    c.set_slot(P.end + 5000);
    r.ok("claim: long after the end", claim(c, &f, &bob));
    r.eq("claim: long after the end pays nothing more", c.balance(&bob.reward_tok), before);
    r.check("the farm has paid no more than its budget, and the vault holds the rest",
        m.paid <= f.budget() && c.balance(&f.reward_vault) == f.budget() - m.paid, format!("paid {} of {}", m.paid, f.budget()));
    r.ok("exit: after the end", exit(c, &f, &bob));
    r.eq("exit: after the end the stake vault is empty", (c.balance(&f.stake_vault), c.balance(&bob.stake_tok)), (0, 1_000_000));
    r.ok("stake: after the end", stake(c, &f, &bob, 5));
    r.eq("stake: after the end earns nothing", { c.set_slot(P.end + 9000); claim(c, &f, &bob).unwrap(); c.balance(&bob.reward_tok) }, before);
}

/// Nobody staked while time passes: that part of the budget is released to nobody and stays in the vault.
fn zero_staked(r: &mut Report, c: &mut Chain) {
    c.set_slot(1000);
    let (sm, rm) = (c.mint(6), c.mint(6));
    let f = make_farm(c, &sm, &rm, P);
    let u = make_user(c, &f, 1_000);
    c.set_slot(P.start + 4000);
    stake(c, &f, &u, 1_000).unwrap();
    c.set_slot(P.end + 1);
    claim(c, &f, &u).unwrap();
    r.eq("zero staked: the first staker earns only from when they staked", c.balance(&u.reward_tok), 6000 * P.rate);
    exit(c, &f, &u).unwrap();
    r.eq("zero staked: the 4000 slots with nobody staked stay in the reward vault for ever", c.balance(&f.reward_vault), 4000 * P.rate);
    // a gap in the middle
    c.set_slot(1000);
    let f = make_farm(c, &sm, &rm, P);
    let u = make_user(c, &f, 1_000);
    stake(c, &f, &u, 1_000).unwrap();
    c.set_slot(P.start + 1000);
    claim(c, &f, &u).unwrap();
    exit(c, &f, &u).unwrap();
    c.set_slot(P.start + 3000);
    stake(c, &f, &u, 1_000).unwrap();
    c.set_slot(P.end);
    claim(c, &f, &u).unwrap();
    r.eq("zero staked: a gap of 2000 slots in the middle is not paid", (c.balance(&u.reward_tok), c.balance(&f.reward_vault)), (8000 * P.rate, 2000 * P.rate));
}

/// Rounding is always in the vault's favour, and what a small scale cannot hand out at once is carried, not lost.
fn rounding(r: &mut Report, c: &mut Chain) {
    c.set_slot(1000);
    let (sm, rm) = (c.mint(0), c.mint(0));
    // a budget so large that the scale is 2: acc moves in half reward units per staked unit; 7 units staked
    let p = Params { rate: 90_000_000_000_000_001, start: 2000, end: 2100 };
    let f = make_farm(c, &sm, &rm, p);
    r.eq("rounding: a budget of 9e18 has scale 2", c.u64_at(&f.key, 104), 2);
    let (a, b) = (make_user(c, &f, 10), make_user(c, &f, 10));
    stake(c, &f, &a, 3).unwrap();
    stake(c, &f, &b, 4).unwrap();
    let mut m = MFarm::new(p);
    let (mut ma, mut mb) = (MPos::default(), MPos::default());
    m.stake(&mut ma, 3, 1000).unwrap();
    m.stake(&mut mb, 4, 1000).unwrap();
    let mut worst = 0;
    for s in 2001..=2100 {
        c.set_slot(s);
        claim(c, &f, &a).unwrap();
        m.claim(&mut ma, s).unwrap();
        let released = p.rate * (s - 2000);
        let handed = m.paid + m.owed(&mb, s);
        if handed > released || chain_farm(c, &f.key) != m { r.check("rounding: never more than released", false, format!("slot {s}: {handed} > {released}")); return; }
        worst = worst.max(released - handed);
    }
    claim(c, &f, &b).unwrap();
    m.claim(&mut mb, 2100).unwrap();
    r.check("rounding: with scale 2 and a claim every slot, what is handed out never exceeds what was released",
        m.paid <= p.budget(), format!("paid {} of {}", m.paid, p.budget()));
    // the carry keeps what one step cannot hand out (under total / scale + 1 units); a settlement rounds down by
    // less than a unit, so 101 settlements lose under 101 units
    r.check("rounding: what stays behind is the carry and under a unit a settlement, not a share of the budget",
        worst <= 4 + 101 && p.budget() - m.paid <= 4 + 101, format!("at most {worst} behind; left in the vault: {}", p.budget() - m.paid));
    r.eq("rounding: the vault holds exactly the budget less what was paid", c.balance(&f.reward_vault), p.budget() - m.paid);
    // one unit staked beside a huge stake: the small staker's share rounds down, never up
    let p = Params { rate: 1000, start: 3000, end: 4000 };
    c.set_slot(2500);
    let f = make_farm(c, &sm, &rm, p);
    let (a, b) = (make_user(c, &f, 1), make_user(c, &f, 3_000_000_000_000));
    stake(c, &f, &a, 1).unwrap();
    stake(c, &f, &b, 2_999_999_999_999).unwrap();
    c.set_slot(4000);
    claim(c, &f, &a).unwrap();
    claim(c, &f, &b).unwrap();
    r.check("rounding: a dust staker beside a whale gets nothing rather than too much, the whale no more than the budget",
        c.balance(&a.reward_tok) == 0 && c.balance(&b.reward_tok) <= 1_000_000 && c.balance(&b.reward_tok) >= 999_990,
        format!("dust {}, whale {}", c.balance(&a.reward_tok), c.balance(&b.reward_tok)));
}

/// Exit succeeds whatever the reward state holds: here it is overwritten with values on which every reward
/// computation overflows or fails (no sequence of instructions reaches such a state; the bytes are set directly).
fn exit_despite_rewards(r: &mut Report, c: &mut Chain) {
    c.set_slot(1000);
    let (sm, rm) = (c.mint(6), c.mint(6));
    let cases: [(&str, [(usize, u64); 4], [(usize, u64); 2]); 4] = [
        ("acc and carry at the maximum, a rate that overflows", [(80, u64::MAX), (120, u64::MAX), (128, u64::MAX), (104, 1)], [(80, 0), (88, 0)]),
        ("a scale of 0", [(104, 0), (120, 5), (128, 0), (80, 1)], [(80, 0), (88, 0)]),
        ("a mark above acc", [(120, 0), (128, 0), (80, 1), (104, 1)], [(80, u64::MAX), (88, 0)]),
        ("rewards at the maximum and more earned", [(120, u64::MAX), (128, 0), (80, 0), (104, 1)], [(80, 0), (88, u64::MAX)]),
    ];
    for (what, farm_words, pos_words) in cases {
        let f = make_farm(c, &sm, &rm, P);
        let u = make_user(c, &f, 5_000);
        stake(c, &f, &u, 5_000).unwrap();
        c.set_slot(P.start + 10);
        for (o, v) in farm_words { c.set_u64(&f.key, o, v); }
        for (o, v) in pos_words { c.set_u64(&u.pos.pubkey(), o, v); }
        let claim_fails = claim(c, &f, &u).is_err();
        let stake_fails = stake(c, &f, &u, 0).is_err();
        let res = exit(c, &f, &u);
        r.check(&format!("exit despite the reward state ({what}): Claim and Stake fail, Exit returns the stake"),
            claim_fails && stake_fails && res.is_ok() && c.balance(&u.stake_tok) == 5_000 && c.balance(&f.stake_vault) == 0, format!("{res:?}"));
        c.set_slot(1000);
    }
}

/// Many users in one farm: each is paid what the model says, together no more than the budget.
fn many_users(r: &mut Report, c: &mut Chain) {
    c.set_slot(1000);
    let (sm, rm) = (c.mint(6), c.mint(6));
    let p = Params { rate: 12_345, start: 2000, end: 5000 };
    let f = make_farm(c, &sm, &rm, p);
    let mut m = MFarm::new(p);
    let n = 40;
    let users: Vec<User> = (0..n).map(|_| make_user(c, &f, 1_000_000_000)).collect();
    let mut pos = vec![MPos::default(); n];
    let mut ok = true;
    for (i, u) in users.iter().enumerate() {
        let s = 1900 + 70 * i as u64;
        c.set_slot(s);
        let amount = 1_000 + 7_919 * i as u64 * i as u64;
        ok &= stake(c, &f, u, amount).is_ok();
        m.stake(&mut pos[i], amount, s).unwrap();
    }
    c.set_slot(6000);
    let mut sum = 0;
    for (i, u) in users.iter().enumerate() {
        ok &= claim(c, &f, u).is_ok();
        let due = m.claim(&mut pos[i], 6000).unwrap();
        ok &= c.balance(&u.reward_tok) == due && chain_pos(c, &u.pos.pubkey()) == pos[i];
        sum += due;
    }
    r.check("many users: each is paid what the model says", ok && chain_farm(c, &f.key) == m, String::new());
    // nobody was staked for the first 100 slots of the schedule... (the first stake is at slot 1900, before the start)
    r.check("many users: together within a few units of the budget, never above it",
        sum <= f.budget() && f.budget() - sum <= 2 * n as u64 && c.balance(&f.reward_vault) == f.budget() - sum, format!("{sum} of {}", f.budget()));
    for u in &users { ok &= exit(c, &f, u).is_ok(); }
    r.check("many users: all exit, the stake vault is empty", ok && c.balance(&f.stake_vault) == 0 && chain_farm(c, &f.key).total == 0, String::new());
}

// ---------------------------------------------------------------- a long random run

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

struct RFarm { f: Farm, m: MFarm, users: Vec<User>, pos: Vec<MPos>, given_stake: u64, given_reward: u64 }

fn random_run(r: &mut Report, c: &mut Chain, steps: u64, seed: u64) {
    c.set_slot(1000);
    let mut rng = Rng(0x9E3779B97F4A7C15 ^ seed.wrapping_mul(0xD1B54A32D192ED03));
    let (x, y) = (c.mint(6), c.mint(9));
    // three farms: two mints; one mint for stake and rewards, with a budget so large that its scale is 3; a short
    // schedule that ends in the middle of the run
    let specs = [
        (x, y, Params { rate: 1_000_003, start: 1_200, end: 1_200 + steps * 3 }),
        (x, x, Params { rate: u64::MAX / 3 / (steps * 2), start: 1_100, end: 1_100 + steps * 2 }),
        (y, x, Params { rate: 50_000, start: 1_500, end: 1_500 + steps / 2 }),
    ];
    let mut farms: Vec<RFarm> = vec![];
    for (sm, rm, p) in specs {
        let f = make_farm(c, &sm, &rm, p);
        let users: Vec<User> = (0..5).map(|_| make_user(c, &f, 1 << 40)).collect();
        farms.push(RFarm { m: MFarm::new(p), pos: vec![MPos::default(); users.len()], f, users, given_stake: 0, given_reward: 0 });
    }
    let donor = c.wallet();
    let donor_x = c.token_account(&x, &donor.pubkey());
    let donor_y = c.token_account(&y, &donor.pubkey());
    c.mint_to(&x, &donor_x, 1 << 50);
    c.mint_to(&y, &donor_y, 1 << 50);
    let (mut done, mut refused, mut bad) = ([0u64; 6], 0u64, String::new());
    for step in 0..steps {
        let fi = rng.below(farms.len() as u64) as usize;
        let ui = rng.below(5) as usize;
        let now = c.slot();
        let rf = &mut farms[fi];
        let op = rng.below(100);
        if op < 35 {
            // stake: mostly small amounts, sometimes nothing, sometimes a great deal
            let amount = match rng.below(10) { 0 => 0, 1 => rng.below(1 << 36), _ => 1 + rng.below(50_000) };
            let res = stake(c, &rf.f, &rf.users[ui], amount);
            let want = rf.m.stake(&mut rf.pos[ui], amount, now);
            if res.is_ok() != want.is_some() { bad = format!("step {step}: stake {amount}: chain {res:?}, model {want:?}"); break; }
            done[0] += 1;
        } else if op < 60 {
            let before = c.balance(&rf.users[ui].reward_tok);
            let was = c.u64_at(&rf.users[ui].pos.pubkey(), 0) != 0;
            let res = claim(c, &rf.f, &rf.users[ui]);
            if !was {
                if res.is_ok() { bad = format!("step {step}: a claim on a position never staked went through"); break; }
                refused += 1;
            } else {
                let want = rf.m.claim(&mut rf.pos[ui], now);
                if res.is_err() || want.is_none() { bad = format!("step {step}: claim: chain {res:?}, model {want:?}"); break; }
                if c.balance(&rf.users[ui].reward_tok) - before != want.unwrap() { bad = format!("step {step}: claim paid {} not {}", c.balance(&rf.users[ui].reward_tok) - before, want.unwrap()); break; }
                done[1] += 1;
            }
        } else if op < 75 {
            let before = c.balance(&rf.users[ui].stake_tok);
            let was = c.u64_at(&rf.users[ui].pos.pubkey(), 0) != 0;
            let res = exit(c, &rf.f, &rf.users[ui]);
            if !was {
                if res.is_ok() { bad = format!("step {step}: an exit on a position never staked went through"); break; }
                refused += 1;
            } else {
                let want = rf.m.exit(&mut rf.pos[ui]);
                if res.is_err() || want.is_none() { bad = format!("step {step}: exit: chain {res:?}, model {want:?}"); break; }
                if c.balance(&rf.users[ui].stake_tok) - before != want.unwrap() { bad = format!("step {step}: exit returned the wrong amount"); break; }
                done[2] += 1;
            }
        } else if op < 80 {
            // anybody may send tokens to a vault: they stay there
            let amount = 1 + rng.below(1_000);
            let (vault, mint, to_stake) = if rng.below(2) == 0 { (rf.f.stake_vault, rf.f.stake_mint, true) } else { (rf.f.reward_vault, rf.f.reward_mint, false) };
            let (from, dec) = if mint == x { (donor_x, 6) } else { (donor_y, 9) };
            let mut d = vec![12u8];
            d.extend_from_slice(&amount.to_le_bytes());
            d.push(dec);
            let ix = Instruction { program_id: TOKEN, accounts: vec![meta(from, false, true), meta(mint, false, false), meta(vault, false, true), meta(donor.pubkey(), true, false)], data: d };
            c.send(&[ix], &[&donor]).expect("a gift to a vault");
            if to_stake { rf.given_stake += amount } else { rf.given_reward += amount }
            done[3] += 1;
        } else if op < 90 {
            // an attack: another user's position, or another farm's vault; it must be refused and change nothing
            let other = (ui + 1) % 5;
            let (victim, thief) = (&rf.users[ui], &rf.users[other]);
            let a = Accs { user: thief.kp.pubkey(), user_tok: thief.stake_tok, ..stake_accs(&rf.f, victim) };
            let ix = match rng.below(3) {
                0 => exit_ix(c, &a),
                1 => claim_ix(c, &Accs { user_tok: thief.reward_tok, vault: rf.f.reward_vault, mint: rf.f.reward_mint, ..a }),
                _ => exit_ix(c, &Accs { vault: rf.f.reward_vault, mint: rf.f.reward_mint, user_tok: thief.reward_tok, ..stake_accs(&rf.f, thief) }),
            };
            let kp = Keypair::try_from(&thief.kp.to_bytes()[..]).unwrap();
            if c.send(&[ix], &[&kp]).is_ok() { bad = format!("step {step}: an attack went through"); break; }
            refused += 1;
            done[4] += 1;
        } else {
            c.set_slot(now + rng.below(40));
            done[5] += 1;
        }
        // after every step: the chain's records are the model's, and the vaults cover what is owed
        let now = c.slot();
        for (k, rf) in farms.iter().enumerate() {
            let m = chain_farm(c, &rf.f.key);
            if m != rf.m { bad = format!("step {step}: farm {k}: chain {m:?}, model {:?}", rf.m); break; }
            let (mut staked, mut owed) = (0u128, 0u128);
            for (u, mp) in rf.users.iter().zip(&rf.pos) {
                if c.u64_at(&u.pos.pubkey(), 0) != 0 && chain_pos(c, &u.pos.pubkey()) != *mp { bad = format!("step {step}: farm {k}: a position differs from the model"); }
                staked += mp.amount as u128;
                owed += rf.m.owed(mp, now) as u128;
            }
            let (sv, rv) = (c.balance(&rf.f.stake_vault) as u128, c.balance(&rf.f.reward_vault) as u128);
            if staked != rf.m.total as u128 || sv != staked + rf.given_stake as u128 { bad = format!("step {step}: farm {k}: stake vault {sv}, positions {staked}, total {}", rf.m.total); }
            if rv != (rf.m.budget() - rf.m.paid + rf.given_reward) as u128 || owed > (rf.m.budget() - rf.m.paid) as u128 { bad = format!("step {step}: farm {k}: reward vault {rv}, owed {owed}, paid {} of {}", rf.m.paid, rf.m.budget()); }
            if rf.m.paid > rf.m.budget() { bad = format!("step {step}: farm {k}: paid {} over the budget {}", rf.m.paid, rf.m.budget()); }
        }
        if !bad.is_empty() { break; }
    }
    r.check(&format!("random run: {steps} steps (seed {seed}): {} stakes, {} claims, {} exits, {} gifts, {} attacks refused ({refused} refusals in all), {} moves of the clock",
        done[0], done[1], done[2], done[3], done[4], done[5]), bad.is_empty(), bad);
    // at the end, past every schedule: everybody claims and exits; the vaults keep exactly what belongs to nobody
    let last = farms.iter().map(|rf| rf.m.end).max().unwrap() + 1;
    c.set_slot(last.max(c.slot()));
    let mut ok = true;
    for rf in farms.iter_mut() {
        for (u, mp) in rf.users.iter().zip(rf.pos.iter_mut()) {
            if c.u64_at(&u.pos.pubkey(), 0) == 0 { continue; }
            ok &= claim(c, &rf.f, u).is_ok() && exit(c, &rf.f, u).is_ok();
            rf.m.claim(mp, last).unwrap();
            rf.m.exit(mp).unwrap();
        }
        ok &= chain_farm(c, &rf.f.key) == rf.m && rf.m.total == 0 && rf.m.paid <= rf.m.budget();
        ok &= c.balance(&rf.f.stake_vault) == rf.given_stake && c.balance(&rf.f.reward_vault) == rf.m.budget() - rf.m.paid + rf.given_reward;
        println!("      farm: budget {}, paid {}, left for ever {} (+ {} given), gifts in the stake vault {}", rf.m.budget(), rf.m.paid, rf.m.budget() - rf.m.paid, rf.given_reward, rf.given_stake);
    }
    r.check("random run: at the end everybody claims and exits; each stake vault holds only what was given to it, each reward vault its budget less what was paid", ok, String::new());
}

fn main() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let so = std::fs::read(root.join("build/lean_farms.so")).unwrap_or_else(|e| panic!("build/lean_farms.so: {e} (run make first)"));
    assert_eq!(u32::from_le_bytes(so[48..52].try_into().unwrap()), 3, "not sBPF v3");
    println!("lean_farms.so {} bytes\n", so.len());
    let mut r = Report { passed: 0, failed: 0 };
    let mut c = Chain::new(&so);
    open_tests(&mut r, &mut c);
    flow_tests(&mut r, &mut c);
    zero_staked(&mut r, &mut c);
    rounding(&mut r, &mut c);
    exit_despite_rewards(&mut r, &mut c);
    many_users(&mut r, &mut c);
    redteam(&mut r, &mut c);
    let steps = std::env::var("STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(6000);
    let seed = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    random_run(&mut r, &mut c, steps, seed);
    println!("\n{} passed, {} failed", r.passed, r.failed);
    std::process::exit(if r.failed == 0 { 0 } else { 1 });
}

// ================================================================ RED TEAM
// Independent adversarial tests: attempts to steal principal, over-claim, or lock funds,
// against build/lean_farms.so in LiteSVM with the real SPL Token program.

/// SPL Token Approve (tag 4): set `delegate` on `source`, authorised by `owner` (must sign).
fn spl_approve(source: Address, delegate: Address, owner: Address, amount: u64) -> Instruction {
    let mut d = vec![4u8];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: TOKEN, accounts: vec![meta(source, false, true), meta(delegate, false, false), meta(owner, true, false)], data: d }
}
/// SPL Token Transfer (tag 3): move `amount` from `source` to `dest` on `authority` (a delegate here).
fn spl_transfer(source: Address, dest: Address, authority: Address, amount: u64) -> Instruction {
    let mut d = vec![3u8];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: TOKEN, accounts: vec![meta(source, false, true), meta(dest, false, true), meta(authority, true, false)], data: d }
}

fn redteam(r: &mut Report, c: &mut Chain) {
    println!("\n==== RED TEAM ====");
    let now = 2_000u64;
    c.set_slot(now);
    let sm = c.mint(6);
    let rm = c.mint(6);

    // A funded farm with a real staker, Alice (1_000 staked).
    let f = make_farm(c, &sm, &rm, P);
    let alice = make_user(c, &f, 5_000);
    stake(c, &f, &alice, 1_000).expect("alice stakes");
    let vault0 = c.balance(&f.stake_vault);
    r.eq("redteam: stake vault holds alice's 1000", vault0, 1_000);

    // 1) Owner substitution: Mallory tries to Exit Alice's position into Mallory's account.
    let mallory = make_user(c, &f, 0);
    let steal = Accs { pos: alice.pos.pubkey(), user: mallory.kp.pubkey(), user_tok: mallory.stake_tok, ..stake_accs(&f, &mallory) };
    let res = c.send(&[exit_ix(c, &steal)], &[&mallory.kp]);
    r.check("redteam: Mallory cannot Exit Alice's position (wrong owner)",
        res.is_err() && c.balance(&f.stake_vault) == vault0 && c.balance(&mallory.stake_tok) == 0, format!("{res:?}"));

    // 2) Claim pointed at the STAKE vault to pull principal as 'reward'.
    let mut a = reward_accs(&f, &alice);
    a.vault = f.stake_vault;        // lie: pass the stake vault where the reward vault goes
    let res = c.send(&[claim_ix(c, &a)], &[&alice.kp]);
    r.check("redteam: Claim with the stake vault as reward vault is refused (wrong vault)",
        res.is_err() && c.balance(&f.stake_vault) == vault0, format!("{res:?}"));

    // 3) Cross-farm position: a second farm, same mints; use Alice's farm-1 position on farm 2.
    let f2 = make_farm(c, &sm, &rm, P);
    let bob = make_user(c, &f2, 2_000);
    stake(c, &f2, &bob, 2_000).expect("bob stakes farm2");
    let v2 = c.balance(&f2.stake_vault);
    let cross = Accs { pos: alice.pos.pubkey(), ..stake_accs(&f2, &alice) }; // alice's farm-1 pos on farm 2
    let res = c.send(&[exit_ix(c, &cross)], &[&alice.kp]);
    r.check("redteam: a farm-1 position cannot Exit against farm 2 (wrong farm)",
        res.is_err() && c.balance(&f2.stake_vault) == v2, format!("{res:?}"));

    // 4) Double Exit: the second Exit must move 0 and must not over-drain the vault.
    let before = c.balance(&f.stake_vault);
    let a_tok0 = c.balance(&alice.stake_tok);
    exit(c, &f, &alice).expect("alice exits once");
    let after1 = c.balance(&f.stake_vault);
    r.eq("redteam: first Exit returns alice's 1000", (after1, c.balance(&alice.stake_tok)), (before - 1_000, a_tok0 + 1_000));
    let res = exit(c, &f, &alice);
    r.check("redteam: a second Exit moves nothing (stake already 0)",
        res.is_ok() && c.balance(&f.stake_vault) == after1 && c.u64_at(&alice.pos.pubkey(), 72) == 0, format!("{res:?}"));

    // 5) Env.held: nobody but the program's PDA can set a delegate on a vault after Open.
    //    Mallory tries Approve on farm2's stake vault, lying that she is its owner.
    let res = c.send(&[spl_approve(f2.stake_vault, mallory.kp.pubkey(), mallory.kp.pubkey(), u64::MAX)], &[&mallory.kp]);
    let deleg_opt = c.u64_at(&f2.stake_vault, 72); // COption<delegate> tag at 72 stays 0
    r.check("redteam: an outsider cannot Approve a delegate on a PDA-owned vault",
        res.is_err() && deleg_opt == 0, format!("{res:?} delegate-tag={deleg_opt}"));
    // and even if a delegate existed, draining the vault needs that delegate to sign; none does.
    let res = c.send(&[spl_transfer(f2.stake_vault, mallory.stake_tok, mallory.kp.pubkey(), v2)], &[&mallory.kp]);
    r.check("redteam: an outsider cannot Transfer out of a PDA-owned vault",
        res.is_err() && c.balance(&f2.stake_vault) == v2, format!("{res:?}"));

    // 6) More than 8 accounts: an extra attacker account appended to Exit must be inert.
    let cp = make_user(c, &f2, 0);
    let mut ix = exit_ix(c, &stake_accs(&f2, &bob));
    ix.accounts.push(meta(cp.stake_tok, false, true)); // 9th account
    let res = c.send(&[ix], &[&bob.kp]);
    r.check("redteam: a 9th account on Exit changes nothing (bob still gets exactly his stake)",
        res.is_ok() && c.balance(&cp.stake_tok) == 0 && c.u64_at(&bob.pos.pubkey(), 72) == 0, format!("{res:?}"));

    // 7) Forged farm: a program-owned account with the farm magic written directly (never Open'd),
    //    pointed at a reward vault the attacker set up under the matching PDA. Claim must only ever
    //    move that attacker's own tokens, never another farm's vault.
    let forged = c.fresh(FARM_SIZE, &c.prog.clone());
    let (fauth, fbump) = authority(c, &forged.pubkey());
    let fvault = c.token_account(&rm, &fauth);     // a reward vault under the forged farm's PDA
    c.mint_to(&rm, &fvault, 10_000);               // the attacker's own tokens
    // lay out a plausible farm record: magic, bump, vaults, a schedule that owes a lot now
    c.set_u64(&forged.pubkey(), 0, FARM_MAGIC);
    c.set_bytes(&forged.pubkey(), 8, &[fbump]);
    c.set_bytes(&forged.pubkey(), 16, f2.stake_vault.as_ref()); // claim stake-vault pointer = another farm's vault!
    c.set_bytes(&forged.pubkey(), 48, fvault.as_ref());
    for (o, v) in [(80u64, 1u64), (88, 0u64), (96, 1_000_000u64), (104, 1u64), (112, 0u64), (120, u64::MAX), (128, 0u64), (136, 0u64), (144, 0u64)] {
        c.set_u64(&forged.pubkey(), o as usize, v);
    }
    // the attacker opens a position on the forged farm and claims; the reward vault is the attacker's own.
    let v2_before = c.balance(&f2.stake_vault);
    let ff = Farm { key: forged.pubkey(), auth: fauth, bump: fbump, stake_mint: sm, reward_mint: rm, stake_vault: f2.stake_vault, reward_vault: fvault, p: P };
    let m2 = make_user(c, &ff, 0);
    // claim against the forged farm: vault must equal the farm's recorded reward vault (fvault), not f2's.
    let res = claim(c, &ff, &m2);
    r.check("redteam: a forged farm's Claim cannot touch another farm's vault",
        c.balance(&f2.stake_vault) == v2_before, format!("f2 vault stayed; claim={res:?}"));
}
