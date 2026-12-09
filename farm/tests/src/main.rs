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

mod rt2;
mod rt2b;

const TOKEN: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN_2022: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const SYSTEM: Address = address!("11111111111111111111111111111111");
const ATA: Address = address!("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
/// The two real mints the farm is meant for, as fetched from mainnet (tests/fixtures/).
const LEAN: Address = address!("B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111");
const LSOL: Address = address!("LSoLDHpfdqaM4DSe76EX5Yj72ZT14UgLQFb7964QCib");
const SOL: u64 = 1_000_000_000;
const FARM_SIZE: usize = 152;
const POS_SIZE: usize = 104;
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
        // FEATURES=all enables every feature gate; FEATURES=legacy is mainnet's set with the old SPL Token (3.5.0)
        let mut svm = match std::env::var("FEATURES").as_deref() {
            Ok("all") => rt2::svm_with(agave_feature_set::FeatureSet::all_enabled()),
            Ok("legacy") => { let mut fs = LiteSVM::mainnet_feature_set(); fs.deactivate(&agave_feature_set::replace_spl_token_with_p_token::id()); rt2::svm_with(fs) }
            _ => LiteSVM::new(),
        };
        // MAINNET_ELF=dir replaces LiteSVM's bundled token programs with the ones read from mainnet
        // (tests/fixtures/mainnet/token2022.so and ptoken.so)
        if let Ok(dir) = std::env::var("MAINNET_ELF") {
            for (id, file) in [(TOKEN_2022, "token2022.so"), (TOKEN, "ptoken.so")] {
                let elf = std::fs::read(std::path::Path::new(&dir).join(file)).expect("mainnet elf");
                svm.add_program(id, &elf).expect("mainnet token program does not load");
            }
        }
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
    /// The token program a mint belongs to.
    fn prog_of(&self, mint: &Address) -> Address { self.account(mint).owner }
    fn token_account(&mut self, mint: &Address, owner: &Address) -> Address { let p = self.prog_of(mint); self.token_account_of(&p, mint, owner) }
    /// The associated token account of `owner` for `mint`, made by the real ATA program: under Token-2022 it has
    /// the immutable-owner extension (170 bytes).
    fn ata(&mut self, mint: &Address, owner: &Address) -> Address {
        let prog = self.prog_of(mint);
        let (a, _) = Address::find_program_address(&[owner.as_ref(), prog.as_ref(), mint.as_ref()], &ATA);
        let ix = Instruction { program_id: ATA, accounts: vec![meta(self.payer.pubkey(), true, true), meta(a, false, true), meta(*owner, false, false),
            meta(*mint, false, false), meta(SYSTEM, false, false), meta(prog, false, false)], data: vec![0] };
        self.send(&[ix], &[]).expect("the associated token account is not made");
        a
    }
    fn ata_try(&mut self, mint: &Address, owner: &Address) -> Result<Address, String> {
        let prog = self.prog_of(mint);
        let (a, _) = Address::find_program_address(&[owner.as_ref(), prog.as_ref(), mint.as_ref()], &ATA);
        let ix = Instruction { program_id: ATA, accounts: vec![meta(self.payer.pubkey(), true, true), meta(a, false, true), meta(*owner, false, false),
            meta(*mint, false, false), meta(SYSTEM, false, false), meta(prog, false, false)], data: vec![1] };
        self.send(&[ix], &[]).map(|_| a)
    }
    /// Put `amount` in a token account directly (for mints nobody can mint, like the real ones).
    fn give(&mut self, tok: &Address, amount: u64) { self.set_u64(tok, 64, amount) }
    /// A Token-2022 mint made by the real program with the extensions `inits` (each the data of the instruction
    /// that initializes one, sent to the mint before InitializeMint2), in an account of exactly `166 + tlv` bytes.
    fn mint_ext(&mut self, tlv: usize, inits: &[Vec<u8>]) -> Result<Address, String> {
        let mint = Address::new_unique();
        self.svm.set_account(mint, Account { lamports: SOL, data: vec![0; 166 + tlv], owner: TOKEN_2022, ..Default::default() }).unwrap();
        let mut ixs: Vec<Instruction> = inits.iter().map(|d| Instruction { program_id: TOKEN_2022, accounts: vec![meta(mint, false, true)], data: d.clone() }).collect();
        let mut d = vec![20u8, 6];
        d.extend_from_slice(self.payer.pubkey().as_ref());
        d.push(1);   // with a freeze authority (a default state of frozen needs one)
        d.extend_from_slice(self.payer.pubkey().as_ref());
        ixs.push(Instruction { program_id: TOKEN_2022, accounts: vec![meta(mint, false, true)], data: d });
        self.send(&ixs, &[]).map(|_| mint)
    }
    /// The extension types an account's data lists from byte 166, as Token-2022 reads them.
    fn exts(&self, a: &Address) -> Vec<u16> {
        let d = self.data(a);
        let (mut o, mut v) = (166, vec![]);
        while o + 4 <= d.len() {
            let t = u16::from_le_bytes([d[o], d[o + 1]]);
            if t == 0 { break; }
            v.push(t);
            o += 4 + u16::from_le_bytes([d[o + 2], d[o + 3]]) as usize;
        }
        v
    }
    /// An account with the data given, owned by `owner`.
    fn put(&mut self, data: Vec<u8>, owner: &Address) -> Address {
        let a = Address::new_unique();
        self.svm.set_account(a, Account { lamports: SOL, data, owner: *owner, ..Default::default() }).unwrap();
        a
    }
    fn mint_to_of(&mut self, prog: &Address, mint: &Address, to: &Address, amount: u64) {
        let mut d = vec![7u8];
        d.extend_from_slice(&amount.to_le_bytes());
        let ix = Instruction { program_id: *prog, accounts: vec![meta(*mint, false, true), meta(*to, false, true), meta(self.payer.pubkey(), true, false)], data: d };
        self.send(&[ix], &[]).expect("tokens are not minted");
    }
    fn mint_to(&mut self, mint: &Address, to: &Address, amount: u64) {
        // a mint without a mint authority (the real ones here): the balance is written directly
        if self.data(mint)[0] == 0 || self.key_at(mint, 4) != self.payer.pubkey() { let b = self.balance(to); return self.give(to, b + amount); }
        let p = self.prog_of(mint);
        self.mint_to_of(&p, mint, to, amount)
    }
}

// ---------------------------------------------------------------- the farm's instructions

#[derive(Clone, Copy)]
struct Params { rate: u64, start: u64, end: u64 }
impl Params {
    fn budget(&self) -> u64 { self.rate * (self.end - self.start) }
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

struct Farm { key: Address, auth: Address, bump: u8, stake_mint: Address, reward_mint: Address, stake_vault: Address, reward_vault: Address, p: Params, stake_prog: Address, reward_prog: Address }

impl Farm {
    fn budget(&self) -> u64 { self.p.rate * (self.p.end - self.p.start) }
}

fn authority(c: &Chain, farm: &Address) -> (Address, u8) { Address::find_program_address(&[b"farm", farm.as_ref()], &c.prog) }

/// The pieces of an Open, so that a test can spoil one before sending.
struct Opening { farm: Keypair, funder: Keypair, funder_tok: Address, auth: Address, bump: u8, stake_mint: Address, reward_mint: Address, stake_vault: Address, reward_vault: Address, p: Params, stake_prog: Address, reward_prog: Address }

fn prepare(c: &mut Chain, stake_mint: &Address, reward_mint: &Address, p: Params) -> Opening {
    let farm = c.fresh(FARM_SIZE, &c.prog.clone());
    let (auth, bump) = authority(c, &farm.pubkey());
    let stake_vault = c.token_account(stake_mint, &auth);
    let reward_vault = c.token_account(reward_mint, &auth);
    let funder = c.wallet();
    let funder_tok = c.token_account(reward_mint, &funder.pubkey());
    c.mint_to(reward_mint, &funder_tok, p.rate.saturating_mul(p.end.saturating_sub(p.start)));
    Opening { farm, funder, funder_tok, auth, bump, stake_mint: *stake_mint, reward_mint: *reward_mint, stake_vault, reward_vault, p, stake_prog: c.prog_of(stake_mint), reward_prog: c.prog_of(reward_mint) }
}
impl Opening {
    fn ix(&self, c: &Chain) -> Instruction {
        open_ix(c, &self.farm.pubkey(), &self.funder.pubkey(), &self.funder_tok, &self.reward_vault, &self.reward_mint, &self.auth, &self.reward_prog, &self.stake_vault, self.bump, self.p)
    }
    fn send(&self, c: &mut Chain) -> Result<(), String> { let ix = self.ix(c); c.send(&[ix], &[&self.farm, &self.funder]) }
    fn farm(&self) -> Farm {
        Farm { key: self.farm.pubkey(), auth: self.auth, bump: self.bump, stake_mint: self.stake_mint, reward_mint: self.reward_mint, stake_vault: self.stake_vault, reward_vault: self.reward_vault, p: self.p, stake_prog: self.stake_prog, reward_prog: self.reward_prog }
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
    Accs { farm: f.key, pos: u.pos.pubkey(), user: u.kp.pubkey(), user_tok: u.stake_tok, vault: f.stake_vault, mint: f.stake_mint, auth: f.auth, tok_prog: f.stake_prog, pos_signs: false, user_signs: true }
}
fn reward_accs(f: &Farm, u: &User) -> Accs {
    Accs { user_tok: u.reward_tok, vault: f.reward_vault, mint: f.reward_mint, tok_prog: f.reward_prog, ..stake_accs(f, u) }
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

/// The accumulator's fixed point: `acc` and a position's `mark` are (fraction in units of 1/S, whole units).
const S: u64 = u64::MAX;
type Acc = (u64, u64);

#[derive(Clone, Copy, PartialEq, Debug)]
struct MFarm { rate: u64, start: u64, end: u64, last: u64, acc: Acc, total: u64, paid: u64 }
#[derive(Clone, Copy, PartialEq, Debug, Default)]
struct MPos { amount: u64, mark: Acc, rewards: u64 }

impl MFarm {
    fn new(p: Params) -> MFarm { MFarm { rate: p.rate, start: p.start, end: p.end, last: p.start, acc: (0, 0), total: 0, paid: 0 } }
    fn budget(&self) -> u64 { self.rate * (self.end - self.start) }
    /// `last` and `acc` at slot `now`; None where the program fails.
    fn accrue(&self, now: u64) -> Option<(u64, Acc)> {
        let t = now.min(self.end);
        if t <= self.last { return Some((self.last, self.acc)); }
        if self.total == 0 { return Some((t, self.acc)); }
        let r = self.rate.checked_mul(t - self.last)?;
        let f = u64::try_from((r % self.total) as u128 * S as u128 / self.total as u128).ok()?;
        let w = self.acc.1.checked_add(r / self.total)?;
        if f >= S - self.acc.0 { Some((t, (f - (S - self.acc.0), w.checked_add(1)?))) } else { Some((t, (self.acc.0 + f, w))) }
    }
    fn settle(&self, p: &MPos, acc: Acc) -> Option<u64> {
        let d = acc.1.checked_sub(p.mark.1)?;
        let (d, df) = if acc.0 >= p.mark.0 { (d, acc.0 - p.mark.0) } else { (d.checked_sub(1)?, S - (p.mark.0 - acc.0)) };
        let whole = p.amount.checked_mul(d)?;
        let frac = u64::try_from(p.amount as u128 * df as u128 / S as u128).ok()?;
        p.rewards.checked_add(whole.checked_add(frac)?)
    }
    fn stake(&mut self, p: &mut MPos, amount: u64, now: u64) -> Option<()> {
        let (last, acc) = self.accrue(now)?;
        let rewards = self.settle(p, acc)?;
        let a = p.amount.checked_add(amount)?;
        let total = self.total.checked_add(amount)?;
        (self.last, self.acc, self.total) = (last, acc, total);
        *p = MPos { amount: a, mark: acc, rewards };
        Some(())
    }
    /// What a Claim pays.
    fn claim(&mut self, p: &mut MPos, now: u64) -> Option<u64> {
        let (last, acc) = self.accrue(now)?;
        let due = self.settle(p, acc)?;
        let paid = self.paid.checked_add(due)?;
        (self.last, self.acc, self.paid) = (last, acc, paid);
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
        let (_, acc) = self.accrue(now).expect("the model's schedule overflows");
        self.settle(p, acc).expect("the model's settlement overflows")
    }
}

fn chain_farm(c: &Chain, f: &Address) -> MFarm {
    MFarm { rate: c.u64_at(f, 80), start: c.u64_at(f, 88), end: c.u64_at(f, 96), last: c.u64_at(f, 112),
        acc: (c.u64_at(f, 120), c.u64_at(f, 128)), total: c.u64_at(f, 136), paid: c.u64_at(f, 144) }
}
fn chain_pos(c: &Chain, p: &Address) -> MPos { MPos { amount: c.u64_at(p, 72), mark: (c.u64_at(p, 80), c.u64_at(p, 88)), rewards: c.u64_at(p, 96) } }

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

    // the token program: the other of the two (it does not own these accounts), and one that is neither
    let mut ix = o.ix(c);
    ix.accounts[6] = meta(TOKEN_2022, false, false);
    let res = c.send(&[ix], &[&o.farm, &o.funder]);
    r.check("open: Token-2022 as the program of SPL Token accounts", res.is_err(), format!("{res:?}"));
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
        let ix = open_ix(c, &o.farm.pubkey(), &o.funder.pubkey(), &o.funder_tok, &o.reward_vault, &o.reward_mint, &o.auth, &o.reward_prog, &o.stake_vault, o.bump, p);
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
    let ix = open_ix(c, &o.farm.pubkey(), &o.funder.pubkey(), &o.funder_tok, &o.reward_vault, &o.reward_mint, &o.auth, &o.reward_prog, &o.stake_vault, o.bump, p);
    r.ok("open: starting at the current slot", c.send(&[ix], &[&o.farm, &o.funder]));
    r.eq("open: the word at 104 is not used, the reward vault holds the budget", (c.u64_at(&o.farm.pubkey(), 104), c.balance(&o.reward_vault)), (0, p.budget()));
    // the largest budget there is
    let p = Params { rate: u64::MAX / 10, start: now, end: now + 10 };
    let big = c.mint(0);
    let o = prepare(c, &sm, &big, p);
    r.ok("open: the largest budget 64 bits hold", o.send(c));
    r.eq("open: its reward vault holds it", c.balance(&o.reward_vault), p.budget());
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
    let res = c.send(&[ix], &[&alice.kp, &alice.pos]);
    r.check("stake: Token-2022 as the program of SPL Token accounts", res.is_err(), format!("{res:?}"));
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
    let res = c.send(&[ix], &[&bob.kp]);
    r.check("claim: Token-2022 as the program of SPL Token accounts", res.is_err(), format!("{res:?}"));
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
    let res = c.send(&[ix], &[&alice.kp]);
    r.check("exit: Token-2022 as the program of SPL Token accounts", res.is_err(), format!("{res:?}"));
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

/// Rounding is always in the vault's favour, and under one reward unit a settlement, whatever the budget.
fn rounding(r: &mut Report, c: &mut Chain) {
    c.set_slot(1000);
    let (sm, rm) = (c.mint(0), c.mint(0));
    // a budget of 9e18 (the old 64-bit accumulator moved in half reward units per staked unit here); 7 units staked
    let p = Params { rate: 90_000_000_000_000_001, start: 2000, end: 2100 };
    let f = make_farm(c, &sm, &rm, p);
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
    r.check("rounding: with a budget of 9e18 and a claim every slot, what is handed out never exceeds what was released",
        m.paid <= p.budget(), format!("paid {} of {}", m.paid, p.budget()));
    // a settlement rounds down by less than a unit and an update of the schedule by less than a unit a position,
    // so 101 settlements lose under 202 units
    r.check("rounding: what stays behind is under two units a settlement, not a share of the budget",
        worst <= 202 && p.budget() - m.paid <= 202, format!("at most {worst} behind; left in the vault: {}", p.budget() - m.paid));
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
        ("a rate that overflows", [(80, u64::MAX), (120, 0), (128, 0), (104, 0)], [(80, 0), (88, 0)]),
        ("acc at the maximum", [(120, u64::MAX), (128, u64::MAX), (104, 0), (104, 0)], [(80, 0), (88, 0)]),
        ("a mark above acc", [(120, 0), (128, 0), (104, 0), (104, 0)], [(80, 0), (88, u64::MAX)]),
        ("rewards at the maximum and more earned", [(120, 0), (128, 0), (104, 0), (104, 0)], [(80, 0), (96, u64::MAX)]),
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
    // a Token-2022 mint with a metadata pointer, made by the real program
    let z = c.mint_ext(68, &[ext_init(39, &[c.payer.pubkey().as_ref(), &[0u8; 32]])]).expect("a Token-2022 mint with a metadata pointer");
    // four farms: two mints; one mint for stake and rewards, with a budget so large that its scale is 3; a short
    // schedule that ends in the middle of the run; and a mixed one: an SPL Token stake, a Token-2022 reward
    let specs = [
        (x, z, Params { rate: 777_777, start: 1_300, end: 1_300 + steps * 2 }),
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
    let donors: Vec<(Address, Address, u8)> = [x, y, z].iter().map(|m| {
        let a = c.token_account(m, &donor.pubkey());
        c.mint_to(m, &a, 1 << 50);
        (*m, a, c.data(m)[44])
    }).collect();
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
            let (_, from, dec) = *donors.iter().find(|d| d.0 == mint).unwrap();
            let mut d = vec![12u8];
            d.extend_from_slice(&amount.to_le_bytes());
            d.push(dec);
            let ix = Instruction { program_id: c.prog_of(&mint), accounts: vec![meta(from, false, true), meta(mint, false, false), meta(vault, false, true), meta(donor.pubkey(), true, false)], data: d };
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
    if std::env::var("MAINNET_ELF").is_ok() { println!("token programs: mainnet's own builds\n"); }
    let mut c = Chain::new(&so);
    open_tests(&mut r, &mut c);
    flow_tests(&mut r, &mut c);
    zero_staked(&mut r, &mut c);
    rounding(&mut r, &mut c);
    exit_despite_rewards(&mut r, &mut c);
    many_users(&mut r, &mut c);
    redteam(&mut r, &mut c);
    token2022_tests(&mut r, &mut c, &root.join("tests/fixtures"));
    let steps = std::env::var("STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(6000);
    let seed = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    random_run(&mut r, &mut c, steps, seed);
    rt2::run(&mut r, &so, &root.join("tests/fixtures"));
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
    let ff = Farm { key: forged.pubkey(), auth: fauth, bump: fbump, stake_mint: sm, reward_mint: rm, stake_vault: f2.stake_vault, reward_vault: fvault, p: P, stake_prog: TOKEN, reward_prog: TOKEN };
    let m2 = make_user(c, &ff, 0);
    // claim against the forged farm: vault must equal the farm's recorded reward vault (fvault), not f2's.
    let res = claim(c, &ff, &m2);
    r.check("redteam: a forged farm's Claim cannot touch another farm's vault",
        c.balance(&f2.stake_vault) == v2_before, format!("f2 vault stayed; claim={res:?}"));
}

// ================================================================ TOKEN-2022
// The farm over Token-2022 tokens, with the real Token-2022, SPL Token and associated-token-account programs: the two
// real mints (fetched from mainnet into tests/fixtures/), and a hostile set.

/// The data of a Token-2022 extension instruction: its tag, sub-instruction 0 (initialize), then the fields.
fn ext_init(tag: u8, fields: &[&[u8]]) -> Vec<u8> {
    let mut d = vec![tag, 0];
    for f in fields { d.extend_from_slice(f); }
    d
}

/// A mint account as fetched from mainnet (tests/fixtures/ADDRESS.txt), put at its real address.
fn load_fixture(c: &mut Chain, dir: &std::path::Path, addr: &Address) {
    let text = std::fs::read_to_string(dir.join(format!("{addr}.txt"))).unwrap_or_else(|e| panic!("fixture {addr}: {e}"));
    let field = |k: &str| text.lines().find_map(|l| l.strip_prefix(&format!("{k}="))).unwrap_or_else(|| panic!("fixture {addr}: no {k}")).to_string();
    let hex = field("data");
    let data: Vec<u8> = (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect();
    let owner: Address = field("owner").parse().unwrap();
    c.svm.set_account(*addr, Account { lamports: field("lamports").parse().unwrap(), data, owner, ..Default::default() }).unwrap();
}

/// A farm whose two vaults are associated token accounts of the authority, and a user with associated token accounts.
fn prepare_ata(c: &mut Chain, stake_mint: &Address, reward_mint: &Address, p: Params) -> Opening {
    let farm = c.fresh(FARM_SIZE, &c.prog.clone());
    let (auth, bump) = authority(c, &farm.pubkey());
    let stake_vault = c.ata(stake_mint, &auth);
    let reward_vault = if stake_mint == reward_mint { c.token_account(reward_mint, &auth) } else { c.ata(reward_mint, &auth) };
    let funder = c.wallet();
    let funder_tok = c.ata(reward_mint, &funder.pubkey());
    c.mint_to(reward_mint, &funder_tok, p.budget());
    Opening { farm, funder, funder_tok, auth, bump, stake_mint: *stake_mint, reward_mint: *reward_mint, stake_vault, reward_vault, p, stake_prog: c.prog_of(stake_mint), reward_prog: c.prog_of(reward_mint) }
}
fn make_user_ata(c: &mut Chain, f: &Farm, tokens: u64) -> User {
    let kp = c.wallet();
    let stake_tok = c.ata(&f.stake_mint, &kp.pubkey());
    let reward_tok = if f.stake_mint == f.reward_mint { c.token_account(&f.reward_mint, &kp.pubkey()) } else { c.ata(&f.reward_mint, &kp.pubkey()) };
    c.mint_to(&f.stake_mint, &stake_tok, tokens);
    let pos = c.fresh(POS_SIZE, &c.prog.clone());
    User { kp, stake_tok, reward_tok, pos }
}

/// Open, two stakes, time, claims and exits on a farm, every amount compared with the model.
fn whole_flow(r: &mut Report, c: &mut Chain, name: &str, o: Opening, ata: bool) {
    let p = o.p;
    c.set_slot(p.start);
    let funder_before = c.balance(&o.funder_tok);
    if !r.ok(&format!("{name}: the farm opens"), o.send(c)) { return; }
    let f = o.farm();
    r.eq(&format!("{name}: the budget moved to the reward vault, exactly"), (c.balance(&f.reward_vault), funder_before - c.balance(&o.funder_tok)), (p.budget(), p.budget()));
    let (a, b) = if ata { (make_user_ata(c, &f, 5_000_000), make_user_ata(c, &f, 5_000_000)) } else { (make_user(c, &f, 5_000_000), make_user(c, &f, 5_000_000)) };
    let mut m = MFarm::new(p);
    let (mut ma, mut mb) = (MPos::default(), MPos::default());
    let mut ok = stake(c, &f, &a, 1_000_000).is_ok();
    m.stake(&mut ma, 1_000_000, c.slot()).unwrap();
    c.set_slot(p.start + 10);
    ok &= stake(c, &f, &b, 3_000_000).is_ok();
    m.stake(&mut mb, 3_000_000, c.slot()).unwrap();
    r.check(&format!("{name}: two stakes; the vault holds exactly both"), ok && c.balance(&f.stake_vault) == 4_000_000 && c.balance(&a.stake_tok) == 4_000_000, format!("{}", c.balance(&f.stake_vault)));
    c.set_slot(p.start + 50);
    let before = c.balance(&a.reward_tok);
    let res = claim(c, &f, &a);
    let want = m.claim(&mut ma, c.slot()).unwrap();
    r.check(&format!("{name}: a claim pays what the model says ({want})"), res.is_ok() && want > 0 && c.balance(&a.reward_tok) - before == want, format!("{res:?} {}", c.balance(&a.reward_tok) - before));
    let before = c.balance(&b.stake_tok);
    let res = exit(c, &f, &b);
    m.exit(&mut mb).unwrap();
    r.check(&format!("{name}: an exit returns the whole stake"), res.is_ok() && c.balance(&b.stake_tok) - before == 3_000_000, format!("{res:?}"));
    c.set_slot(p.end + 1);
    let (ra, rb) = (c.balance(&a.reward_tok), c.balance(&b.reward_tok));
    let res = (claim(c, &f, &a), claim(c, &f, &b), exit(c, &f, &a));
    let (wa, wb) = (m.claim(&mut ma, c.slot()).unwrap(), m.claim(&mut mb, c.slot()).unwrap());
    m.exit(&mut ma).unwrap();
    r.check(&format!("{name}: after the end both are paid what the model says and the record is the model's"),
        res.0.is_ok() && res.1.is_ok() && res.2.is_ok() && c.balance(&a.reward_tok) - ra == wa && c.balance(&b.reward_tok) - rb == wb && chain_farm(c, &f.key) == m
            && c.balance(&f.stake_vault) == 0 && c.balance(&f.reward_vault) == p.budget() - m.paid, format!("{res:?}"));
}

fn token2022_tests(r: &mut Report, c: &mut Chain, fixtures: &std::path::Path) {
    println!("\n==== TOKEN-2022 ====");
    c.set_slot(1000);
    let pk = c.payer.pubkey();
    let p = Params { rate: 5_000, start: c.slot() + 10, end: c.slot() + 210 };
    let next = |c: &mut Chain| { let s = c.slot() + 1000; c.set_slot(s); Params { rate: 5_000, start: s + 10, end: s + 210 } };

    // ---- the two real mints
    load_fixture(c, fixtures, &LEAN);
    load_fixture(c, fixtures, &LSOL);
    r.eq("real mints: $LEAN is a Token-2022 mint, 6 decimals, no mint and no freeze authority, extensions 18 and 19",
        (c.prog_of(&LEAN), c.data(&LEAN)[44], c.data(&LEAN)[0], c.data(&LEAN)[46], c.exts(&LEAN)), (TOKEN_2022, 6, 0, 0, vec![18, 19]));
    r.eq("real mints: lSOL is an SPL Token mint, 9 decimals, no freeze authority", (c.prog_of(&LSOL), c.data(&LSOL)[44], c.data(&LSOL)[46], c.data(&LSOL).len()), (TOKEN, 9, 0, 82));
    let o = prepare_ata(c, &LSOL, &LEAN, p);
    r.eq("real mints: the vaults are associated token accounts: 165 bytes under SPL Token, 170 under Token-2022 (immutable owner)",
        (c.data(&o.stake_vault).len(), c.data(&o.reward_vault).len(), c.exts(&o.reward_vault)), (165, 170, vec![7]));
    whole_flow(r, c, "lSOL staked, $LEAN paid", o, true);
    let p2 = next(c);
    let o = prepare_ata(c, &LEAN, &LSOL, p2);
    whole_flow(r, c, "$LEAN staked, lSOL paid", o, true);
    let p2 = next(c);
    let o = prepare_ata(c, &LEAN, &LEAN, p2);
    whole_flow(r, c, "$LEAN staked and paid", o, true);
    let p2 = next(c);
    let o = prepare(c, &LEAN, &LEAN, p2);
    r.eq("real mints: token accounts made without the ATA program are 165 bytes under Token-2022 too", c.data(&o.stake_vault).len(), 165);
    whole_flow(r, c, "$LEAN staked and paid, plain accounts", o, false);

    // ---- mints made by the real Token-2022 program
    let plain = c.mint_with(&TOKEN_2022, 6, false);
    let spl = c.mint(6);
    let p2 = next(c);
    let o = prepare(c, &plain, &spl, p2);
    whole_flow(r, c, "a Token-2022 mint without extensions staked, SPL Token paid", o, false);
    // the allowed pointers, initialized by the real program
    let zero = [0u8; 32];
    for (name, tag, ty) in [("metadata pointer", 39u8, 18u16), ("group pointer", 40, 20), ("group member pointer", 41, 22)] {
        match c.mint_ext(68, &[ext_init(tag, &[pk.as_ref(), &zero])]) {
            Err(e) => r.check(&format!("allowed: a mint with a {name} is made"), false, e),
            Ok(m) => {
                r.eq(&format!("allowed: a mint with a {name} carries extension {ty}"), c.exts(&m), vec![ty]);
                let p2 = next(c);
                let o = prepare_ata(c, &m, &m, p2);
                whole_flow(r, c, &format!("a mint with a {name}"), o, true);
            }
        }
    }

    // ---- an extension added after people staked: only metadata and groups can be, and they are allowed.
    // A mint with a metadata pointer to itself; its mint authority adds the metadata (the account grows) while a
    // stake is in the farm; the Exit still goes through.
    let m = Address::new_unique();
    c.svm.set_account(m, Account { lamports: 10 * SOL, data: vec![0; 166 + 68], owner: TOKEN_2022, ..Default::default() }).unwrap();
    let mut d = vec![20u8, 6];
    d.extend_from_slice(pk.as_ref());
    d.push(0);
    let made = c.send(&[Instruction { program_id: TOKEN_2022, accounts: vec![meta(m, false, true)], data: ext_init(39, &[pk.as_ref(), m.as_ref()]) },
        Instruction { program_id: TOKEN_2022, accounts: vec![meta(m, false, true)], data: d }], &[]);
    if r.ok("later metadata: a mint with a metadata pointer to itself", made) {
        let p2 = next(c);
        let o = prepare_ata(c, &m, &spl, p2);
        c.set_slot(p2.start);
        let opened = o.send(c);
        let f = o.farm();
        let u = make_user_ata(c, &f, 1_000);
        r.check("later metadata: the farm opens and a user stakes", opened.is_ok() && stake(c, &f, &u, 700).is_ok(), String::new());
        let mut d = vec![210u8, 225, 30, 162, 88, 184, 77, 141];
        for t in ["A long name for a token", "TKN", "https://example.invalid/a/rather/long/address/for/the/metadata.json"] {
            d.extend_from_slice(&(t.len() as u32).to_le_bytes());
            d.extend_from_slice(t.as_bytes());
        }
        let before = c.data(&m).len();
        let res = c.send(&[Instruction { program_id: TOKEN_2022, accounts: vec![meta(m, false, true), meta(pk, false, false), meta(m, false, false), meta(pk, true, false)], data: d }], &[]);
        r.check("later metadata: the mint authority adds the metadata: the mint grows and lists extensions 18 and 19", res.is_ok() && c.data(&m).len() > before && c.exts(&m) == vec![18, 19], format!("{res:?} {:?}", c.exts(&m)));
        let b = c.balance(&u.stake_tok);
        r.check("later metadata: the Exit still returns the stake", exit(c, &f, &u).is_ok() && c.balance(&u.stake_tok) == b + 700, String::new());
        r.ok("later metadata: and a new Stake is accepted", stake(c, &f, &u, 5));
    }

    // ---- the hostile set: a mint for each refused extension, made by the real program where it can be
    let two = Address::new_unique();
    let fee = { let mut v = vec![1u8]; v.extend_from_slice(pk.as_ref()); v.push(1); v.extend_from_slice(pk.as_ref()); v.extend_from_slice(&100u16.to_le_bytes()); v.extend_from_slice(&1_000u64.to_le_bytes()); v };
    let close = { let mut v = vec![1u8]; v.extend_from_slice(pk.as_ref()); v };
    let hostile: Vec<(&str, u16, usize, Vec<Vec<u8>>)> = vec![
        ("transfer fee", 1, 4 + 108, vec![ext_init(26, &[&fee])]),
        ("mint close authority", 3, 4 + 32, vec![[vec![25u8], close].concat()]),
        ("confidential transfers", 4, 4 + 65, vec![ext_init(27, &[pk.as_ref(), &[1], &zero])]),
        ("default account state (frozen)", 6, 4 + 1, vec![ext_init(28, &[&[2]])]),
        ("non-transferable", 9, 4, vec![vec![32u8]]),
        ("interest-bearing", 10, 4 + 52, vec![ext_init(33, &[pk.as_ref(), &100i16.to_le_bytes()])]),
        ("permanent delegate", 12, 4 + 32, vec![[vec![35u8], pk.as_ref().to_vec()].concat()]),
        ("transfer hook", 14, 4 + 64, vec![ext_init(36, &[pk.as_ref(), two.as_ref()])]),
        ("scaled UI amount", 25, 4 + 56, vec![ext_init(43, &[pk.as_ref(), &2.0f64.to_le_bytes()])]),
        ("pausable", 26, 4 + 33, vec![ext_init(44, &[pk.as_ref()])]),
    ];
    let p2 = next(c);
    let good = make_farm(c, &plain, &spl, p2);   // a sound farm staking a plain Token-2022 mint, to try other mints against
    let gu = make_user(c, &good, 1_000_000);
    for (name, ty, tlv, inits) in &hostile {
        let m = match c.mint_ext(*tlv, inits) {
            Ok(m) => m,
            Err(e) => { r.check(&format!("hostile: a mint with {name} is made by the real program"), false, e); continue; }
        };
        r.eq(&format!("hostile: a mint with {name} carries extension {ty}"), c.exts(&m), vec![*ty]);
        // as the reward token: Open refuses the mint
        let farm = c.fresh(FARM_SIZE, &c.prog.clone());
        let (auth, bump) = authority(c, &farm.pubkey());
        let funder = c.wallet();
        let sv = c.token_account(&spl, &auth);
        let made = (|| { let rv = c.ata_try(&m, &auth)?; let ft = c.ata_try(&m, &funder.pubkey())?; Ok::<_, String>((rv, ft)) })();
        let (rv, ft) = made.unwrap_or((sv, sv));
        let p2 = next(c);
        let ix = open_ix(c, &farm.pubkey(), &funder.pubkey(), &ft, &rv, &m, &auth, &TOKEN_2022, &sv, bump, p2);
        r.refused(&format!("hostile: Open with a {name} mint as the reward token"), c.send(&[ix], &[&farm, &funder]), &custom(7));
        // as the stake token: no Stake is accepted, whether or not a farm could be opened on a vault of it
        if let Ok(sv2) = c.ata_try(&m, &auth) {
            let rv2 = c.token_account(&spl, &auth);
            let ft2 = c.token_account(&spl, &funder.pubkey());
            c.mint_to(&spl, &ft2, p2.budget());
            let ix = open_ix(c, &farm.pubkey(), &funder.pubkey(), &ft2, &rv2, &spl, &auth, &TOKEN, &sv2, bump, p2);
            let opened = c.send(&[ix], &[&farm, &funder]);
            let f = Farm { key: farm.pubkey(), auth, bump, stake_mint: m, reward_mint: spl, stake_vault: sv2, reward_vault: rv2, p: p2, stake_prog: TOKEN_2022, reward_prog: TOKEN };
            let kp = c.wallet();
            let pos = c.fresh(POS_SIZE, &c.prog.clone());
            let res = match c.ata_try(&m, &kp.pubkey()) {
                Ok(t) => { c.give(&t, 1_000); stake(c, &f, &User { kp, stake_tok: t, reward_tok: t, pos }, 10) }
                Err(e) => Err(format!("no account: {e}")),
            };
            let vault_len = c.data(&sv2).len();
            if opened.is_ok() {
                r.refused(&format!("hostile: Stake of a {name} mint (a farm opened on a {vault_len}-byte vault of it)"), res, &custom(7));
            } else {
                r.check(&format!("hostile: no farm opens on a vault of a {name} mint ({vault_len} bytes), and no Stake"), res.is_err(), format!("{opened:?}"));
            }
            r.eq(&format!("hostile: nothing of the {name} mint entered"), c.balance(&sv2), 0);
        }
        // against the sound farm: the hostile mint passed in place of its own
        let ix = stake_ix(c, &Accs { pos_signs: true, mint: m, ..stake_accs(&good, &gu) }, 10);
        r.refused(&format!("hostile: the {name} mint passed in place of the farm's"), c.send(&[ix], &[&gu.kp, &gu.pos]), &custom(7));
    }

    // every extension number, as a mint account's bytes: the farm's own mint with one entry of that type appended.
    // 18 to 23 pass the farm's check (the token program then refuses the account, which is not the vault's mint);
    // everything else is refused by the farm itself, before any call.
    let base = { let mut d = c.data(&plain); d.resize(165, 0); d.push(1); d };
    let with = |entries: &[(u16, usize)]| { let mut d = base.clone(); for (t, l) in entries { d.extend_from_slice(&t.to_le_bytes()); d.extend_from_slice(&(*l as u16).to_le_bytes()); d.resize(d.len() + l, 0); } d };
    let try_mint = |c: &mut Chain, d: Vec<u8>| { let m = c.put(d, &TOKEN_2022); let ix = stake_ix(c, &Accs { pos_signs: true, mint: m, ..stake_accs(&good, &gu) }, 10); c.send(&[ix], &[&gu.kp, &gu.pos]) };
    let (mut refused, mut passed) = (vec![], vec![]);
    for t in (1u16..=64).chain([255, 256, 4096, 65533, 65534, 65535]) {
        let res = try_mint(c, with(&[(t, 8)]));
        if res.as_ref().err().is_some_and(|e| e.contains(&custom(7))) { refused.push(t) } else if res.is_err() { passed.push(t) } else { passed.push(0) }
    }
    r.eq("every extension number: exactly 18 to 23 pass the farm's check", passed, vec![18, 19, 20, 21, 22, 23]);
    r.eq("every extension number: all the others are refused by the farm (70 numbers tried)", refused.len(), 64);
    r.refused("a refused extension after allowed ones", try_mint(c, with(&[(18, 64), (19, 100), (14, 64)])), &custom(7));
    r.refused("a refused extension as the seventh entry", try_mint(c, with(&[(18, 0), (19, 0), (20, 0), (21, 0), (22, 0), (23, 0), (1, 108)])), &custom(7));
    r.refused("more than eight entries, all allowed (no real mint has an extension twice)", try_mint(c, with(&[(18, 0); 9])), &custom(7));
    let res = try_mint(c, with(&[(18, 64), (19, 300)]));
    r.check("allowed entries of any length pass the farm's check", res.as_ref().err().is_some_and(|e| !e.contains(&custom(7))), format!("{res:?}"));
    // the farm's own mint account stays the only one the token program accepts
    r.ok("the sound farm still takes a Stake of its own mint", stake(c, &good, &gu, 10));

    // ---- the token program account
    let before = (c.balance(&good.stake_vault), c.balance(&gu.stake_tok));
    let ix = stake_ix(c, &Accs { tok_prog: TOKEN, ..stake_accs(&good, &gu) }, 10);
    let res = c.send(&[ix], &[&gu.kp]);
    r.check("token program: SPL Token passed for a Token-2022 token: the token program refuses, nothing moves", res.is_err() && (c.balance(&good.stake_vault), c.balance(&gu.stake_tok)) == before, format!("{res:?}"));
    let ix = exit_ix(c, &Accs { tok_prog: TOKEN, ..stake_accs(&good, &gu) });
    let res = c.send(&[ix], &[&gu.kp]);
    r.check("token program: the same on Exit", res.is_err() && (c.balance(&good.stake_vault), c.balance(&gu.stake_tok)) == before, format!("{res:?}"));
    let look = c.put(c.account(&TOKEN_2022).data, &c.account(&TOKEN_2022).owner);
    let ix = stake_ix(c, &Accs { tok_prog: look, ..stake_accs(&good, &gu) }, 10);
    r.refused("token program: an account with Token-2022's data under another address", c.send(&[ix], &[&gu.kp]), "IncorrectProgramId");
    let mut near = TOKEN_2022.to_bytes();
    near[31] ^= 1;
    let ix = stake_ix(c, &Accs { tok_prog: Address::from(near), ..stake_accs(&good, &gu) }, 10);
    r.refused("token program: an address one bit from Token-2022's", c.send(&[ix], &[&gu.kp]), "IncorrectProgramId");
    // a fee mint with SPL Token named as its program: the mint's extensions are read whichever program is named
    if let Ok(m) = c.mint_ext(4 + 108, &[ext_init(26, &[&fee])]) {
        let kp = c.wallet();
        if let Ok(t) = c.ata_try(&m, &kp.pubkey()) {
            c.give(&t, 1_000);
            let pos = c.fresh(POS_SIZE, &c.prog.clone());
            let ix = stake_ix(c, &Accs { pos: pos.pubkey(), user: kp.pubkey(), user_tok: t, mint: m, tok_prog: TOKEN, pos_signs: true, ..stake_accs(&good, &gu) }, 10);
            let res = c.send(&[ix], &[&kp, &pos]);
            r.check("token program: a fee mint's tokens offered with SPL Token as the program are refused by the farm (error 7)", res.as_ref().err().is_some_and(|e| e.contains(&custom(7))) && c.balance(&t) == 1_000, format!("{res:?}"));
        }
    }

    // ---- the mint and its extension made in the same transaction as the Open
    let m = Address::new_unique();
    c.svm.set_account(m, Account { lamports: SOL, data: vec![0; 166 + 68], owner: TOKEN_2022, ..Default::default() }).unwrap();
    let farm = c.fresh(FARM_SIZE, &c.prog.clone());
    let (auth, bump) = authority(c, &farm.pubkey());
    let funder = c.wallet();
    let sv = c.token_account(&spl, &auth);
    let (rv, ft) = (Address::new_unique(), Address::new_unique());
    for a in [rv, ft] { c.svm.set_account(a, Account { lamports: SOL, data: vec![0; 166 + 4 + 1], owner: TOKEN_2022, ..Default::default() }).unwrap(); }
    let t22 = |accounts: Vec<AccountMeta>, data: Vec<u8>| Instruction { program_id: TOKEN_2022, accounts, data };
    let mut init = vec![20u8, 6];
    init.extend_from_slice(pk.as_ref());
    init.push(0);
    let p2 = next(c);
    let ixs = vec![
        t22(vec![meta(m, false, true)], ext_init(36, &[pk.as_ref(), two.as_ref()])),
        t22(vec![meta(m, false, true)], init),
        t22(vec![meta(rv, false, true), meta(m, false, false)], [vec![18u8], auth.as_ref().to_vec()].concat()),
        t22(vec![meta(ft, false, true), meta(m, false, false)], [vec![18u8], funder.pubkey().as_ref().to_vec()].concat()),
        t22(vec![meta(m, false, true), meta(ft, false, true), meta(pk, true, false)], [vec![7u8], p2.budget().to_le_bytes().to_vec()].concat()),
        open_ix(c, &farm.pubkey(), &funder.pubkey(), &ft, &rv, &m, &auth, &TOKEN_2022, &sv, bump, p2),
    ];
    let res = c.send(&ixs, &[&farm, &funder]);
    r.check("same transaction: a hook mint made, funded and offered to Open in one transaction is refused (error 7 at the sixth instruction)",
        res.as_ref().err().is_some_and(|e| e.contains("InstructionError(5, Custom(7))")), format!("{res:?}"));

    // ---- token accounts with extensions
    // a vault: 165 bytes, or 170 with immutable owner; nothing else
    let vp = next(c);
    let o = prepare(c, &plain, &spl, vp);
    let try_vault = |c: &mut Chain, v: Address| { let mut ix = o.ix(c); ix.accounts[7] = meta(v, false, false); c.send(&[ix], &[&o.farm, &o.funder]) };
    let acct = |c: &Chain, extra: &[u8]| { let mut d = c.data(&o.stake_vault); d.extend_from_slice(extra); d };
    for (what, extra) in [
        ("with required memos (171 bytes)", vec![2u8, 8, 0, 1, 0, 1]),
        ("with a CPI guard (171 bytes)", vec![2, 11, 0, 1, 0, 1]),
        ("of 170 bytes whose one extension is not immutable owner (non-transferable account)", vec![2, 13, 0, 0, 0]),
        ("of 170 bytes whose one extension is a pausable account", vec![2, 27, 0, 0, 0]),
        ("of 170 bytes with an unused entry", vec![2, 0, 0, 0, 0]),
        ("of 170 bytes marked as a mint", vec![1, 7, 0, 0, 0]),
        ("with immutable owner and a transfer-fee amount (182 bytes)", vec![2, 7, 0, 0, 0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
        ("of 166 bytes", vec![2]),
    ] {
        let d = acct(c, &extra);
        let v = c.put(d, &TOKEN_2022);
        r.refused(&format!("vault: a Token-2022 account {what}"), try_vault(c, v), &custom(5));
    }
    let d = acct(c, &[2, 7, 0, 0, 0]);
    let v = c.put(d, &SYSTEM);
    r.refused("vault: a 170-byte account of another program", try_vault(c, v), &custom(5));
    let v = c.ata(&plain, &o.auth);
    r.eq("vault: the authority's associated token account is 170 bytes with immutable owner", (c.data(&v).len(), c.exts(&v)), (170, vec![7]));
    r.ok("vault: it is accepted", try_vault(c, v));

    // a user's accounts: any extension; one that makes the token program refuse blocks only that user's instruction
    let f = Farm { stake_vault: v, ..o.farm() };
    let u = make_user(c, &f, 10_000);
    let other = make_user(c, &f, 10_000);
    c.set_slot(vp.start);
    let realloc = |c: &mut Chain, a: Address, owner: &Keypair, ext: u16, enable: u8| {
        let pk = c.payer.pubkey();
        c.send(&[t22(vec![meta(a, false, true), meta(pk, true, true), meta(SYSTEM, false, false), meta(owner.pubkey(), true, false)], [vec![29u8], ext.to_le_bytes().to_vec()].concat()),
            t22(vec![meta(a, false, true), meta(owner.pubkey(), true, false)], vec![enable, 0])], &[owner])
    };
    r.ok("user: both stake", stake(c, &f, &u, 4_000).and(stake(c, &f, &other, 4_000)));
    // required memos on the account an Exit pays to
    let memo = c.token_account(&plain, &u.kp.pubkey());
    if r.ok("user: an account with required incoming memos (made by the real program)", realloc(c, memo, &u.kp, 8, 30)) {
        r.eq("user: it carries extension 8", c.exts(&memo), vec![8]);
        let ix = exit_ix(c, &Accs { user_tok: memo, ..stake_accs(&f, &u) });
        let res = c.send(&[ix], &[&u.kp]);
        r.check("user: an Exit to it is refused by the token program; the stake stays", res.is_err() && c.u64_at(&u.pos.pubkey(), 72) == 4_000, format!("{res:?}"));
        r.check("user: another user's Exit is not affected", exit(c, &f, &other).is_ok(), String::new());
        let b = c.balance(&u.stake_tok);
        r.check("user: the same user's Exit to a plain account returns the stake", exit(c, &f, &u).is_ok() && c.balance(&u.stake_tok) == b + 4_000, String::new());
    }
    // a CPI guard on the account a Stake takes from
    let guarded = c.token_account(&plain, &u.kp.pubkey());
    c.give(&guarded, 500);
    if r.ok("user: an account with a CPI guard (made by the real program)", realloc(c, guarded, &u.kp, 11, 34)) {
        r.eq("user: it carries extension 11", c.exts(&guarded), vec![11]);
        let ix = stake_ix(c, &Accs { user_tok: guarded, ..stake_accs(&f, &u) }, 100);
        let res = c.send(&[ix], &[&u.kp]);
        r.check("user: a Stake from it is refused by the token program; nothing moves", res.is_err() && c.balance(&guarded) == 500, format!("{res:?}"));
        r.ok("user: a Stake from a plain account goes through", stake(c, &f, &u, 100));
        let ix = exit_ix(c, &Accs { user_tok: guarded, ..stake_accs(&f, &u) });
        let res = c.send(&[ix], &[&u.kp]);
        r.check("user: an Exit to the guarded account pays it (a guard does not refuse incoming tokens)", res.is_ok() && c.balance(&guarded) == 600, format!("{res:?} {}", c.balance(&guarded)));
    }
    // a record of the program in place of the account to pay
    let ix = exit_ix(c, &Accs { user_tok: other.pos.pubkey(), ..stake_accs(&f, &u) });
    r.refused("user: a position record as the account to pay", c.send(&[ix], &[&u.kp]), "InvalidAccountData");
    let ix = exit_ix(c, &Accs { user_tok: f.key, ..stake_accs(&f, &u) });
    let res = c.send(&[ix], &[&u.kp]);
    r.check("user: the farm record as the account to pay", res.is_err(), format!("{res:?}"));
}
