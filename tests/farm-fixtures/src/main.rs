//! Writes the fixtures web/test/farm.mjs checks web/src/farm.js against: farm/build/lean_farms.so run in LiteSVM
//! (Agave's runtime, the real SPL Token program). One of each instruction as sent (accounts, flags, data), and a
//! random run over three farms (a small budget, a usual one, one near 2^64): for every Stake, Claim and Exit the
//! slot, the farm's and the position's records before and after, and for a Claim the tokens it paid.
//!
//!     FIXTURES=web/src/farm-fixtures.json cargo run --release --manifest-path tests/farm-fixtures/Cargo.toml [STEPS=450] [SEED=7]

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

fn rent(len: usize) -> u64 { (128 + len as u64) * 6960 }
fn meta(k: Address, signer: bool, writable: bool) -> AccountMeta {
    if writable { AccountMeta::new(k, signer) } else { AccountMeta::new_readonly(k, signer) }
}
fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }

struct Chain { svm: LiteSVM, payer: Keypair, prog: Address }

impl Chain {
    fn slot(&self) -> u64 { self.svm.get_sysvar::<Clock>().slot }
    fn set_slot(&mut self, s: u64) { let mut c = self.svm.get_sysvar::<Clock>(); c.slot = s; self.svm.set_sysvar(&c); }
    fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<(), String> {
        self.svm.expire_blockhash();
        let msg = Message::new(ixs, Some(&self.payer.pubkey()));
        let mut all: Vec<&Keypair> = vec![&self.payer];
        all.extend_from_slice(signers);
        let tx = Transaction::new(&all, msg, self.svm.latest_blockhash());
        self.svm.send_transaction(tx).map(|_| ()).map_err(|e| format!("{:?}", e.err))
    }
    fn data(&self, a: &Address) -> Vec<u8> { self.svm.get_account(a).unwrap_or_default().data }
    fn balance(&self, a: &Address) -> u64 { u64::from_le_bytes(self.data(a)[64..72].try_into().unwrap()) }
    fn wallet(&mut self) -> Keypair {
        let k = Keypair::new();
        self.svm.set_account(k.pubkey(), Account { lamports: 10 * SOL, owner: SYSTEM, ..Default::default() }).unwrap();
        k
    }
    fn fresh(&mut self, len: usize, owner: &Address) -> Keypair {
        let k = Keypair::new();
        let mut d = vec![0u8; 4];
        d.extend_from_slice(&rent(len).to_le_bytes());
        d.extend_from_slice(&(len as u64).to_le_bytes());
        d.extend_from_slice(owner.as_ref());
        let ix = Instruction { program_id: SYSTEM, accounts: vec![meta(self.payer.pubkey(), true, true), meta(k.pubkey(), true, true)], data: d };
        self.send(&[ix], &[&k]).expect("the account is not created");
        k
    }
    fn mint(&mut self, prog: &Address, decimals: u8) -> Address {
        let mint = Address::new_unique();
        self.svm.set_account(mint, Account { lamports: SOL, data: vec![0; 82], owner: *prog, ..Default::default() }).unwrap();
        let mut d = vec![20u8, decimals];
        d.extend_from_slice(self.payer.pubkey().as_ref());
        d.push(0);
        self.send(&[Instruction { program_id: *prog, accounts: vec![meta(mint, false, true)], data: d }], &[]).expect("the mint is not made");
        mint
    }
    fn token_account(&mut self, prog: &Address, mint: &Address, owner: &Address) -> Address {
        let a = Address::new_unique();
        self.svm.set_account(a, Account { lamports: rent(165), data: vec![0; 165], owner: *prog, ..Default::default() }).unwrap();
        let mut d = vec![18u8];
        d.extend_from_slice(owner.as_ref());
        self.send(&[Instruction { program_id: *prog, accounts: vec![meta(a, false, true), meta(*mint, false, false)], data: d }], &[]).expect("the token account is not made");
        a
    }
    fn mint_to(&mut self, prog: &Address, mint: &Address, to: &Address, amount: u64) {
        let mut d = vec![7u8];
        d.extend_from_slice(&amount.to_le_bytes());
        let ix = Instruction { program_id: *prog, accounts: vec![meta(*mint, false, true), meta(*to, false, true), meta(self.payer.pubkey(), true, false)], data: d };
        self.send(&[ix], &[]).expect("tokens are not minted");
    }
}

struct Farm { key: Address, auth: Address, stake_mint: Address, reward_mint: Address, stake_vault: Address, reward_vault: Address, stake_prog: Address, reward_prog: Address }
struct User { kp: Keypair, stake_tok: Address, reward_tok: Address, pos: Keypair }

fn ix_json(name: &str, ix: &Instruction, extra: &str) -> String {
    let keys: Vec<String> = ix.accounts.iter().map(|m| format!("{{\"pubkey\":\"{}\",\"isSigner\":{},\"isWritable\":{}}}", m.pubkey, m.is_signer, m.is_writable)).collect();
    format!("{{\"name\":\"{name}\",\"programId\":\"{}\",\"keys\":[{}],\"data\":\"{}\"{extra}}}", ix.program_id, keys.join(","), hex(&ix.data))
}
fn user_ix(c: &Chain, f: &Farm, u: &User, tag: u8, amount: Option<u64>, pos_signs: bool) -> Instruction {
    let reward = tag == 2;
    let mut d = vec![tag];
    if let Some(a) = amount { d.extend_from_slice(&a.to_le_bytes()); }
    Instruction { program_id: c.prog, data: d, accounts: vec![meta(f.key, false, true), meta(u.pos.pubkey(), pos_signs, true), meta(u.kp.pubkey(), true, false),
        meta(if reward { u.reward_tok } else { u.stake_tok }, false, true), meta(if reward { f.reward_vault } else { f.stake_vault }, false, true),
        meta(if reward { f.reward_mint } else { f.stake_mint }, false, false), meta(f.auth, false, false), meta(if reward { f.reward_prog } else { f.stake_prog }, false, false)] }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

fn main() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let so = std::fs::read(root.join("farm/build/lean_farms.so")).expect("farm/build/lean_farms.so");
    let out = std::env::var("FIXTURES").expect("FIXTURES=<file to write>");
    let steps: u64 = std::env::var("STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(450);
    let mut rng = Rng(std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(7));
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let prog = Address::new_unique();
    svm.add_program(prog, &so).expect("lean_farms.so does not load");
    svm.set_account(payer.pubkey(), Account { lamports: 1_000_000 * SOL, owner: SYSTEM, ..Default::default() }).unwrap();
    let mut c = Chain { svm, payer, prog };
    c.set_slot(1000);

    let mut ixs: Vec<String> = vec![];
    let mut farms: Vec<(Farm, Vec<User>, u64)> = vec![];
    // (rate, length in slots, a user's tokens, decimals)
    // (rate, length in slots, a user's tokens, the stake token's decimals and program, the reward token's): the
    // second farm is the intended one's shape, an SPL Token stake of 9 decimals for a Token-2022 reward of 6;
    // the third stakes a Token-2022 token
    for (rate, len, tokens, sdec, sp, rdec, rp) in [(3u64, 4000u64, 50u64, 0u8, TOKEN, 0u8, TOKEN), (10_000_000, 3000, 5_000_000_000_000, 9, TOKEN, 6, TOKEN_2022), (u64::MAX / 5000, 5000, u64::MAX / 8, 9, TOKEN_2022, 9, TOKEN)] {
        let (stake_mint, reward_mint) = (c.mint(&sp, sdec), c.mint(&rp, rdec));
        let farm = c.fresh(152, &c.prog.clone());
        let (auth, bump) = Address::find_program_address(&[b"farm", farm.pubkey().as_ref()], &c.prog);
        let (stake_vault, reward_vault) = (c.token_account(&sp, &stake_mint, &auth), c.token_account(&rp, &reward_mint, &auth));
        let funder = c.wallet();
        let funder_tok = c.token_account(&rp, &reward_mint, &funder.pubkey());
        c.mint_to(&rp, &reward_mint, &funder_tok, rate * len);
        let (start, end) = (c.slot() + 20, c.slot() + 20 + len);
        let mut d = vec![0u8, bump];
        for v in [rate, start, end] { d.extend_from_slice(&v.to_le_bytes()); }
        let ix = Instruction { program_id: c.prog, data: d, accounts: vec![meta(farm.pubkey(), true, true), meta(funder.pubkey(), true, false), meta(funder_tok, false, true),
            meta(reward_vault, false, true), meta(reward_mint, false, false), meta(auth, false, false), meta(rp, false, false), meta(stake_vault, false, false)] };
        c.send(&[ix.clone()], &[&farm, &funder]).expect("the farm does not open");
        ixs.push(ix_json("open", &ix, &format!(",\"bump\":{bump},\"rate\":\"{rate}\",\"start\":\"{start}\",\"end\":\"{end}\",\"farm_after\":\"{}\"", hex(&c.data(&farm.pubkey())))));
        let f = Farm { key: farm.pubkey(), auth, stake_mint, reward_mint, stake_vault, reward_vault, stake_prog: sp, reward_prog: rp };
        let mut users = vec![];
        for _ in 0..4 {
            let kp = c.wallet();
            let (stake_tok, reward_tok) = (c.token_account(&sp, &stake_mint, &kp.pubkey()), c.token_account(&rp, &reward_mint, &kp.pubkey()));
            c.mint_to(&sp, &stake_mint, &stake_tok, tokens);
            let pos = c.fresh(104, &c.prog.clone());
            users.push(User { kp, stake_tok, reward_tok, pos });
        }
        farms.push((f, users, tokens));
    }

    let mut log: Vec<String> = vec![];
    let mut named = [[false; 4]; 3];
    for _ in 0..steps {
        let fi = rng.below(3) as usize;
        let jump = [0, 1, 1, 2, 7, 40][rng.below(6) as usize];
        c.set_slot(c.slot() + jump);
        let (f, users, tokens) = &farms[fi];
        let u = &users[rng.below(4) as usize];
        let new = c.data(&u.pos.pubkey())[0] == 0;
        let (name, tag, amount) = match rng.below(10) {
            0..=4 => ("stake", 1u8, Some(rng.below(*tokens / 4 + 1).min(c.balance(&u.stake_tok)))),
            5..=7 => ("claim", 2, None),
            _ => ("exit", 3, None),
        };
        let ix = user_ix(&c, f, u, tag, amount, tag == 1 && new);
        let (farm0, pos0, slot) = (hex(&c.data(&f.key)), hex(&c.data(&u.pos.pubkey())), c.slot());
        let (r0, s0) = (c.balance(&u.reward_tok), c.balance(&u.stake_tok));
        let res = if tag == 1 && new { c.send(&[ix.clone()], &[&u.kp, &u.pos]) } else { c.send(&[ix.clone()], &[&u.kp]) };
        let ok = res.is_ok();
        let which = if tag == 1 && new { 0 } else { tag as usize };
        if ok && !named[fi][which] { named[fi][which] = true; ixs.push(ix_json(if which == 0 { "stake_new" } else { name }, &ix, &amount.map(|a| format!(",\"amount\":\"{a}\"")).unwrap_or_default())); }
        log.push(format!("{{\"op\":\"{name}\",\"ok\":{ok},\"farm\":{fi},\"slot\":\"{slot}\",\"amount\":\"{}\",\"farm_before\":\"{farm0}\",\"pos_before\":\"{pos0}\",\"farm_after\":\"{}\",\"pos_after\":\"{}\",\"reward_paid\":\"{}\",\"stake_returned\":\"{}\"}}",
            amount.unwrap_or(0), hex(&c.data(&f.key)), hex(&c.data(&u.pos.pubkey())), c.balance(&u.reward_tok) - r0, c.balance(&u.stake_tok) as i128 - s0 as i128));
    }
    let auths: Vec<String> = farms.iter().map(|(f, _, _)| format!("{{\"farm\":\"{}\",\"authority\":\"{}\",\"stake_program\":\"{}\",\"reward_program\":\"{}\"}}", f.key, f.auth, f.stake_prog, f.reward_prog)).collect();
    let json = format!("{{\"program\":\"{}\",\"so_bytes\":{},\"authorities\":[{}],\"instructions\":[\n{}\n],\"steps\":[\n{}\n]}}\n", c.prog, so.len(), auths.join(","), ixs.join(",\n"), log.join(",\n"));
    std::fs::write(&out, json).expect("write");
    let okn = log.iter().filter(|l| l.contains("\"ok\":true")).count();
    println!("{} instructions, {} steps ({} succeeded) → {out}", ixs.len(), log.len(), okn);
}
