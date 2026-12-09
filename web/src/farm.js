// The reference farm's (Lean Proofs) on-chain interface in JavaScript, with no dependencies (browser and Node): its
// four instructions as { programId, keys: [{ pubkey, isSigner, isWritable }], data: Uint8Array } (keys base58), the
// decoders of its two records, and the reward arithmetic exactly as the program does it (farm/LeanFarms/Program.lean:
// `accrue`, `settle`), in 64-bit steps that fail where the program's fail. web/test/farm.mjs checks this file
// against a LiteSVM run of the build (web/src/farm-fixtures.json, `make farm-fixtures`): every instruction's bytes,
// every record after every step, and what every Claim paid.
// Amounts and slots are BigInt in what the decoders return; the builders take numbers, BigInts or decimal strings.
import { key, b58encode, findProgramAddress, createProgramAddress, SYSTEM, TOKEN, TOKEN_2022, ATA, rent } from './market.js';

export const FARM_SIZE = 152, POS_SIZE = 104, TOKEN_ACCOUNT_SIZE = 165, MINT_SIZE = 82;
export const FARM_MAGIC = 'LFARM001', POS_MAGIC = 'LFPOS001';
export const U64_MAX = 2n ** 64n - 1n;
/** The program's own errors (custom codes), in words a visitor can act on. */
export const FARM_ERRORS = {
  1: 'that vault is not this farm\'s', 2: 'that position belongs to another farm', 3: 'that position belongs to another wallet',
  4: 'the schedule is not allowed: the start must not be in the past, the end must be after the start, and the budget (rate × slots) must be more than 0 and fit in 64 bits',
  5: 'a vault is not a plain token account of the farm\'s authority (of SPL Token or Token-2022, 165 bytes or 170 with immutable-owner alone, initialized, not frozen, no delegate, no close authority, not wrapped SOL, the two distinct)',
  6: 'the farm\'s authority signed the transaction',
  8: 'the token account to take from is not the signer\'s own',
  7: 'the token\'s mint carries a Token-2022 extension the program does not allow (only metadata and group extensions are)',
};

const ascii = (s) => Uint8Array.from(s, (c) => c.charCodeAt(0));
const concat = (...parts) => { const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0)); let o = 0; for (const p of parts) { out.set(p, o); o += p.length; } return out; };
const u8 = (v) => Uint8Array.of(Number(v));
const u64 = (v) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(v), true); return b; };
const ix = (programId, keys, ...data) => ({ programId, keys: keys.map(([pubkey, isSigner, isWritable]) => ({ pubkey, isSigner, isWritable })), data: concat(...data) });

// ---------------------------------------------------------------- addresses

/** A farm's authority ["farm", farm key, bump] and its bump (the highest that gives an address off the curve; the
 * program accepts any valid one and keeps it in the farm). Only the program can sign for it. */
export const authority = (farm, program) => findProgramAddress([ascii('farm'), key(farm)], program);
/** The authority a farm's record names (its stored bump), or null if those seeds give no address. */
export const authorityOf = (farm, bump, program) => createProgramAddress([ascii('farm'), key(farm), [Number(bump)]], program);
/** The associated token account of `owner` for `mint`, under the mint's token program (SPL Token unless given). */
export const ata = (owner, mint, tokenProgram = TOKEN) => findProgramAddress([key(owner), key(tokenProgram), key(mint)], ATA)[0];

// ---------------------------------------------------------------- the farm's instructions

/** Open: makes `farm` (a new 152-byte account of the program, which signs) a farm with the two vaults, and moves the
 * whole budget rate × (end − start) from the funder's token account into the reward vault. Nothing can be changed
 * or taken back afterwards, by anyone. */
export const open = ({ program, farm, funder, funderToken, rewardVault, rewardMint, authority: auth, stakeVault, bump, rate, start, end, tokenProgram = TOKEN }) =>
  ix(program, [[farm, true, true], [funder, true, false], [funderToken, false, true], [rewardVault, false, true], [rewardMint, false, false],
    [auth, false, false], [tokenProgram, false, false], [stakeVault, false, false]], u8(0), u8(bump), u64(rate), u64(start), u64(end));
const userKeys = (a, userToken, vault, mint, posSigns = false) => [[a.farm, false, true], [a.position, posSigns, true], [a.user, true, false], [userToken, false, true],
  [vault, false, true], [mint, false, false], [a.authority, false, false], [a.tokenProgram || TOKEN, false, false]];
/** Stake `amount` more. A new position (a new 96-byte account of the program) signs its first Stake. The seventh
 * account is not used by Stake; the farm's authority is passed, as in the other instructions. */
export const stake = (a) => ix(a.program, userKeys(a, a.userToken, a.stakeVault, a.stakeMint, !!a.newPosition), u8(1), u64(a.amount));
/** Claim: pays the position what it is owed, to the user's reward token account. */
export const claim = (a) => ix(a.program, userKeys(a, a.userToken, a.rewardVault, a.rewardMint), u8(2));
/** Exit: returns the position's whole stake. It pays no rewards: what was not claimed before is forfeited. */
export const exit = (a) => ix(a.program, userKeys(a, a.userToken, a.stakeVault, a.stakeMint), u8(3));

// ---------------------------------------------------------------- System and SPL Token instructions sent with them

export const createAccount = ({ from, to, space, owner, lamports = rent(space) }) =>
  ix(SYSTEM, [[from, true, true], [to, true, true]], Uint8Array.of(0, 0, 0, 0), u64(lamports), u64(space), key(owner));
/** InitializeAccount3 of a token program: `account` (owned by it; 165 bytes under SPL Token) becomes `owner`'s account of `mint`. */
export const initializeAccount = ({ account, mint, owner, tokenProgram = TOKEN }) => ix(tokenProgram, [[account, false, true], [mint, false, false]], u8(18), key(owner));
/** The associated token account of `owner` for `mint` under the mint's token program, made if it is not there (idempotent). */
export const createAta = ({ payer, owner, mint, tokenProgram = TOKEN }) =>
  ix(ATA, [[payer, true, true], [ata(owner, mint, tokenProgram), false, true], [owner, false, false], [mint, false, false], [SYSTEM, false, false], [tokenProgram, false, false]], u8(1));
/** SPL Token MintTo (the test-token faucet's one instruction). */
export const mintTo = ({ mint, to, authority: auth, amount }) => ix(TOKEN, [[mint, false, true], [to, false, true], [auth, true, false]], u8(7), u64(amount));

// ---------------------------------------------------------------- records

const bytes = (d) => (d instanceof Uint8Array ? d : Uint8Array.from(d));
const rd64 = (d, o) => new DataView(d.buffer, d.byteOffset, d.byteLength).getBigUint64(o, true);
const k58 = (d, o) => b58encode(d.slice(o, o + 32));
const tag = (d) => String.fromCharCode(...d.slice(0, 8));

/** A farm's record (152 bytes), or null if the bytes are not one. `accF`, `accW`: the reward per staked unit so far
 * in two words, its fraction (in units of 1 / (2^64 − 1)) and its whole units. Bytes 104 to 112 are unused. */
export function decodeFarm(data) {
  const d = bytes(data);
  if (d.length !== FARM_SIZE || tag(d) !== FARM_MAGIC) return null;
  return { bump: Number(rd64(d, 8)), stakeVault: k58(d, 16), rewardVault: k58(d, 48), rate: rd64(d, 80), start: rd64(d, 88), end: rd64(d, 96),
    last: rd64(d, 112), accF: rd64(d, 120), accW: rd64(d, 128), total: rd64(d, 136), paid: rd64(d, 144) };
}
/** A position's record (104 bytes), or null if the bytes are not one (a new, all-zero position account is not).
 * `markF`, `markW`: the farm's reward per staked unit when the position was last settled, as the farm keeps it. */
export function decodePosition(data) {
  const d = bytes(data);
  if (d.length !== POS_SIZE || tag(d) !== POS_MAGIC) return null;
  return { farm: k58(d, 8), owner: k58(d, 40), amount: rd64(d, 72), markF: rd64(d, 80), markW: rd64(d, 88), rewards: rd64(d, 96) };
}
/** A token account (165 bytes; a Token-2022 account may carry extensions after them): what Open checks of a vault,
 * and a balance. */
export function decodeTokenAccount(data) {
  const d = bytes(data);
  if (d.length < TOKEN_ACCOUNT_SIZE || (d.length > TOKEN_ACCOUNT_SIZE && d[165] !== 2)) return null;
  const v = new DataView(d.buffer, d.byteOffset, d.byteLength);
  return { mint: k58(d, 0), owner: k58(d, 32), amount: rd64(d, 64), delegate: v.getUint32(72, true) ? k58(d, 76) : null, state: d[108], native: v.getUint32(109, true) !== 0,
    closeAuthority: v.getUint32(129, true) ? k58(d, 133) : null };
}
/** Token-2022 mint extensions by their type number, and those through which someone other than the holder can take,
 * block or shrink a holding (the same list as the directory's, server/programdata.mjs). */
export const EXTENSIONS = { 1: 'transfer fee', 3: 'mint close authority', 4: 'confidential transfers', 6: 'default account state', 9: 'non-transferable', 10: 'interest-bearing', 12: 'permanent delegate',
  14: 'transfer hook', 16: 'confidential transfer fee', 18: 'metadata pointer', 19: 'token metadata', 20: 'group pointer', 21: 'group', 22: 'member pointer', 23: 'member', 25: 'scaled amount', 26: 'pausable' };
/** The farm program's rule for a Token-2022 mint (farm/LeanFarms/Program.lean): every extension's type is 18 to 23
 * (metadata pointer, token metadata, group pointer, group, member pointer, member). Any other, a mint close authority,
 * an interest-bearing or scaled amount among them, and the program refuses the mint (its error 7). */
export const extensionAllowed = (type) => type >= 18 && type <= 23;
export const RISKY_EXTENSIONS = ['transfer fee', 'default account state', 'non-transferable', 'permanent delegate', 'transfer hook', 'confidential transfer fee', 'pausable', 'mint close authority'];
/** A mint of SPL Token (82 bytes) or Token-2022 (82 bytes, or more with extensions): who can make more, who can
 * freeze accounts, the decimals, and under Token-2022 its extensions by name. null: not a mint's bytes. */
export function decodeMint(data) {
  const d = bytes(data);
  if (d.length < MINT_SIZE || (d.length > MINT_SIZE && !(d.length > 165 && d[165] === 1))) return null;
  const v = new DataView(d.buffer, d.byteOffset, d.byteLength), extensions = [], refusedExtensions = [];
  for (let o = 166; o + 4 <= d.length;) {
    const type = v.getUint16(o, true), len = v.getUint16(o + 2, true);
    if (type === 0) break;
    extensions.push(EXTENSIONS[type] || `extension ${type}`);
    if (!extensionAllowed(type)) refusedExtensions.push(EXTENSIONS[type] || `extension ${type}`);
    o += 4 + len;
  }
  if (extensions.length > 6) refusedExtensions.push('more than six extensions'); // (the program reads at most six entries)
  return { mintAuthority: v.getUint32(0, true) ? k58(d, 4) : null, supply: rd64(d, 36), decimals: d[44], initialized: d[45] === 1, freezeAuthority: v.getUint32(46, true) ? k58(d, 50) : null,
    extensions, riskyExtensions: extensions.filter((e) => RISKY_EXTENSIONS.includes(e)), refusedExtensions };
}
/** The token program's address for what an account's owner says ("spl", "2022"), and back. */
export const TOKEN_PROGRAMS = { spl: TOKEN, 2022: TOKEN_2022 };

// ---------------------------------------------------------------- the reward arithmetic, as the program does it

// The program computes in u64 with checked operations: a result outside u64 fails the instruction. Each helper
// returns null where the program would fail, so that a caller never shows a number the program would not pay.
const ok = (x) => (x !== null && x >= 0n && x <= U64_MAX ? x : null);
const add = (a, b) => (a === null || b === null ? null : ok(a + b));
const sub = (a, b) => (a === null || b === null ? null : ok(a - b));
const mul = (a, b) => (a === null || b === null ? null : ok(a * b));
/** Kit.mulDiv64: ⌊a × b / c⌋ over the 128-bit product; fails when c is 0 or the quotient does not fit. */
const mulDiv = (a, b, c) => (a === null || b === null || c === null || c === 0n ? null : ok(a * b / c));
/** Kit.mulDiv64Ceil: ⌈a × b / c⌉. */
const mulDivCeil = (a, b, c) => (a === null || b === null || c === null || c === 0n ? null : ok((a * b + c - 1n) / c));

/** The budget a farm was funded with: rate × (end − start). */
export const budget = (f) => f.rate * (f.end - f.start);
/** The fixed point of the reward per staked unit: S = 2^64 − 1 (the program's `accScale`). */
export const S = U64_MAX;

/** `accrue`: the schedule brought up to slot `now` → { last, accF, accW }, or null where the program would fail.
 * Up to t = min(now, end). With nobody staked the time passes and its reward is released to nobody. Otherwise the
 * schedule released r = rate × (t − last), and the reward per staked unit rises by ⌊r × S / total⌋ / S: its whole
 * part by ⌊r / total⌋, its fraction by ⌊(r mod total) × S / total⌋, with a carry into the whole part. In the
 * program's own 64-bit steps, each failing where its checked arithmetic fails. */
export function accrue(f, now) {
  now = BigInt(now);
  const t = now < f.end ? now : f.end;
  if (t <= f.last) return { last: f.last, accF: f.accF, accW: f.accW };
  if (f.total === 0n) return { last: t, accF: f.accF, accW: f.accW };
  const r = mul(f.rate, t - f.last);
  if (r === null) return null;
  const fr = mulDiv(r % f.total, S, f.total), w = add(f.accW, r / f.total);
  if (fr === null || w === null) return null;
  if (fr >= S - f.accF) { const w1 = add(w, 1n); return w1 === null ? null : { last: t, accF: fr - (S - f.accF), accW: w1 }; }
  return { last: t, accF: f.accF + fr, accW: w };
}
/** `settle`: rewards + ⌊amount × (acc − mark) / S⌋, the difference taken in whole units and fraction as the program
 * takes it; null where the program would fail. `acc`: { accF, accW }. */
export function settle(p, acc) {
  const up = acc.accF >= p.markF, d = sub(sub(acc.accW, p.markW), up ? 0n : 1n);
  const whole = mul(p.amount, d), frac = mulDiv(p.amount, up ? acc.accF - p.markF : S - (p.markF - acc.accF), S);
  return add(p.rewards, add(whole, frac));
}
/** What a Claim sent at slot `now` pays this position: null if the Claim would fail in the arithmetic. */
export function pending(f, p, now) {
  const a = accrue(f, now);
  return a && settle(p, a);
}
/** The farm's record after a Stake of `amount`, a Claim or an Exit at slot `now`, and the position's (`p` null: a new
 * position, which is owed nothing); `paid` is what a Claim pays, `returned` what an Exit returns. null where the
 * program would fail in the arithmetic. Exit reads and computes nothing of the reward state: only total − amount. */
export function apply(op, f, p, now, amount = 0n) {
  if (op === 'exit') {
    const total = sub(f.total, p.amount);
    return total === null ? null : { farm: { ...f, total }, position: { ...p, amount: 0n }, returned: p.amount };
  }
  const a = accrue(f, now), q = p || { amount: 0n, markF: 0n, markW: 0n, rewards: 0n };
  const due = !a ? null : p ? settle(q, a) : 0n;
  if (due === null) return null;
  if (op === 'stake') {
    const am = add(q.amount, BigInt(amount)), total = add(f.total, BigInt(amount));
    return am === null || total === null ? null : { farm: { ...f, ...a, total }, position: { ...q, amount: am, markF: a.accF, markW: a.accW, rewards: due } };
  }
  const paid = add(f.paid, due);
  return paid === null ? null : { farm: { ...f, ...a, paid }, position: { ...q, markF: a.accF, markW: a.accW, rewards: 0n }, paid: due };
}
/** What the schedule has released up to slot `now` (whether or not anybody was staked to receive it). */
export const released = (f, now) => { const t = BigInt(now) < f.end ? BigInt(now) : f.end; return t <= f.start ? 0n : f.rate * (t - f.start); };

// ---------------------------------------------------------------- the superseded programs' records and arithmetic
// The reference farm's earlier programs (devnet: GYHtKD4f…, 8nsfjAc2…) keep a scale and a carry in the farm record
// and a 96-byte position. Their farms still run; the page reads them with these, to show a position and what a
// Claim there pays. Checked against LiteSVM runs of those builds when they were in force (not by today's fixtures).
/** A farm's record (152 bytes), or null if the bytes are not one. */
function legacyDecodeFarm(data) {
  const d = bytes(data);
  if (d.length !== FARM_SIZE || tag(d) !== FARM_MAGIC) return null;
  return { bump: Number(rd64(d, 8)), stakeVault: k58(d, 16), rewardVault: k58(d, 48), rate: rd64(d, 80), start: rd64(d, 88), end: rd64(d, 96), scale: rd64(d, 104),
    last: rd64(d, 112), acc: rd64(d, 120), carry: rd64(d, 128), total: rd64(d, 136), paid: rd64(d, 144) };
}
/** A position's record (96 bytes), or null if the bytes are not one (a new, all-zero position account is not). */
function legacyDecodePosition(data) {
  const d = bytes(data);
  if (d.length !== 96 || tag(d) !== POS_MAGIC) return null;
  return { farm: k58(d, 8), owner: k58(d, 40), amount: rd64(d, 72), mark: rd64(d, 80), rewards: rd64(d, 88) };
}
/** The scale Open gives a farm: ⌊(2^64 − 1) / budget⌋, the largest with budget × scale < 2^64. */
const legacyScaleOf = (b) => U64_MAX / BigInt(b);

/** `accrue`: the schedule brought up to slot `now` → { last, acc, carry }, or null where the program would fail.
 * Up to t = min(now, end). With nobody staked the time passes and its reward is released to nobody. Otherwise
 * r = carry + rate × (t − last) is to share: acc rises by inc = ⌊r × scale / total⌋, which hands the stakers
 * together at most used = ⌈inc × total / scale⌉ ≤ r, and r − used is carried on. */
function legacyAccrue(f, now) {
  now = BigInt(now);
  const t = now < f.end ? now : f.end;
  if (t <= f.last) return { last: f.last, acc: f.acc, carry: f.carry };
  if (f.total === 0n) return { last: t, acc: f.acc, carry: f.carry };
  const r = add(f.carry, mul(f.rate, t - f.last));
  const inc = mulDiv(r, f.scale, f.total);
  const used = mulDivCeil(inc, f.total, f.scale);
  const acc = add(f.acc, inc), carry = sub(r, used);
  return acc === null || carry === null ? null : { last: t, acc, carry };
}
/** `settle`: rewards + ⌊amount × (acc − mark) / scale⌋, or null where the program would fail. */
const legacySettle = (p, acc, scale) => add(p.rewards, mulDiv(p.amount, sub(acc, p.mark), scale));
/** What a Claim sent at slot `now` pays this position: null if the Claim would fail in the arithmetic. */
function legacyPending(f, p, now) {
  const s = legacyAccrue(f, now);
  return s && legacySettle(p, s.acc, f.scale);
}
export const legacy = { POS_SIZE: 96, decodeFarm: legacyDecodeFarm, decodePosition: legacyDecodePosition, pending: legacyPending };
