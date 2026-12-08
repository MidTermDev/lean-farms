// STAND-IN, written by the app builder from DESIGN.md §2.3-§2.5 until the program builder's module lands at this
// path (DESIGN.md §7.4). Same role: encode every market and treasury instruction, decode the three account
// layouts, compute the commitment and read the Submit log. No dependencies (the server and scripts/watch.mjs
// import it too): keys are base58 strings, bytes are Uint8Array, amounts BigInt, times Number.
//
// An instruction comes back as { programId, keys: [{ pubkey, isSigner, isWritable }], data }, the shape of
// @solana/web3.js's TransactionInstruction with strings for keys (the page wraps it, the server serializes it).

export const SYSTEM = "11111111111111111111111111111111";
export const TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
export const TOKEN_2022 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";
export const ATA = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL";
export const NATIVE_MINT = "So11111111111111111111111111111111111111112";

export const CONFIG_SIZE = 160, BOUNTY_SIZE = 448, TREASURY_SIZE = 336;
export const rent = (len) => (128 + len) * 6960;
export const BOUNTY_RENT = rent(BOUNTY_SIZE); // 4,008,960
export const MAGIC = { config: "LPMCONF1", bounty: "LPMBNTY1", treasury: "LPMTRSY1" };
export const OPEN = 1, AWARDED = 2, SOL = 0, LEAN = 1;
export const TWO_YEARS = 63_158_400;
export const SUBMIT_LOG_TAG = 0x4c504d53n; // sol_log_64(0x4c504d53, index, 0, 0, 0)
export const TAGS = ["InitConfig", "SetConfig", "Post", "Submit", "Award", "Veto", "Release", "Refund"];
export const TREASURY_TAGS = ["Init", "Set", "Buyback", "Fund"];
export const ERRORS = {
  1: "NotOpen", 2: "NotAwarded", 3: "TooLate", 4: "TooEarly", 5: "WrongChecker", 6: "WrongAdmin", 7: "WrongAccount",
  8: "BadVault", 9: "BadKind", 10: "BadExpiry", 11: "BadPayee", 12: "BadIndex", 13: "HasSubmissions", 14: "BadConfig",
};

// ------------------------------------------------------------------ bytes, base58, sha256

const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
export function encode58(bytes) {
  let n = 0n, s = "";
  for (const b of bytes) n = n * 256n + BigInt(b);
  while (n > 0n) { s = B58[Number(n % 58n)] + s; n /= 58n; }
  for (const b of bytes) { if (b !== 0) break; s = "1" + s; }
  return s;
}
export function decode58(s) {
  let n = 0n, zeros = 0;
  for (const c of s) { const d = B58.indexOf(c); if (d < 0) throw new Error("not base58"); n = n * 58n + BigInt(d); }
  for (const c of s) { if (c !== "1") break; zeros++; }
  const out = [];
  while (n > 0n) { out.unshift(Number(n & 255n)); n >>= 8n; }
  return Uint8Array.from([...new Array(zeros).fill(0), ...out]);
}
/** A key: base58 of exactly 32 bytes. */
export function isKey(s) {
  if (typeof s !== "string" || !/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(s)) return false;
  try { return decode58(s).length === 32; } catch { return false; }
}
export const key32 = (k) => { const b = typeof k === "string" ? decode58(k) : Uint8Array.from(k); if (b.length !== 32) throw new Error("not a 32-byte key"); return b; };
export const hex = (b) => Array.from(b, (x) => x.toString(16).padStart(2, "0")).join("");
export const unhex = (s) => { if (!/^([0-9a-f]{2})*$/i.test(s)) throw new Error("not hex"); return Uint8Array.from(s.match(/../g) || [], (x) => parseInt(x, 16)); };
const hash32 = (h) => (h == null ? new Uint8Array(32) : typeof h === "string" ? (/^[0-9a-f]{64}$/i.test(h) ? unhex(h) : key32(h)) : key32(h));
const isZero = (b) => b.every((x) => x === 0);
export const concat = (...parts) => { const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0)); let o = 0; for (const p of parts) { out.set(p, o); o += p.length; } return out; };
const ascii = (s) => new TextEncoder().encode(s);
export async function sha256(...parts) { return new Uint8Array(await globalThis.crypto.subtle.digest("SHA-256", concat(...parts))); }
const u64 = (v) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(v), true); return b; };
const u32 = (v) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, Number(v), true); return b; };

// ------------------------------------------------------------------ accounts

const view = (b) => new DataView(b.buffer, b.byteOffset, b.byteLength);
const k = (b, o) => encode58(b.subarray(o, o + 32));
const h = (b, o) => hex(b.subarray(o, o + 32));
const magicOf = (b) => new TextDecoder().decode(b.subarray(0, 8));

/** The market config (160 bytes), or null if the bytes are not one. */
export function decodeConfig(b) {
  b = Uint8Array.from(b);
  if (b.length !== CONFIG_SIZE || magicOf(b) !== MAGIC.config) return null;
  const d = view(b);
  return { admin: k(b, 8), checker: k(b, 40), feeVault: k(b, 72), leanMint: k(b, 104), leanDecimals: b[136],
    delay: Number(d.getBigUint64(144, true)), grace: Number(d.getBigUint64(152, true)) };
}

/** A bounty (448 bytes), or null if the bytes are not an initialized one. Zero keys and hashes come back null. */
export function decodeBounty(b, address = null) {
  b = Uint8Array.from(b);
  if (b.length !== BOUNTY_SIZE || magicOf(b) !== MAGIC.bounty) return null;
  const d = view(b), key = (o) => (isZero(b.subarray(o, o + 32)) ? null : k(b, o)), hh = (o) => (isZero(b.subarray(o, o + 32)) ? null : h(b, o));
  return {
    address, state: b[8], kind: b[9], vaultBump: b[10], submissions: d.getUint32(12, true),
    config: k(b, 16), sponsor: k(b, 48), refundTo: k(b, 80), vault: key(112), feeVault: key(144),
    base: d.getBigUint64(176, true), expiry: Number(d.getBigUint64(184, true)), grace: Number(d.getBigUint64(192, true)),
    delay: Number(d.getBigUint64(200, true)), programId: key(208), buildHash: hh(240), statementHash: h(b, 272), envHash: h(b, 304),
    winner: key(336), commitment: hh(368), verdictHash: hh(400), awardTime: Number(d.getBigUint64(432, true)), awardIndex: d.getUint32(440, true),
  };
}

/** A bounty's 448 bytes from its fields (the inverse of decodeBounty): fixtures and tests. */
export function encodeBounty(f) {
  const b = new Uint8Array(BOUNTY_SIZE), d = view(b), put = (o, v) => b.set(hash32(v), o);
  b.set(ascii(MAGIC.bounty), 0);
  b[8] = f.state ?? OPEN; b[9] = f.kind ?? SOL; b[10] = f.vaultBump ?? 0; d.setUint32(12, f.submissions ?? 0, true);
  put(16, f.config); put(48, f.sponsor); put(80, f.refundTo ?? f.sponsor); put(112, f.vault); put(144, f.feeVault);
  d.setBigUint64(176, BigInt(f.base ?? BOUNTY_RENT), true); d.setBigUint64(184, BigInt(f.expiry), true);
  d.setBigUint64(192, BigInt(f.grace ?? 0), true); d.setBigUint64(200, BigInt(f.delay ?? 0), true);
  put(208, f.programId); put(240, f.buildHash); put(272, f.statementHash); put(304, f.envHash);
  put(336, f.winner); put(368, f.commitment); put(400, f.verdictHash);
  d.setBigUint64(432, BigInt(f.awardTime ?? 0), true); d.setUint32(440, f.awardIndex ?? 0, true);
  return b;
}
export function encodeConfig(f) {
  const b = new Uint8Array(CONFIG_SIZE), d = view(b);
  b.set(ascii(MAGIC.config), 0); b.set(key32(f.admin), 8); b.set(key32(f.checker), 40); b.set(key32(f.feeVault), 72); b.set(key32(f.leanMint), 104);
  b[136] = f.leanDecimals ?? 6; d.setBigUint64(144, BigInt(f.delay), true); d.setBigUint64(152, BigInt(f.grace), true);
  return b;
}

/** The treasury config (336 bytes), or null. */
export function decodeTreasury(b) {
  b = Uint8Array.from(b);
  if (b.length !== TREASURY_SIZE || magicOf(b) !== MAGIC.treasury) return null;
  const d = view(b), n = (o) => d.getBigUint64(o, true);
  return { admin: k(b, 8), buybackAuthority: k(b, 40), marketProgram: k(b, 72), ammProgram: k(b, 104), pool: k(b, 136), wsol: k(b, 168),
    leanAcct: k(b, 200), leanMint: k(b, 232), authBump: b[264], leanDecimals: b[265], base: n(272), maxIn: n(280),
    interval: Number(n(288)), lastBuyback: Number(n(296)), marketConfig: k(b, 304) };
}
export function encodeTreasury(f) {
  const b = new Uint8Array(TREASURY_SIZE), d = view(b);
  b.set(ascii(MAGIC.treasury), 0);
  for (const [o, v] of [[8, f.admin], [40, f.buybackAuthority], [72, f.marketProgram], [104, f.ammProgram], [136, f.pool], [168, f.wsol], [200, f.leanAcct], [232, f.leanMint], [304, f.marketConfig]]) b.set(key32(v), o);
  b[264] = f.authBump ?? 255; b[265] = f.leanDecimals ?? 6;
  d.setBigUint64(272, BigInt(f.base), true); d.setBigUint64(280, BigInt(f.maxIn), true); d.setBigUint64(288, BigInt(f.interval), true); d.setBigUint64(296, BigInt(f.lastBuyback ?? 0), true);
  return b;
}

/** create_program_address(seeds ‖ [bump], program) for the seeds `[tag u32, key 32, bump]` lean-svm signs with.
 * No curve check: used only with a bump the program itself recorded (the bounty's vault_bump, the treasury's auth_bump). */
export async function pdaWithBump(tag, key, bump, program) {
  return encode58(await sha256(ascii(tag), key32(key), Uint8Array.of(bump), key32(program), ascii("ProgramDerivedAddress")));
}
export const vaultAuthOf = (bounty, bump, program) => pdaWithBump("vlt1", bounty, bump, program);
export const treasuryAuthOf = (tconfig, bump, program) => pdaWithBump("trs1", tconfig, bump, program);

// ------------------------------------------------------------------ the commitment and the Submit log

/** sha256("lpm-commit-v1" ‖ bounty ‖ payee ‖ sha256(archive)): hex. */
export async function commitment(bounty, payee, archiveSha256) {
  return hex(await sha256(ascii("lpm-commit-v1"), key32(bounty), key32(payee), hash32(archiveSha256)));
}

/** The indices that Submit logged in a transaction's log messages (in order): each "Program log: 0x4c504d53, 0x7, ...". */
export function submitIndices(logs) {
  const out = [];
  for (const line of logs || []) {
    const m = /^Program log: 0x([0-9a-f]+), 0x([0-9a-f]+), 0x0, 0x0, 0x0$/.exec(line);
    if (m && BigInt("0x" + m[1]) === SUBMIT_LOG_TAG) out.push(Number(BigInt("0x" + m[2])));
  }
  return out;
}

// ------------------------------------------------------------------ instructions

const acc = (pubkey, isSigner = false, isWritable = false) => ({ pubkey, isSigner, isWritable });
const mk = (programId, keys, ...data) => ({ programId, keys, data: concat(...data) });

export const ix = {
  initConfig: ({ program, admin, config, checker, feeVault, leanMint, delay, grace }) =>
    mk(program, [acc(admin, true, true), acc(config, true, true), acc(checker), acc(feeVault), acc(leanMint)], [0], u64(delay), u64(grace)),
  setConfig: ({ program, admin, config, newAdmin, checker, feeVault, delay, grace }) =>
    mk(program, [acc(admin, true, true), acc(config, false, true), acc(newAdmin), acc(checker), acc(feeVault)], [1], u64(delay), u64(grace)),
  /** Post: kind 0 SOL (sponsor, bounty, config) or 1 $LEAN (adds refundTo, vault, vaultAuth, the System program). */
  post: ({ program, kind, sponsor, bounty, config, refundTo, vault, vaultAuth, bump = 0, expiry, programId, buildHash, statementHash, envHash }) =>
    mk(program, [acc(sponsor, true, true), acc(bounty, true, true), acc(config),
      ...(kind === LEAN ? [acc(refundTo), acc(vault), acc(vaultAuth, false, true), acc(SYSTEM)] : [])],
    [2, kind, bump], u64(expiry), hash32(programId), hash32(buildHash), hash32(statementHash), hash32(envHash)),
  submit: ({ program, prover, bounty, payee, commitment }) =>
    mk(program, [acc(prover, true, true), acc(bounty, false, true), acc(payee)], [3], hash32(commitment)),
  award: ({ program, checker, config, bounty, payee, index, commitment, verdictHash }) =>
    mk(program, [acc(checker, true, true), acc(config), acc(bounty, false, true), acc(payee)], [4], u32(index), hash32(commitment), hash32(verdictHash)),
  veto: ({ program, admin, config, bounty }) => mk(program, [acc(admin, true, true), acc(config), acc(bounty, false, true)], [5]),
  /** Release (anyone), from the decoded bounty `b`; $LEAN needs the mint (config.leanMint) and vaultAuth. */
  release: ({ program, b, mint, vaultAuth }) =>
    mk(program, b.kind === LEAN
      ? [acc(b.address, false, true), acc(b.winner, false, true), acc(b.sponsor, false, true), acc(b.vault, false, true), acc(vaultAuth), acc(mint), acc(TOKEN_2022)]
      : [acc(b.address, false, true), acc(b.winner, false, true), acc(b.feeVault, false, true), acc(b.sponsor, false, true)], [6]),
  /** Refund: an expiry refund by anyone, or a cancel (`cancel: true`: the sponsor signs). */
  refund: ({ program, b, mint, vaultAuth, cancel = false }) =>
    mk(program, b.kind === LEAN
      ? [acc(b.address, false, true), acc(b.sponsor, cancel, true), acc(b.refundTo, false, true), acc(b.vault, false, true), acc(vaultAuth), acc(mint), acc(TOKEN_2022)]
      : [acc(b.address, false, true), acc(b.sponsor, cancel, true)], [7]),
};

export const treasuryIx = {
  /** Buyback (DESIGN §2.5): `t` the decoded treasury config, `pool` the AMM pool's vaults and authority. */
  buyback: ({ program, tconfig, t, auth, ammAuth, vaultIn, vaultOut, amount, minOut }) =>
    mk(program, [acc(t.buybackAuthority, true, true), acc(tconfig, false, true), acc(auth), acc(t.wsol, false, true), acc(t.leanAcct, false, true),
      acc(t.ammProgram), acc(t.pool, false, true), acc(ammAuth), acc(NATIVE_MINT), acc(t.leanMint), acc(vaultIn, false, true), acc(vaultOut, false, true),
      acc(TOKEN), acc(TOKEN_2022)], [2], u64(amount), u64(minOut)),
  fund: ({ program, tconfig, t, auth, bounty, vault, amount }) =>
    mk(program, [acc(t.admin, true, true), acc(tconfig), acc(auth), acc(t.leanAcct, false, true), acc(bounty), acc(vault, false, true), acc(t.leanMint), acc(TOKEN_2022)], [3], u64(amount)),
};

/** A market instruction's data and account keys (base58, in order) read back: { name, ...fields, accounts }. Null if
 * the data is not one of the eight. */
export function decodeIx(data, keys) {
  const b = Uint8Array.from(data), d = view(b), tag = b[0];
  const len = [17, 17, 139, 33, 69, 1, 1, 1][tag];
  if (len == null || b.length !== len) return null;
  const name = TAGS[tag], a = (...names) => Object.fromEntries(names.map((n, i) => [n, keys[i] ?? null]));
  switch (tag) {
    case 0: return { name, delay: Number(d.getBigUint64(1, true)), grace: Number(d.getBigUint64(9, true)), accounts: a("admin", "config", "checker", "feeVault", "leanMint") };
    case 1: return { name, delay: Number(d.getBigUint64(1, true)), grace: Number(d.getBigUint64(9, true)), accounts: a("admin", "config", "newAdmin", "checker", "feeVault") };
    case 2: {
      const kind = b[1], z = (o) => (isZero(b.subarray(o, o + 32)) ? null : h(b, o));
      return { name, kind, bump: b[2], expiry: Number(d.getBigUint64(3, true)), programId: isZero(b.subarray(11, 43)) ? null : k(b, 11),
        buildHash: z(43), statementHash: h(b, 75), envHash: h(b, 107),
        accounts: kind === LEAN ? a("sponsor", "bounty", "config", "refundTo", "vault", "vaultAuth", "system") : a("sponsor", "bounty", "config") };
    }
    case 3: return { name, commitment: h(b, 1), accounts: a("prover", "bounty", "payee") };
    case 4: return { name, index: d.getUint32(1, true), commitment: h(b, 5), verdictHash: h(b, 37), accounts: a("checker", "config", "bounty", "payee") };
    case 5: return { name, accounts: a("admin", "config", "bounty") };
    case 6: return { name, accounts: keys.length >= 7 ? a("bounty", "winner", "sponsor", "vault", "vaultAuth", "mint", "tokenProgram") : a("bounty", "winner", "feeVault", "sponsor") };
    case 7: return { name, accounts: keys.length >= 7 ? a("bounty", "sponsor", "refundTo", "vault", "vaultAuth", "mint", "tokenProgram") : a("bounty", "sponsor") };
  }
  return null;
}

/** A treasury instruction read back (Buyback and Fund; Init and Set by name only). */
export function decodeTreasuryIx(data, keys) {
  const b = Uint8Array.from(data), d = view(b), name = TREASURY_TAGS[b[0]];
  if (!name) return null;
  if (b[0] === 2 && b.length === 17) return { name, amount: d.getBigUint64(1, true), minOut: d.getBigUint64(9, true), accounts: { authority: keys[0], tconfig: keys[1], leanAcct: keys[4] } };
  if (b[0] === 3 && b.length === 9) return { name, amount: d.getBigUint64(1, true), accounts: { admin: keys[0], bounty: keys[4], vault: keys[5] } };
  return { name, accounts: {} };
}

/** SOL payout split at Release: the fee is ⌊a/20⌋, the winner gets the rest. */
export const split = (a) => { a = BigInt(a); const fee = a / 20n; return { winner: a - fee, fee }; };

/** A failed transaction's custom error, by name, when the market raised it. */
export function explainError(err) {
  const c = err?.InstructionError?.[1]?.Custom;
  return c != null && ERRORS[c] ? ERRORS[c] : null;
}
