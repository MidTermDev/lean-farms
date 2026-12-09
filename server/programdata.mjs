// What a program account says about itself (DESIGN.md §9.2), and the one rule by which program bytes on chain are
// compared with a pinned build (§3.3): shared by the backend's directory (programs.mjs) and the checker's preflight
// (checker/sign.mjs). Pure functions and one reader over a JSON-RPC `call(method, params)`; Node, no dependencies.

import { createHash } from "node:crypto";

export const LOADERS = {
  BPFLoaderUpgradeab1e11111111111111111111111: "upgradeable",
  BPFLoader2111111111111111111111111111111111: "v2",
  BPFLoader1111111111111111111111111111111111: "v1",
  LoaderV411111111111111111111111111111111111: "v4",
  NativeLoader1111111111111111111111111111111: "native",
};
export const UPGRADEABLE = "BPFLoaderUpgradeab1e11111111111111111111111";
export const PROGRAMDATA_HEADER = 45, V4_HEADER = 48;
const MAX_PROGRAM = 16 << 20;

const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
function b58(bytes) {
  let n = 0n, s = "";
  for (const x of bytes) n = (n << 8n) | BigInt(x);
  while (n > 0n) { s = B58[Number(n % 58n)] + s; n /= 58n; }
  for (const x of bytes) { if (x) break; s = "1" + s; }
  return s;
}

// ------------------------------------------------------------------ the build-match rule

/** The bytes without their trailing zeros. */
export function trimZeros(bytes) {
  let n = bytes.length;
  while (n > 0 && bytes[n - 1] === 0) n--;
  return bytes.subarray(0, n);
}
/** { sha256 (of the bytes with trailing zeros trimmed), length (trimmed), size (as stored) }. */
export function digest(bytes) {
  const t = trimZeros(bytes);
  return { sha256: createHash("sha256").update(t).digest("hex"), length: t.length, size: bytes.length };
}
/** Is the program on chain this build? The rule of §3.3: the program's bytes are the build's, followed by zeros
 * only (an account is allocated larger than the file; solana-verify's hash drops the zeros, this keeps the length
 * test). Stated over digests, so that neither side has to keep the other's bytes. */
export const digestsMatch = (chain, build) => !!chain && !!build && chain.sha256 === build.sha256 && chain.length === build.length && chain.size >= build.size;
export const bytesMatch = (chainBytes, so) => digestsMatch(digest(chainBytes), digest(so));

// ------------------------------------------------------------------ parsing

/** A program-data account of the upgradeable loader: a 4-byte tag (3), the slot of the last deployment (8 bytes),
 * an option byte and 32 bytes of upgrade authority; the program follows at byte 45. null: not such an account
 * (closed, or something else). */
export function parseProgramData(data) {
  if (!data || data.length < PROGRAMDATA_HEADER || data.readUInt32LE(0) !== 3) return null;
  const opt = data[12];
  if (opt > 1) return null;
  return { slot: Number(data.readBigUInt64LE(4)), authority: opt === 1 ? b58(data.subarray(13, 45)) : null };
}
/** A program account of the upgradeable loader: tag 2, then its program-data address. */
export function parseProgramAccount(data) {
  if (!data || data.length < 36 || data.readUInt32LE(0) !== 2) return null;
  return { programdata: b58(data.subarray(4, 36)) };
}
/** A loader-v4 program: slot (8), authority or next version (32), status (8: 0 retracted, 1 deployed, 2 finalized). */
export function parseV4(data) {
  if (!data || data.length < V4_HEADER) return null;
  const status = data.readBigUInt64LE(40);
  if (status > 2n) return null;
  return { slot: Number(data.readBigUInt64LE(0)), key: b58(data.subarray(8, 40)), status: ["retracted", "deployed", "finalized"][Number(status)] };
}

/** The facts of a program from its accounts (each { owner, executable, data: Buffer } or null; `data` may be only
 * the head of the account). `frozen` is one of
 *   "frozen"       no one can change the code: the upgradeable loader with no authority, loader v1/v2, v4 finalized
 *   "upgradeable"  `authority` can replace the code
 *   "closed"       the program's code was closed (upgradeable loader): it cannot run, nor be deployed again
 *   "unknown"      not decided here: a built-in program, loader v4 retracted, an account this does not understand
 * and `program: false` says the account is not a program at all. */
export function factsOf(account, programdataAccount = null) {
  const base = { program: true, loader: null, frozen: "unknown", authority: null, last_deploy_slot: null, programdata: null, note: null };
  if (!account) return { ...base, program: false, note: "no such account" };
  const loader = LOADERS[account.owner];
  if (!loader) return { ...base, program: false, note: "not owned by a program loader" };
  base.loader = loader;
  if (loader === "native") return account.executable ? { ...base, note: "built into the validator: it changes with the cluster's software" } : { ...base, program: false, note: "not executable" };
  if (loader === "v1" || loader === "v2") return account.executable ? { ...base, frozen: "frozen", note: "this loader has no upgrade instruction" } : { ...base, program: false, note: "not executable (a buffer never finalized)" };
  if (loader === "v4") {
    const v = parseV4(account.data);
    if (!v) return { ...base, note: "a loader-v4 account that could not be read" };
    if (v.status === "finalized") return { ...base, frozen: "frozen", last_deploy_slot: v.slot, note: "finalized (loader v4)" };
    if (v.status === "deployed") return { ...base, frozen: "upgradeable", authority: v.key, last_deploy_slot: v.slot };
    return { ...base, authority: v.key, last_deploy_slot: v.slot, note: "retracted (loader v4): not deployed now" };
  }
  const p = parseProgramAccount(account.data);
  if (!p) return { ...base, program: false, note: "an account of the upgradeable loader that is not a program (a buffer, or program data)" };
  base.programdata = p.programdata;
  if (!account.executable) return { ...base, program: false, note: "not executable" };
  const d = programdataAccount && programdataAccount.owner === UPGRADEABLE ? parseProgramData(programdataAccount.data) : null;
  if (!d) return { ...base, frozen: "closed", note: "its program-data account is closed" };
  return { ...base, frozen: d.authority ? "upgradeable" : "frozen", authority: d.authority, last_deploy_slot: d.slot };
}

// ------------------------------------------------------------------ reading

const acct = (v) => (v ? { owner: v.owner, executable: !!v.executable, data: Buffer.from(v.data[0], "base64"), size: v.space ?? null } : null);

/** Reads a program: its facts, and the digest of its code. `known` (an earlier answer) saves the large read when
 * the last-deploy slot and the program-data address have not changed (code changes only by a deployment, which
 * sets the slot). Returns the facts with `code: { sha256, length, size } | null` and `bytes` (a Buffer) when the
 * code was read this time and `keep` asks for it. `code: false`: the facts only (no code is read). */
export async function readProgram(call, address, { commitment = "confirmed", known = null, keep = false, code: wantCode = true, onBytes = null } = {}) {
  const get = async (a, slice) => acct((await call("getAccountInfo", [a, { encoding: "base64", commitment, ...(slice && { dataSlice: slice }) }]))?.value);
  const head = await get(address, { offset: 0, length: 64 });
  let f = factsOf(head), code = null, bytes = null;
  const same = (g) => known?.code && known.loader === g.loader && known.programdata === g.programdata && known.last_deploy_slot === g.last_deploy_slot && known.frozen !== "closed";
  if (f.loader === "upgradeable" && f.programdata) {
    const pd = f.programdata;
    f = factsOf(head, await get(pd, { offset: 0, length: PROGRAMDATA_HEADER }));
    if (f.frozen !== "closed" && wantCode) {
      if (same(f) && !keep) code = known.code;
      else {
        const full = await get(pd);
        f = factsOf(head, full); // the header as it is in the same read as the code
        if (f.frozen !== "closed" && full.data.length <= MAX_PROGRAM) { bytes = full.data.subarray(PROGRAMDATA_HEADER); code = digest(bytes); }
      }
    }
  } else if (wantCode && f.program && ["v1", "v2", "v4"].includes(f.loader)) {
    if (same(f) && !keep) code = known.code;
    else {
      const full = await get(address);
      f = factsOf(full);
      if (f.program && full.data.length <= MAX_PROGRAM) { bytes = full.data.subarray(f.loader === "v4" ? V4_HEADER : 0); code = digest(bytes); }
    }
  }
  // `onBytes` sees the code whenever it was read this time (what a scan of it gives is kept with the facts)
  const extra = bytes && onBytes ? onBytes(bytes) : undefined;
  return { ...f, code, ...(extra !== undefined && { scan: extra }), ...(keep && { bytes }) };
}

/** The checker's chain comparison at preflight (§3.4): "match", "differs" (a program is there and is not the
 * build, or is closed, or is not a program), or "not_checked" (the read failed). */
export async function chainMatch(call, program, so) {
  try {
    const p = await readProgram(call, program, { keep: true });
    return p.bytes && bytesMatch(p.bytes, so) ? "match" : "differs";
  } catch { return "not_checked"; }
}

// ------------------------------------------------------------------ what a frozen program still depends on (§9.9)

/** Programs whose addresses a build is searched for (a called program's address is usually a constant of the
 * caller). The System program (32 zero bytes) cannot be searched for, and is built in. */
export const WELL_KNOWN = {
  TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA: "SPL Token",
  TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb: "Token-2022",
  ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL: "Associated Token Account",
  MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr: "Memo",
  Stake11111111111111111111111111111111111111: "Stake",
  metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s: "Metaplex Token Metadata",
};
function b58d(s) {
  let n = 0n;
  for (const c of s) { const i = B58.indexOf(c); if (i < 0) return null; n = n * 58n + BigInt(i); }
  const out = Buffer.alloc(32);
  for (let i = 31; i >= 0; i--) { out[i] = Number(n & 255n); n >>= 8n; }
  return n === 0n ? out : null;
}
const CPI_HASHES = [0xa22b9c85, 0xd7449092]; // sol_invoke_signed_c, sol_invoke_signed_rust
/** A scan of a program's bytes: does it make cross-program calls (the system call's name among its symbols, or a
 * call instruction with the system call's number), and which of `candidates` (base58 addresses) appear in it as 32
 * bytes. A scan, not a proof: a program can also build an address while it runs. */
export function scanBuild(bytes, candidates = Object.keys(WELL_KNOWN)) {
  let cpi = bytes.includes("sol_invoke_signed");
  for (let o = 0; !cpi && o + 8 <= bytes.length; o += 8) if (bytes[o] === 0x85 && CPI_HASHES.includes(bytes.readUInt32LE(o + 4))) cpi = true;
  const names = [];
  for (const a of candidates) { const k = b58d(a); if (k && !k.every((x) => x === 0) && bytes.includes(k)) names.push(a); }
  return { cpi, names };
}

export const TOKEN_PROGRAMS = { TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA: "token", TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb: "token-2022" };
const EXTENSIONS = { 1: "transfer fee", 3: "mint close authority", 4: "confidential transfers", 6: "default account state", 9: "non-transferable", 10: "interest-bearing", 12: "permanent delegate",
  14: "transfer hook", 16: "confidential transfer fee", 18: "metadata pointer", 19: "token metadata", 20: "group pointer", 21: "group", 22: "member pointer", 23: "member", 25: "scaled amount", 26: "pausable" };
/** Extensions through which someone other than the holder can take, block or shrink a holding. */
export const RISKY_EXTENSIONS = ["transfer fee", "default account state", "non-transferable", "permanent delegate", "transfer hook", "confidential transfer fee", "pausable", "mint close authority"];
/** A token mint ({ owner, data }): its mint authority (who can make more), its freeze authority (who can freeze any
 * account holding it), supply, decimals and, under Token-2022, its extensions by name. null: not a mint. */
export function parseMint(account) {
  const program = account && TOKEN_PROGRAMS[account.owner], d = account?.data;
  if (!program || !d || d.length < 82 || d[45] !== 1) return null;
  if (program === "token" ? d.length !== 82 : !(d.length === 82 || (d.length > 165 && d[165] === 1))) return null;
  const opt = (o) => { const t = d.readUInt32LE(o); return t === 1 ? b58(d.subarray(o + 4, o + 36)) : t === 0 ? null : undefined; };
  const mint_authority = opt(0), freeze_authority = opt(46);
  if (mint_authority === undefined || freeze_authority === undefined) return null;
  const extensions = [];
  for (let o = 166; program === "token-2022" && o + 4 <= d.length;) {
    const type = d.readUInt16LE(o), len = d.readUInt16LE(o + 2);
    if (type === 0) break;
    extensions.push(EXTENSIONS[type] || `extension ${type}`);
    o += 4 + len;
  }
  return { program, mint_authority, freeze_authority, supply: d.readBigUInt64LE(36).toString(), decimals: d[44], extensions };
}
