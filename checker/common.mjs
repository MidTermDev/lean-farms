// Shared pieces of the checker (DESIGN.md §3): hashes, base58, the archive and package rules (archives are read in
// memory, never extracted by tar), the statement lint, the commitment, records and their signature, the Award
// transaction, Solana RPC, the internal API client (§5.4) and the sandbox runner. Node, no dependencies.
// CLI: node common.mjs unpack-package|unpack-archive FILE.tar.gz DIR | statement-hash DIR | lint DIR | keygen FILE
import { createHash, createPrivateKey, createPublicKey, sign as edSign, verify as edVerify, randomBytes } from 'node:crypto';
import { gunzipSync } from 'node:zlib';
import { spawnSync } from 'node:child_process';
import { readFileSync, writeFileSync, mkdirSync, readdirSync, statSync, lstatSync, existsSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

export const HERE = dirname(fileURLToPath(import.meta.url));
export const sha256 = (b) => createHash('sha256').update(b).digest();
export const hex = (b) => Buffer.from(b).toString('hex');
export const fail = (msg) => { throw new Error(msg); };

// ---- base58 ----
const B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
export function b58enc(buf) {
  let n = BigInt('0x' + (hex(buf) || '0')), s = '';
  while (n > 0n) { s = B58[Number(n % 58n)] + s; n /= 58n; }
  for (const x of buf) { if (x) break; s = '1' + s; }
  return s;
}
export function b58dec(s, len = 32) {
  let n = 0n;
  for (const c of s) { const i = B58.indexOf(c); if (i < 0) fail(`bad base58: ${s}`); n = n * 58n + BigInt(i); }
  let h = n ? n.toString(16) : ''; if (h.length % 2) h = '0' + h;
  let out = Buffer.from(h, 'hex'); let z = 0; for (const c of s) { if (c !== '1') break; z++; }
  out = Buffer.concat([Buffer.alloc(z), out]);
  if (len && out.length !== len) fail(`base58 is not ${len} bytes: ${s}`);
  return out;
}

// ---- tar.gz, read in memory ----
// Returns [{path, data}] for regular files; directories are skipped; any other entry type (links, devices, GNU long
// names) is refused. pax 'x' headers may only rename the next entry; 'g' headers are ignored.
export function readTarGz(buf, { maxPacked, maxUnpacked, maxFiles }) {
  if (buf.length > maxPacked) fail(`archive larger than ${maxPacked} bytes`);
  let tar;
  try { tar = gunzipSync(buf, { maxOutputLength: maxUnpacked }); } catch (e) { fail(`not a gzip archive within ${maxUnpacked} bytes: ${e.code || e.message}`); }
  const files = []; let off = 0, pax = null;
  const str = (o, n) => { const s = tar.subarray(o, o + n); const z = s.indexOf(0); return (z < 0 ? s : s.subarray(0, z)).toString('utf8'); };
  while (off + 512 <= tar.length) {
    const h = tar.subarray(off, off + 512);
    if (h.every((x) => x === 0)) break;
    let sum = 0; for (let i = 0; i < 512; i++) sum += i >= 148 && i < 156 ? 32 : h[i];
    if (parseInt(str(off + 148, 8).trim(), 8) !== sum) fail('bad tar header checksum');
    const size = parseInt(str(off + 124, 12).trim() || '0', 8), type = String.fromCharCode(h[156] || 48);
    if (!(size >= 0) || off + 512 + size > tar.length) fail('truncated tar entry');
    const prefix = str(off + 257, 6).startsWith('ustar') ? str(off + 345, 155) : '';
    let path = (prefix ? prefix + '/' : '') + str(off, 100);
    const data = tar.subarray(off + 512, off + 512 + size);
    off += 512 + Math.ceil(size / 512) * 512;
    if (type === 'x') { pax = /(?:^|\n)\d+ path=([^\n]*)\n/.exec(data.toString('utf8'))?.[1] ?? null; if (/(?:^|\n)\d+ linkpath=/.test(data.toString('utf8'))) fail('link in archive'); continue; }
    if (type === 'g') continue;
    if (pax !== null) { path = pax; pax = null; }
    path = path.replace(/^(\.\/)+/, '');
    if (type === '5') { if (path !== '' && path !== './') files.push({ path: path.replace(/\/$/, ''), dir: true }); continue; }
    if (type !== '0') fail(`not a regular file: ${path} (type ${type})`);
    files.push({ path, data: Buffer.from(data) });
    if (files.length > maxFiles) fail(`more than ${maxFiles} entries`);
  }
  return files;
}

// §3.2 submission archive: Solution.lean and Solution/**/*.lean only.
export const archiveFiles = (buf) => checkArchive(readTarGz(buf, { maxPacked: 10 << 20, maxUnpacked: 50 << 20, maxFiles: 500 }));
export function checkArchive(ents) {
  const out = [];
  for (const e of ents) {
    if (e.dir) { if (!/^Solution(\/[A-Za-z0-9_]+)*$/.test(e.path)) fail(`directory not allowed: ${e.path}`); continue; }
    if (!/^Solution(\/[A-Za-z0-9_]+)*\.lean$/.test(e.path)) fail(`file not allowed: ${e.path}`);
    out.push(e);
  }
  if (!out.some((e) => e.path === 'Solution.lean')) fail('no Solution.lean');
  return uniq(out);
}
// §3.2 statement package: Bounty.lean, Bounty/**/*.lean, program.so, README.md, bounty.json (nothing else).
export const packageFiles = (buf) => checkPackage(readTarGz(buf, { maxPacked: 5 << 20, maxUnpacked: 50 << 20, maxFiles: 500 }));
export function checkPackage(ents) {
  const out = [];
  for (const e of ents) {
    if (e.dir) { if (!/^Bounty(\/[A-Za-z0-9_]+)*$/.test(e.path)) fail(`directory not allowed: ${e.path}`); continue; }
    if (!/^(Bounty(\/[A-Za-z0-9_]+)*\.lean|program\.so|README\.md|bounty\.json)$/.test(e.path)) fail(`file not allowed: ${e.path}`);
    out.push(e);
  }
  for (const f of ['Bounty.lean', 'README.md', 'bounty.json']) if (!out.some((e) => e.path === f)) fail(`missing ${f}`);
  bountyJson(out);
  return uniq(out);
}
// A package or archive given as a .tar.gz file or (local-check) a directory.
export const readPackage = (p) => statSync(p).isDirectory() ? checkPackage(dirFiles(p)) : packageFiles(readFileSync(p));
export const readArchive = (p) => statSync(p).isDirectory() ? checkArchive(dirFiles(p)) : archiveFiles(readFileSync(p));
function uniq(files) {
  const seen = new Set();
  for (const f of files) { if (seen.has(f.path)) fail(`duplicate entry: ${f.path}`); seen.add(f.path); }
  return files;
}
export function writeFiles(dir, files) {
  for (const f of files) { mkdirSync(join(dir, dirname(f.path)), { recursive: true }); writeFileSync(join(dir, f.path), f.data, { flag: 'wx' }); }
}
// Regular files of a directory (refusing anything else), as [{path, data}].
export function dirFiles(dir, rel = '') {
  const out = [];
  for (const n of readdirSync(join(dir, rel)).sort()) {
    const p = rel ? `${rel}/${n}` : n, st = lstatSync(join(dir, p));
    if (st.isDirectory()) out.push(...dirFiles(dir, p));
    else if (st.isFile()) out.push({ path: p, data: readFileSync(join(dir, p)) });
    else fail(`not a regular file: ${p}`);
  }
  return out;
}
// statement_hash: sha256 of "<sha256 hex>  <path>\n" lines sorted by path bytes.
export function manifestHash(files) {
  const lines = files.map((f) => [Buffer.from(f.path), `${hex(sha256(f.data))}  ${f.path}\n`]);
  lines.sort((a, b) => Buffer.compare(a[0], b[0]));
  return hex(sha256(Buffer.from(lines.map((l) => l[1]).join(''))));
}
export function bountyJson(files) {
  let j; try { j = JSON.parse(files.find((f) => f.path === 'bounty.json').data.toString('utf8')); } catch { fail('bounty.json is not JSON'); }
  const keys = ['version', 'env', 'cluster', 'program', 'verify', 'campaign'];
  if (typeof j !== 'object' || !j || Object.keys(j).some((k) => !keys.includes(k))) fail(`bounty.json keys are ${keys.join(', ')}`);
  if (j.version !== 1 || typeof j.env !== 'string' || !['mainnet-beta', 'devnet'].includes(j.cluster)) fail('bounty.json: version 1, env, cluster mainnet-beta|devnet');
  if (j.program !== null) b58dec(String(j.program));
  if (j.verify !== null && (typeof j.verify?.repo !== 'string' || typeof j.verify?.commit !== 'string')) fail('bounty.json: verify is {repo, commit} or null');
  if (!(j.campaign === null || typeof j.campaign === 'string')) fail('bounty.json: campaign is a string or null');
  return j;
}

// ---- the statement lint (§3.2), token level ----
const REFUSED = new Set(('axiom axioms opaque unsafe partial sorry admit native_decide native ofReduceBool ofReduceNat trustCompiler ' +
  'macro macro_rules syntax notation infix infixl infixr prefix postfix elab elab_rules term_elab command_elab ' +
  'initialize builtin_initialize run_cmd run_elab run_meta run_tac by_elab attribute declare_syntax_cat extern ' +
  'implemented_by export init addDecl addDeclWithoutChecking skipKernelTC debug unsafeCast implementedBy ' +
  'register_option register_builtin_option register_simp_attr register_label_attr add_decl_doc simproc dsimproc ' +
  'simproc_decl builtin_simproc seal unseal prelude meta module evalExpr').split(' '));
const ATTRS = new Set('simp reducible irreducible semireducible inline noinline specialize ext grind instance local scoped'.split(' '));
const IMPORTS = /^(Init|Std(\..+)?|Kit(\..+)?|Spec(\..+)?|LeanSVM(\..+)?|Bounty(\..+)?)$/;
const OPTIONS = new Set(['maxHeartbeats', 'maxRecDepth']);
// Comments and string/char literals become spaces (line numbers kept).
function blank(src) {
  let out = '', i = 0, depth = 0;
  const sp = (s) => s.replace(/[^\n]/g, ' ');
  while (i < src.length) {
    if (depth) { if (src.startsWith('-/', i)) { depth--; out += '  '; i += 2; } else if (src.startsWith('/-', i)) { depth++; out += '  '; i += 2; } else { out += src[i] === '\n' ? '\n' : ' '; i++; } continue; }
    if (src.startsWith('/-', i)) { depth = 1; out += '  '; i += 2; continue; }
    if (src.startsWith('--', i)) { const j = src.indexOf('\n', i); const e = j < 0 ? src.length : j; out += sp(src.slice(i, e)); i = e; continue; }
    if (src[i] === '"') { let j = i + 1; while (j < src.length && src[j] !== '"') j += src[j] === '\\' ? 2 : 1; out += ' ' + sp(src.slice(i + 1, j)) + ' '; i = j + 1; continue; }
    const m = /^'(\\.[^']*|[^\\'])'/u.exec(src.slice(i, i + 12));
    if (m && !/[\p{L}\p{N}_'!?.]/u.test(src[i - 1] ?? ' ')) { out += sp(m[0]); i += m[0].length; continue; }
    out += src[i]; i++;
  }
  return out;
}
export function lint(src) {
  const errs = [], s = blank(src);
  const line = (k) => s.slice(0, k).split('\n').length;
  if (/[\u0000-\u0008\u000b-\u001f\u007f‪-‮⁦-⁩​-‏]/.test(src)) errs.push('control or bidirectional characters');
  if (/`/.test(s)) errs.push(`line ${line(s.indexOf('`'))}: quotation or name literal (\`)`);
  for (const m of s.matchAll(/«[^»]*»|#[A-Za-z_][\w]*|[\p{L}_][\p{L}\p{N}_'!?.]*%?/gu)) {
    const t = m[0];
    if (t.startsWith('«')) continue;
    if (t.startsWith('#') || t.endsWith('%')) { errs.push(`line ${line(m.index)}: ${t}`); continue; }
    for (const part of t.split('.')) if (REFUSED.has(part)) errs.push(`line ${line(m.index)}: ${t}`);
  }
  for (const m of s.matchAll(/\bset_option\s+([\w.]+)/g)) if (!OPTIONS.has(m[1])) errs.push(`line ${line(m.index)}: set_option ${m[1]}`);
  for (const m of s.matchAll(/(^|[^\p{L}\p{N}_.])import\s+([^\s]+)/gmu)) if (!IMPORTS.test(m[2])) errs.push(`line ${line(m.index)}: import ${m[2]}`);
  for (const m of s.matchAll(/@\[([^\]]*)\]/g))
    for (const w of m[1].matchAll(/[\p{L}_][\p{L}\p{N}_'!?.]*/gu)) if (!ATTRS.has(w[0])) errs.push(`line ${line(m.index)}: attribute ${w[0]}`);
  return [...new Set(errs)];
}
export function lintFiles(files) {
  const errs = [];
  for (const f of files) if (f.path.endsWith('.lean')) for (const e of lint(f.data.toString('utf8'))) errs.push(`${f.path}: ${e}`);
  return errs;
}

// ---- commitment, records, signatures ----
export const commitment = (bounty, payee, archiveShaHex) =>
  hex(sha256(Buffer.concat([Buffer.from('lpm-commit-v1'), b58dec(bounty), b58dec(payee), Buffer.from(archiveShaHex, 'hex')])));
export const CHECK_KEYS = ['v', 'kind', 'cluster', 'market', 'config', 'bounty', 'index', 'commitment', 'payee', 'archive_sha256',
  'statement_hash', 'env_hash', 'build_hash', 'result', 'reason', 'tools', 'export_sha256', 'log_sha256', 'started', 'finished',
  'checker_commit', 'prev'];
export const PREFLIGHT_KEYS = ['v', 'kind', 'cluster', 'statement_hash', 'env_hash', 'build_hash', 'program', 'x_s_sha256',
  'kernel_print', 'flags', 'sanity', 'tools', 'chain_match', 'result', 'reason', 'started', 'finished', 'checker_commit', 'prev'];
export function recordBytes(rec) {
  const keys = rec.kind === 'check' ? CHECK_KEYS : rec.kind === 'preflight' ? PREFLIGHT_KEYS : fail('record kind');
  if (Object.keys(rec).join() !== keys.join()) fail(`record keys must be, in order: ${keys.join(',')}`);
  return Buffer.from(JSON.stringify(rec), 'utf8');
}
const PREFIX = Buffer.concat([Buffer.from([0xff]), Buffer.from('lean-proof-market verdict v1\n')]);
export const sigMessage = (verdictHash) => Buffer.concat([PREFIX, verdictHash]);
// A Solana keypair file: a JSON array of 64 bytes, seed then public key.
export function loadKey(file) {
  const k = Buffer.from(JSON.parse(readFileSync(file, 'utf8')));
  if (k.length !== 64) fail('keypair file is not 64 bytes');
  const priv = createPrivateKey({ key: Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), k.subarray(0, 32)]), format: 'der', type: 'pkcs8' });
  const pub = Buffer.from(createPublicKey(priv).export({ format: 'der', type: 'spki' })).subarray(12);
  if (!pub.equals(k.subarray(32))) fail('keypair file: public key does not match the seed');
  return { priv, pub, sign: (m) => edSign(null, m, priv) };
}
export function edVerifyRaw(pub, msg, sig) {
  const key = createPublicKey({ key: Buffer.concat([Buffer.from('302a300506032b6570032100', 'hex'), pub]), format: 'der', type: 'spki' });
  return edVerify(null, msg, key, sig);
}
export function signRecord(rec, key) {
  const bytes = recordBytes(rec), h = sha256(bytes);
  return { record: rec, verdict_hash: hex(h), signature: b58enc(key.sign(sigMessage(h))), checker: b58enc(key.pub) };
}
export function verifySigned(s) {
  const h = sha256(recordBytes(s.record));
  return hex(h) === s.verdict_hash && edVerifyRaw(b58dec(s.checker), sigMessage(h), b58dec(s.signature, 64));
}
export function keygen(file) {
  const seed = randomBytes(32);
  const priv = createPrivateKey({ key: Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), seed]), format: 'der', type: 'pkcs8' });
  const pub = Buffer.from(createPublicKey(priv).export({ format: 'der', type: 'spki' })).subarray(12);
  writeFileSync(file, JSON.stringify([...seed, ...pub]), { flag: 'wx', mode: 0o600 });
  return b58enc(pub);
}

// Upload receipts (§3.5 S1), signed by the backend: {receipt: {v, kind, bounty, index, archive_sha256, uploaded},
// signature, signer}, the signature over 0xff ‖ "lean-proof-market receipt v1\n" ‖ sha256(receipt bytes).
const RPREFIX = Buffer.concat([Buffer.from([0xff]), Buffer.from('lean-proof-market receipt v1\n')]);
const receiptBytes = (r) => Buffer.from(JSON.stringify({ v: 1, kind: 'receipt', bounty: r.bounty, index: r.index, archive_sha256: r.archive_sha256, uploaded: r.uploaded }));
export function signReceipt(r, key) {
  const receipt = JSON.parse(receiptBytes(r));
  return { receipt, signature: b58enc(key.sign(Buffer.concat([RPREFIX, sha256(receiptBytes(r))]))), signer: b58enc(key.pub) };
}
export const verifyReceipt = (s, signer) => s.signer === signer && receiptBytes(s.receipt).equals(Buffer.from(JSON.stringify(s.receipt))) &&
  edVerifyRaw(b58dec(signer), Buffer.concat([RPREFIX, sha256(receiptBytes(s.receipt))]), b58dec(s.signature, 64));

// The pinned build (§3.3): sBPF version (ELF e_flags) and system calls outside the kit's model.
const MODELLED = new Set([0x207559bd, 0x5c2a3178, 0x52ba5096, 0x7ef088ca, 0x717cc4a3, 0x3770fb22, 0x5fdcde31, 0x11f49d86, 0xd56b5fe9, 0xa22b9c85]);
export function sbpfScan(b) {
  const version = b.readUInt32LE(48), headers = b.readUInt16LE(56);
  const ch = b.readUInt32LE(64 + 4) === 4 && headers >= 2 ? 64 + 56 : 64;
  const text = Number(b.readBigUInt64LE(ch + 8)), n = Number(b.readBigUInt64LE(ch + 32)) / 8;
  const unmodelled = new Set();
  for (let i = 0; i < n; i++) {
    const o = text + 8 * i;
    if (b[o] === 0x85 && ((b[o + 1] >> 4) & 15) === 0 && !MODELLED.has(b.readUInt32LE(o + 4))) unmodelled.add('0x' + b.readUInt32LE(o + 4).toString(16));
  }
  return { version, unmodelled: [...unmodelled] };
}

// ---- the Award transaction (§3.8), legacy message serialized by hand ----
const shortvec = (n) => { const o = []; do { let b = n & 0x7f; n >>= 7; if (n) b |= 0x80; o.push(b); } while (n); return Buffer.from(o); };
export function awardTx({ key, market, config, bounty, payee, index, commitment, verdictHash, blockhash }) {
  // keys: signer-writable, then writable, then read-only: checker, bounty | config, payee, market
  const keys = [key.pub, b58dec(bounty), b58dec(config), b58dec(payee), b58dec(market)];
  const data = Buffer.alloc(69); data[0] = 4; data.writeUInt32LE(index, 1);
  Buffer.from(commitment, 'hex').copy(data, 5); Buffer.from(verdictHash, 'hex').copy(data, 37);
  const ix = Buffer.concat([Buffer.from([4]), shortvec(4), Buffer.from([0, 2, 1, 3]), shortvec(data.length), data]);
  const msg = Buffer.concat([Buffer.from([1, 0, 3]), shortvec(keys.length), ...keys, b58dec(blockhash), shortvec(1), ix]);
  const sig = key.sign(msg);
  return { tx: Buffer.concat([shortvec(1), sig, msg]), signature: b58enc(sig) };
}

// ---- Solana RPC ----
// JSON-RPC; rate limits (429), server errors and transport failures are tried again, backing off (5 tries at most)
export async function rpc(url, method, params) {
  for (let i = 0; ; i++) {
    let j = null, retry;
    try {
      const r = await fetch(url, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }), signal: AbortSignal.timeout(30000) });
      retry = r.status === 429 || r.status >= 500;
      j = await r.json().catch(() => null);
      if (j?.error) retry = /429|too many|rate/i.test(j.error.message ?? '');
    } catch { retry = true; }
    if (j && !j.error) return j.result;
    if (!retry || i >= 4) fail(`rpc ${method}: ${j?.error ? JSON.stringify(j.error) : 'no answer'}`);
    await new Promise((ok) => setTimeout(ok, 500 * 2 ** i));
  }
}

// ---- internal API client (§5.4) ----
// The client of the backend's checker API (§5.4), the one format both sides use:
//   GET  /internal/jobs?role=build|sign&limit=n   → {jobs: [...]}
//   GET  /internal/files/:sha256                  → the bytes (re-checked here by hash)
//   POST /internal/jobs/:id/export   application/octet-stream, headers X-Exit-Code and X-Log-Length; the body is the
//        build log (≤ 8 MiB) followed by the export (may be empty) → {ok, log_sha256, export_sha256 (null: none)}
//   POST /internal/jobs/:id/result   JSON: a signed record as signRecord makes it, {record, verdict_hash, signature,
//        checker} → {ok, hash}
//   GET  /api/verdicts?limit=1                   → {last}: the hash the next record must chain onto
// A request that fails in transport (a dropped keep-alive connection) is tried again, three times at most.
export function api(base, token) {
  const call = async (method, path, body, headers = {}) => {
    for (let i = 0; ; i++) {
      let r;
      try { r = await fetch(base + path, { method, headers: { authorization: `Bearer ${token}`, ...headers }, body, signal: AbortSignal.timeout(600000) }); }
      catch (e) { if (i < 3 && e.name !== 'TimeoutError') { await new Promise((ok) => setTimeout(ok, 1000 * (i + 1))); continue; } throw e; }
      if (!r.ok) fail(`${method} ${path}: HTTP ${r.status} ${(await r.text()).slice(0, 300)}`);
      return r;
    }
  };
  return {
    jobs: async (role, limit = 1) => (await (await call('GET', `/internal/jobs?role=${role}&limit=${limit}`)).json()).jobs,
    file: async (h) => { const b = Buffer.from(await (await call('GET', `/internal/files/${h}`)).arrayBuffer()); if (hex(sha256(b)) !== h) fail(`file ${h}: hash mismatch`); return b; },
    postExport: async (id, { exitCode, log, exp }) => {
      const r = await (await call('POST', `/internal/jobs/${id}/export`, Buffer.concat([log, exp]),
        { 'content-type': 'application/octet-stream', 'x-exit-code': String(exitCode), 'x-log-length': String(log.length) })).json();
      if (r.log_sha256 !== hex(sha256(log)) || r.export_sha256 !== (exp.length ? hex(sha256(exp)) : null)) fail(`export of job ${id}: the backend stored other bytes`);
      return r;
    },
    postResult: async (id, signed) => (await call('POST', `/internal/jobs/${id}/result`, JSON.stringify(signed), { 'content-type': 'application/json' })).json(),
    last: async () => (await (await call('GET', '/api/verdicts?limit=1')).json()).last,
  };
}

// ---- the sandbox (sandbox.sh): run a command in a fresh container; returns {rc, out} with out capped ----
export function sandbox(args, { input = {}, timeout = 3600, mem = process.env.LPM_MEM || '16g', capture = [] } = {}) {
  const a = [join(HERE, 'sandbox.sh'), '-t', String(timeout), '-m', mem];
  for (const [dst, src] of Object.entries(input)) a.push('-i', `${src}:${dst}`);
  for (const c of capture) a.push('-o', c);
  const r = spawnSync('bash', [...a, '--', ...args], { maxBuffer: 64 << 20, encoding: 'buffer' });
  return { rc: r.status ?? 125, out: r.stdout.toString('utf8'), err: r.stderr.toString('utf8') };
}

// ---- CLI ----
if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [cmd, a, b] = process.argv.slice(2);
  try {
    if (cmd === 'unpack-archive') writeFiles(b, readArchive(a));
    else if (cmd === 'unpack-package') { const f = readPackage(a); writeFiles(b, f); console.log(manifestHash(f)); }
    else if (cmd === 'statement-hash') console.log(manifestHash(dirFiles(a)));
    else if (cmd === 'lint') { const e = lintFiles(dirFiles(a)); for (const x of e) console.log(x); process.exit(e.length ? 1 : 0); }
    else if (cmd === 'keygen') console.log(keygen(a));
    else { console.error('usage: node common.mjs unpack-archive|unpack-package FILE DIR | statement-hash DIR | lint DIR | keygen FILE'); process.exit(2); }
  } catch (e) { console.error(`error: ${e.message}`); process.exit(1); }
}
