// The data-only path (DESIGN.md §3.12), the checker's side: standard-slot statements given as a few fields instead
// of a package, and proofs given as export files instead of sources. Nothing a sponsor or a prover supplies is
// elaborated or run: an export is read as data by inside/bind.mjs and by the two kernels, each in a sandbox of its
// own with limits tighter than a build's. What is elaborated is ours: the pinned standard (once, for the trusted
// table) and the decoding our generator writes from a program's bytes on chain (numerals only).
//
//   node data.mjs trusted ID                  the trusted table of a standard (state/trusted/ID.table); prints its hash
//   node data.mjs pin ID                      writes that hash into standards.json ("data": {"trusted": …})
//   node data.mjs built ID PROGRAM.so         the build's table for those bytes; prints its path and hash
//   node data.mjs descriptor FIELDS.json      the canonical descriptor and its statement hash
//   node data.mjs check ID EXPORT [PROGRAM.so] [--allow-source]   bind + both kernels, no key, no chain
// Settings: LPM_STATE (where tables are kept), LPM_STANDARDS, LPM_KERNEL_CPU / LPM_KERNEL_MEM / LPM_KERNEL_WALL,
// LPM_BIND_CPU / LPM_BIND_MEM, LPM_EXPORT_MAX (bytes of an export unpacked), LPM_CODE_MAX (bytes of a program).
import { readFileSync, writeFileSync, mkdirSync, existsSync, mkdtempSync, rmSync, copyFileSync, chmodSync, renameSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { tmpdir } from 'node:os';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import * as C from './common.mjs';
import * as Std from './standards.mjs';
import { VERSION as BIND_VERSION } from './inside/bind.mjs';
import { digest } from '../server/programdata.mjs';

const E = process.env;
const num = (v, d) => (Number(v) > 0 ? Number(v) : d);
/** The limits of the data-only path. A kernel gets CPU seconds, not only wall time, so that a verdict does not
 * depend on how busy the machine is: CPU or memory exhausted is a final refusal, the wall clock an error (retried). */
export const LIMITS = () => ({
  exportGz: 48 << 20, exportBytes: num(E.LPM_EXPORT_MAX, 256 << 20), code: num(E.LPM_CODE_MAX, 1 << 20),
  bindCpu: num(E.LPM_BIND_CPU, 300), bindMem: E.LPM_BIND_MEM || '3g', bindWall: 900,
  kernelCpu: num(E.LPM_KERNEL_CPU, 900), kernelMem: E.LPM_KERNEL_MEM || '6g', kernelWall: num(E.LPM_KERNEL_WALL, 2700),
});
const state = () => E.LPM_STATE || join(C.HERE, 'state');
const ID = /^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$/;
const sh256 = (b) => C.hex(C.sha256(b));

// ------------------------------------------------------------------ the statement: a descriptor, not a package

export const DESCRIPTOR_KEYS = ['v', 'kind', 'standard', 'trusted', 'slot', 'cluster', 'program', 'code_sha256', 'code_length', 'adapter', 'env'];
const HEX = /^[0-9a-f]{64}$/;
/** A standard-slot statement (the whole of it): which standard and slot, of which program's code, with which
 * adapter ("any": the prover's). Returns the canonical object, or throws. `trusted` is the hash of the standard's
 * trusted table, so the statement hash fixes every definition the slot is made of; `code_sha256` and `code_length`
 * are of the program's code on chain with trailing zeros trimmed (the directory's digest). */
export function descriptor(d) {
  if (!d || typeof d !== 'object' || Object.keys(d).some((k) => !DESCRIPTOR_KEYS.includes(k))) C.fail(`a standard statement's fields are ${DESCRIPTOR_KEYS.join(', ')}`);
  const out = { v: 1, kind: 'standard-slot', standard: String(d.standard), trusted: String(d.trusted), slot: String(d.slot), cluster: String(d.cluster), program: String(d.program),
    code_sha256: String(d.code_sha256), code_length: d.code_length, adapter: String(d.adapter), env: String(d.env) };
  if ((d.v ?? 1) !== 1 || (d.kind ?? 'standard-slot') !== 'standard-slot') C.fail('v 1, kind standard-slot');
  if (!ID.test(out.standard) || !/^[A-Za-z0-9_]{1,16}$/.test(out.slot) || !ID.test(out.env)) C.fail('standard, slot, env: names');
  if (!['mainnet-beta', 'devnet'].includes(out.cluster)) C.fail('cluster: mainnet-beta or devnet');
  C.b58dec(out.program);
  if (!HEX.test(out.trusted) || !HEX.test(out.code_sha256)) C.fail('trusted, code_sha256: 64 hex digits');
  if (!Number.isSafeInteger(out.code_length) || out.code_length <= 0) C.fail('code_length: a positive integer');
  if (out.adapter !== 'any' && !HEX.test(out.adapter)) C.fail('adapter: 64 hex digits, or "any"');
  return out;
}
export const descriptorBytes = (d) => Buffer.from(JSON.stringify(descriptor(d)));
/** statement_hash of a standard-slot statement: sha256 over a domain line and the descriptor's canonical JSON (a
 * package's statement hash is over lines "<sha256>  <path>", which this can never be). */
export const descriptorHash = (d) => sh256(Buffer.concat([Buffer.from('lean-farms standard statement v1\n'), descriptorBytes(d)]));
/** The statement in words, for a record's `kernel_print`: fixed text from the standard's own names. */
export function statementText(std, d) {
  const prog = std.build.of ? `(${std.build.of} ${std.build.const})` : std.build.const;
  return `${std.slots[d.slot].const} ${prog} ${d.adapter === 'any' ? '<any adapter: the prover\'s>' : `<the adapter with hash ${d.adapter}>`}\n` +
    `where ${std.build.const} is the decoding of program ${d.program} (${d.cluster}): ${d.code_length} bytes, sha256 ${d.code_sha256}`;
}

// ------------------------------------------------------------------ sandboxes (one fixed program each)

function box(args, { input = {}, capture = [], env = {}, mem, cpus = 2, wall, pids = 128, job = '64m', cap = null }) {
  const out = mkdtempSync(join(tmpdir(), 'lpm-d-'));
  const a = [join(C.HERE, 'sandbox.sh'), '-t', String(wall), '-m', mem, '-c', String(cpus), '-p', String(pids), '-j', job];
  for (const [k, v] of Object.entries(env)) a.push('-e', `${k}=${v}`);
  for (const [dst, src] of Object.entries(input)) a.push('-i', `${src}:${dst}`);
  for (const c of capture) a.push('-o', c);
  const r = spawnSync('bash', [...a, '--', ...args], { maxBuffer: 64 << 20, encoding: 'buffer', env: { ...E, LPM_OUT: out, ...(cap && { LPM_OUT_CAP: String(cap) }) } });
  return { rc: r.status ?? 125, log: r.stdout.toString('utf8'), dir: out, file: (f) => join(out, f), done: () => rmSync(out, { recursive: true, force: true }) };
}
/** A directory the sandbox's user can read, holding copies of `files` ({name: path | Buffer}). */
function stage(files) {
  const d = mkdtempSync(join(tmpdir(), 'lpm-i-'));
  chmodSync(d, 0o755);
  for (const [n, src] of Object.entries(files)) { if (Buffer.isBuffer(src)) writeFileSync(join(d, n), src); else copyFileSync(src, join(d, n)); chmodSync(join(d, n), 0o644); }
  return d;
}
const tableHash = (p) => sh256(readFileSync(p));

// ------------------------------------------------------------------ trusted tables (ours)

const standardDir = (id) => (E.LPM_STANDARDS ? join(E.LPM_STANDARDS, '..', 'standards', id) : join(C.HERE, 'standards', id));
/** The standard `id` of standards.json, with its data-only settings; throws when it has none. */
export function standard(id) {
  const all = Std.load(), s = all[id];
  if (!ID.test(id) || !s) C.fail(`no standard ${id}`);
  if (!Object.keys(s.files || {}).length) C.fail(`standard ${id} is not pinned`);
  return s;
}
/** The trusted table of a standard: every declaration in scope of its pinned files (the pinned environment's and
 * the standard's own), by name hash and structural hash. Made once, in the sandbox, from the pinned files only
 * (checked against standards.json byte for byte first), and kept in the state directory; its sha256 must be the one
 * standards.json pins (`data.trusted`), unless `pin` is false (the command that writes the pin). */
export function trustedTable(id, { pin = true } = {}) {
  const s = standard(id), want = s.data?.trusted ?? null, f = join(state(), 'trusted', `${id}.table`);
  if (pin && !want) C.fail(`standard ${id} has no trusted table pinned (node data.mjs pin ${id})`);
  if (existsSync(f) && (!pin || tableHash(f) === want)) return { path: f, sha256: tableHash(f) };
  const dir = standardDir(id), files = C.dirFiles(dir);
  for (const [p, h] of Object.entries(s.files)) if (sh256(files.find((x) => x.path === p)?.data ?? Buffer.alloc(0)) !== h) C.fail(`${dir}/${p} is not the pinned file`);
  if (files.length !== Object.keys(s.files).length) C.fail(`${dir} holds other files than the pinned ones`);
  const mods = Object.keys(s.files).map((p) => p.replace(/\.lean$/, '').split('/').join('.'));
  if (!mods.every((m) => /^[A-Za-z0-9_.]+$/.test(m))) C.fail('module names');
  const src = mkdtempSync(join(tmpdir(), 'lpm-i-')); chmodSync(src, 0o755); C.writeFiles(src, files);
  spawnSync('chmod', ['-R', 'a+rX', src]);
  const b = box(['sh', '/checker/data.sh', 'trusted', ...mods], { input: { pkg: src }, capture: ['out/trusted.table', 'out/trusted.json'], mem: E.LPM_MEM || '16g', cpus: 4, wall: 3600, pids: 512, job: '1g', cap: 256 << 20 });
  try {
    if (b.rc !== 0 || !existsSync(b.file('out/trusted.table'))) C.fail(`trusted table of ${id}: ${b.log.trim().split('\n').slice(-3).join(' | ').slice(0, 400)}`);
    const got = tableHash(b.file('out/trusted.table'));
    if (pin && got !== want) C.fail(`the trusted table of ${id} made here is ${got}, standards.json pins ${want}: another environment, or other files`);
    mkdirSync(join(state(), 'trusted'), { recursive: true });
    copyFileSync(b.file('out/trusted.table'), f + '.part'); renameSync(f + '.part', f);
    return { path: f, sha256: got };
  } finally { b.done(); rmSync(src, { recursive: true, force: true }); }
}
/** The table of a program's decoding: `Spec.Built.prog` as our generator writes it from `code` (the program's
 * bytes), elaborated and exported by us, less what the trusted table already has (with which it must agree).
 * Kept by the hash of the code with trailing zeros trimmed. */
export function builtTable(id, code) {
  const t = trustedTable(id), dg = digest(code), f = join(state(), 'built', `${t.sha256.slice(0, 16)}-${dg.sha256}.table`);
  if (existsSync(f)) return { path: f, sha256: tableHash(f), code: dg };
  if (dg.length > LIMITS().code) C.fail(`the program is ${dg.length} bytes: over the decoder's limit of ${LIMITS().code}`);
  const src = stage({ 'program.so': code }), tb = stage({ 'trusted.table': t.path });
  const b = box(['sh', '/checker/data.sh', 'built'], { input: { b: src, t: tb }, capture: ['out/built.table', 'out/built.json'], mem: '8g', cpus: 2, wall: 1200, pids: 256, job: '1g', cap: 16 << 20 });
  try {
    if (b.rc !== 0 || !existsSync(b.file('out/built.table'))) C.fail(`decoding: ${b.log.trim().split('\n').slice(-3).join(' | ').slice(0, 400)}`);
    const n = readFileSync(b.file('out/built.table'), 'latin1').split('\n').length - 3;
    if (n < 1) C.fail('decoding: the build\'s table is empty');
    mkdirSync(join(state(), 'built'), { recursive: true });
    copyFileSync(b.file('out/built.table'), f + '.part'); renameSync(f + '.part', f);
    return { path: f, sha256: tableHash(f), code: dg };
  } finally { b.done(); rmSync(src, { recursive: true, force: true }); rmSync(tb, { recursive: true, force: true }); }
}

// ------------------------------------------------------------------ the check of an export

/** Bind and both kernels, each a fixed program in a sandbox of its own (no network, read-only input, unprivileged,
 * CPU, memory, process and wall-clock limits). `exportFile`: the upload (gzip or plain), never read by this
 * process. Returns { result: "accept" | "reject" | "error", reason, tools: { bind, leanchecker, nanoda }, bound:
 * bind's answer (slot, level, adapter, …), norm_sha256, log }. A kernel sees only the normal form bind wrote. */
export function checkExport(id, exportFile, { built = null, allowSource = false } = {}) {
  const L = LIMITS(), t = trustedTable(id);
  const tools = { bind: '', leanchecker: '', nanoda: '' };
  const tb = stage({ 'trusted.table': t.path, 'standards.json': Std.configFile(), ...(built && { 'built.table': built.path }) }), ex = stage({ export: exportFile });
  let norm = null, log = '';
  const out = (result, reason, bound = null) => ({ result, reason: String(reason).slice(0, 400), tools, bound, norm_sha256: bound?.export?.norm_sha256 ?? '', log, trusted: t.sha256, built: built?.sha256 ?? null });
  try {
    const b = box(['sh', '/checker/data.sh', 'bind', id, ...(allowSource ? ['allow-source'] : [])], { input: { e: ex, t: tb }, capture: ['out/result.json', 'out/norm.ndjson'],
      env: { LPM_CPU: L.bindCpu, LPM_MAX_BYTES: L.exportBytes }, mem: L.bindMem, wall: L.bindWall, pids: 64, job: `${Math.ceil(L.exportBytes / (1 << 20)) + 64}m`, cap: L.exportBytes + 1 });
    let r = null;
    try {
      try { r = JSON.parse(readFileSync(b.file('out/result.json'), 'utf8')); } catch {}
      log += `## bind (rc ${b.rc})\n${r ? JSON.stringify({ ...r, adapter_text: undefined }) : b.log.slice(-2000)}\n`;
      if (b.rc === 124) { tools.bind = 'timeout'; return out('error', 'bind: wall clock'); }
      if (b.rc === 125) { tools.bind = 'error'; return out('error', 'bind: the sandbox did not start'); }
      // no answer: the binder was stopped by its CPU or memory limit (a file made to exhaust it), or crashed
      if (!r || typeof r.ok !== 'boolean' || r.bind !== BIND_VERSION) { tools.bind = 'reject'; return out('reject', 'bind: no answer within its limits'); }
      if (!r.ok || b.rc !== 0) { tools.bind = 'reject'; return out('reject', `bind: ${r.reason || 'refused'}`, r); }
      if (r.trusted !== t.sha256 || r.built !== (built?.sha256 ?? null) || r.standard !== id) { tools.bind = 'error'; return out('error', 'bind: answered about other tables'); }
      tools.bind = 'accept';
      norm = stage({ 'norm.ndjson': b.file('out/norm.ndjson') });
      if (sh256(readFileSync(join(norm, 'norm.ndjson'))) !== r.export.norm_sha256) { tools.bind = 'error'; return out('error', 'bind: the normal form is not the one it hashed'); }
    } finally { b.done(); }
    for (const k of ['leanchecker', 'nanoda']) {
      const kb = box(['sh', '/checker/data.sh', k], { input: { n: norm }, capture: ['out/rc'], env: { LPM_CPU: L.kernelCpu }, mem: L.kernelMem, wall: L.kernelWall, pids: 64, job: '16m', cap: 64 });
      try {
        const rc = existsSync(kb.file('out/rc')) ? readFileSync(kb.file('out/rc'), 'utf8').trim() : '';
        const said = k === 'leanchecker' ? kb.log.includes('Lean default kernel accepts the solution') : /Checked \d+ declarations with no (typechecker )?errors/.test(kb.log);
        log += `## ${k} (sandbox rc ${kb.rc}, its rc ${rc || 'none'})\n${kb.log.slice(-4000)}\n`;
        // rc 124: our wall clock (a busy machine: tried again). No exit code of its own, or 137/152/153: killed by
        // its CPU or memory limit: final, the proof does not check within the limits a prover can test against.
        tools[k] = kb.rc === 124 ? 'timeout' : kb.rc === 125 ? 'error' : rc === '0' && kb.rc === 0 && said ? 'accept' : rc === '' || ['137', '152', '153', '134', '139'].includes(rc) ? 'limit' : 'reject';
      } finally { kb.done(); }
      if (tools[k] !== 'accept') break; // the second kernel is not run on what the first refused
    }
    const bad = ['leanchecker', 'nanoda'].find((k) => tools[k] !== 'accept');
    if (!bad) return out('accept', '', r);
    if (tools[bad] === 'timeout' || tools[bad] === 'error') return out('error', `${bad}: ${tools[bad] === 'timeout' ? 'wall clock' : 'the sandbox did not start'}`, r);
    // Lean's kernel accepted and the second kernel refused: a disagreement. Both must accept, so the verdict is a
    // refusal (final: a stranger's file must not be able to hold a bounty's queue open); the log goes to the owner.
    if (bad === 'nanoda' && tools.nanoda === 'reject') return out('reject', 'the two kernels disagree: Lean\'s accepts, nanoda refuses (reported to the owner)', r);
    return out('reject', tools[bad] === 'limit' ? `${bad}: stopped by its CPU or memory limit (${L.kernelCpu} s, ${L.kernelMem})` : `${bad}: ${(log.split('\n').filter((l) => /reject|error/i.test(l)).pop() || 'refused').slice(0, 300)}`, r);
  } finally { for (const d of [tb, ex, norm]) if (d) rmSync(d, { recursive: true, force: true }); }
}

// ------------------------------------------------------------------ CLI

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2), flags = args.filter((a) => a.startsWith('--')), [cmd, a, b, c] = args.filter((x) => !x.startsWith('--'));
  try {
    if (cmd === 'trusted' && a) console.log(JSON.stringify(trustedTable(a, { pin: !flags.includes('--no-pin') })));
    else if (cmd === 'pin' && a) {
      const t = trustedTable(a, { pin: false }), cfg = Std.load();
      cfg[a].data = { ...(cfg[a].data || {}), trusted: t.sha256 };
      writeFileSync(Std.configFile(), JSON.stringify(cfg, null, 1) + '\n');
      console.log(`standard ${a}: trusted table ${t.sha256} (${statSync(t.path).size} bytes, ${t.path}); written to ${Std.configFile()}`);
    } else if (cmd === 'built' && a && b) console.log(JSON.stringify(builtTable(a, readFileSync(b))));
    else if (cmd === 'descriptor' && a) { const d = descriptor(JSON.parse(readFileSync(a, 'utf8'))); console.log(JSON.stringify({ descriptor: d, statement_hash: descriptorHash(d) })); }
    else if (cmd === 'check' && a && b) {
      const r = checkExport(a, b, { built: c ? builtTable(a, readFileSync(c)) : null, allowSource: flags.includes('--allow-source') });
      console.log(r.log); console.log(JSON.stringify({ result: r.result, reason: r.reason, tools: r.tools, slot: r.bound?.slot, level: r.bound?.level, adapter: r.bound?.adapter, norm_sha256: r.norm_sha256 }));
      process.exit(r.result === 'accept' ? 0 : 1);
    } else { console.error('usage: node data.mjs trusted ID | pin ID | built ID PROGRAM.so | descriptor FIELDS.json | check ID EXPORT [PROGRAM.so] [--allow-source]'); process.exit(2); }
  } catch (e) { console.error(`error: ${e.message}`); process.exit(1); }
}
