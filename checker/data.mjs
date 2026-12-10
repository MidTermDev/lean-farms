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
import * as S from '../web/src/standard.js';
import * as Elf from './elf.mjs';

const E = process.env;
const num = (v, d) => (Number(v) > 0 ? Number(v) : d);
/** The limits of the data-only path. A kernel gets CPU seconds, not only wall time, so that a verdict does not
 * depend on how busy the machine is: CPU or memory exhausted is a final refusal, the wall clock an error (retried). */
export const LIMITS = () => ({
  exportGz: 48 << 20, exportBytes: num(E.LPM_EXPORT_MAX, 256 << 20), code: num(E.LPM_CODE_MAX, 1 << 20),
  bindCpu: num(E.LPM_BIND_CPU, 300), bindMem: E.LPM_BIND_MEM || '3g', bindWall: 900,
  kernelCpu: num(E.LPM_KERNEL_CPU, 900), kernelMem: E.LPM_KERNEL_MEM || '6g', kernelWall: num(E.LPM_KERNEL_WALL, 2700),
});
const NANODA_MIN = 4033; // 0.4.33
const state = () => E.LPM_STATE || join(C.HERE, 'state');
const ID = /^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$/;
const sh256 = (b) => C.hex(C.sha256(b));

// ------------------------------------------------------------------ the statement: a descriptor, not a package

/** A standard-slot statement (the whole of it): which standard and slot, of which program's code, with which
 * adapter. The one format is web/src/standard.js (the app, the backend and the prover's tool use the same). */
export const descriptor = S.descriptor, descriptorHash = S.descriptorHash;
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
/** The table of a program's decoding: `Spec.Built.prog` as the checker's strict decoder (elf.mjs) writes it from
 * `code`, the program's bytes AS READ (never a trimmed copy), elaborated and exported by us, less what the trusted
 * table already has (with which it must agree). Made only for bytes the chain's strict sBPF v3 loader loads exactly
 * so and whose system calls the model knows (`Elf.modelled`): anything else throws, with `refuse` set (a final
 * refusal, not a fault). Kept by the hash of the code with trailing zeros trimmed: given that the strict check
 * passed on the bytes as read, the decoding does not depend on the zeros after them (elf.mjs says why). */
export function builtTable(id, code) {
  const m = Elf.modelled(code);
  if (!m.ok) throw Object.assign(new Error(m.reason), { refuse: true, flags: m.flags });
  const t = trustedTable(id), dg = digest(code), f = join(state(), BUILT, `${t.sha256.slice(0, 16)}-${dg.sha256}.table`);
  if (existsSync(f)) return { path: f, sha256: tableHash(f), code: dg };
  if (dg.length > LIMITS().code) throw Object.assign(new Error(`the program is ${dg.length} bytes: over the decoder's limit of ${LIMITS().code}`), { refuse: true, flags: [] });
  const src = stage({ 'Built.lean': Buffer.from(Elf.builtLean(m.decode)) }), tb = stage({ 'trusted.table': t.path });
  const b = box(['sh', '/checker/data.sh', 'built'], { input: { b: src, t: tb }, capture: ['out/built.table', 'out/built.json'], mem: '8g', cpus: 2, wall: 1200, pids: 256, job: '1g', cap: 16 << 20 });
  try {
    if (b.rc !== 0 || !existsSync(b.file('out/built.table'))) C.fail(`decoding: ${b.log.trim().split('\n').slice(-3).join(' | ').slice(0, 400)}`);
    const n = readFileSync(b.file('out/built.table'), 'latin1').split('\n').length - 3;
    if (n < 1) C.fail('decoding: the build\'s table is empty');
    mkdirSync(join(state(), BUILT), { recursive: true });
    copyFileSync(b.file('out/built.table'), f + '.part'); renameSync(f + '.part', f);
    return { path: f, sha256: tableHash(f), code: dg };
  } finally { b.done(); rmSync(src, { recursive: true, force: true }); rmSync(tb, { recursive: true, force: true }); }
}
// (tables of this folder exist only for programs the strict check and the model's system calls passed)
const BUILT = 'built-strict';

/** The kept table of the decoding of the code with that hash (trailing zeros trimmed), or null. */
export function builtTableOf(id, codeSha256) {
  const t = trustedTable(id), f = join(state(), BUILT, `${t.sha256.slice(0, 16)}-${codeSha256}.table`);
  return /^[0-9a-f]{64}$/.test(codeSha256) && existsSync(f) ? { path: f, sha256: tableHash(f) } : null;
}

// ------------------------------------------------------------------ the check of an export

/** Bind and both kernels, each a fixed program in a sandbox of its own (no network, read-only input, unprivileged,
 * CPU, memory, process and wall-clock limits). `exportFile`: the upload (gzip or plain), never read by this
 * process. Returns { result: "accept" | "reject" | "error", reason, tools: { bind, leanchecker, nanoda }, bound:
 * bind's answer (slot, level, adapter, …), norm_sha256, log }. A kernel sees only the normal form bind wrote. */
export function checkExport(id, exportFile, { built = null, allowSource = false } = {}) {
  const L = LIMITS(), t = trustedTable(id);
  const tools = { bind: '', leanchecker: '', nanoda: '', nanoda_version: '' };
  const tb = stage({ 'trusted.table': t.path, 'standards.json': Std.configFile(), ...(built && { 'built.table': built.path }) }), ex = stage({ export: exportFile });
  let norm = null, log = '';
  const rcs = {};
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
        // a kernel's verdict is ITS exit code, which our script wrote to a file of its own; its success line (a whole
        // line of output) is asked for as well, and is never enough by itself: output can carry a file's names
        const said = k === 'leanchecker' ? /^Lean default kernel accepts the solution$/m.test(kb.log) : /^Checked \d+ declarations with no (typechecker )?errors/m.test(kb.log);
        rcs[k] = rc;
        log += `## ${k} (sandbox rc ${kb.rc}, its rc ${rc || 'none'})\n${kb.log.slice(0, 200).split('\n')[0]}\n…\n${kb.log.slice(-4000)}\n`;
        if (k === 'nanoda') {
          // the second kernel must be the data environment's (0.4.33 or later: what it checks that 0.4.17 did not
          // is in DESIGN.md §3.12); an image with an older one is a fault of the deployment, not a verdict
          const v = /^version: nanoda_bin (\d+)\.(\d+)\.(\d+)\s*$/.exec(kb.log.split('\n')[0] ?? '');
          tools.nanoda_version = v ? `${v[1]}.${v[2]}.${v[3]}` : '';
          if (!v || [v[1], v[2], v[3]].map(Number).reduce((a, x) => a * 1000 + x, 0) < NANODA_MIN) { tools.nanoda = 'error'; return out('error', `the second kernel in this environment is ${tools.nanoda_version || 'of an unknown version'}: the data-only path needs nanoda 0.4.33 or later`, r); }
        }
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
    // (the reason is in our own words: a kernel's output can carry names and strings of the file, and is in the log)
    return out('reject', tools[bad] === 'limit' ? `${bad}: stopped by its CPU or memory limit (${L.kernelCpu} s, ${L.kernelMem})` : `${bad}: refuses the export (its exit code ${/^\d+$/.test(rcs[bad]) ? rcs[bad] : 'unknown'}; its output is in the log)`, r);
  } finally { for (const d of [tb, ex, norm]) if (d) rmSync(d, { recursive: true, force: true }); }
}

// ------------------------------------------------------------------ CLI

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  // from the command line the data environment's image is used (envs.json: the one marked `data`), unless LPM_IMAGE names one
  if (!E.LPM_IMAGE) { const denv = JSON.parse(readFileSync(join(C.HERE, 'envs.json'), 'utf8')).find((e) => e.data); if (denv) process.env.LPM_IMAGE = denv.digest; }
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
