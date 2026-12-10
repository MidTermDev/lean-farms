#!/usr/bin/env node
// The prover's tool for the data-only path (DESIGN.md §3.12): you build the proof on your own machine and upload its
// export; the checker reads the export as data and runs nothing of yours. This tool makes the upload from a Lean
// project and runs, locally, exactly the three programs the checker runs on it. Node 18+, no dependencies; it needs
// the project's own toolchain (the official Lean 4.36.0 release ships leanexport, leanchecker and nanoda_bin).
//
//   lf-prove init PROJECT --standard ID (--program ADDRESS [--cluster devnet|mainnet-beta] [--rpc URL] | --so FILE)
//       puts the standard's pinned files (Bounty/…) and the decoding of the program's code (Bounty/Built.lean)
//       into PROJECT, a Lake project that requires lean-solana-kit at the pinned version, and says what to prove
//   lf-prove export PROJECT MODULE [--out FILE.ndjson.gz] [--standard ID]
//       builds MODULE, exports `Solution.target` with everything it depends on, compresses it, and writes the
//       manifest beside it (FILE.json): the upload's sha256 (what your Submit commits to), and what it binds to
//   lf-prove verify UPLOAD --project PROJECT --standard ID [--docker]
//       what the checker will run: the binding program, then Lean's kernel, then nanoda, on the normal form, with
//       the checker's limits. --docker: inside the checker's own sandbox (needs Docker and the environment image)
//   lf-prove adapter PROJECT MODULE CONSTANT --standard ID
//       the hash of an adapter (what a sponsor fixes in a bounty) and its rendering
//   lf-prove statement --standard ID --slot SLOT --program ADDRESS [--cluster C] [--adapter HASH] [--api URL]
//       the standard-slot statement for a program's code on chain now; with --api, posts it for its preflight
//   lf-prove commitment UPLOAD BOUNTY PAYEE
//       the commitment a Submit carries for this upload
// Settings: LPM_STANDARDS (another standards.json), LF_ALLOW_SOURCE=1 (tests only: bind a statement about a Lean
// source; the checker never does).
import { readFileSync, writeFileSync, existsSync, mkdirSync, cpSync, createReadStream, createWriteStream, statSync, rmSync, openSync } from 'node:fs';
import { join, dirname, resolve, basename } from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';
import { createGzip } from 'node:zlib';
import { createHash } from 'node:crypto';
import { pipeline } from 'node:stream/promises';
import * as C from '../checker/common.mjs';
import * as Std from '../checker/standards.mjs';
import { descriptor, descriptorHash, descriptorText } from '../web/src/standard.js';
import { readProgram, digest } from '../server/programdata.mjs';
import * as Elf from '../checker/elf.mjs';

const root = join(dirname(fileURLToPath(import.meta.url)), '..'), BIND = join(root, 'checker', 'inside', 'bind.mjs');
const die = (m) => { console.error(`lf-prove: ${m}`); process.exit(1); };
const argv = process.argv.slice(2), opt = {}, pos = [];
for (let i = 0; i < argv.length; i++) { const m = /^--([a-z-]+)$/.exec(argv[i]); if (!m) pos.push(argv[i]); else if (m[1] === 'docker') opt.docker = true; else opt[m[1]] = argv[++i]; }
const [cmd, ...args] = pos;
const RPC = { devnet: 'https://api.devnet.solana.com', 'mainnet-beta': 'https://api.mainnet-beta.solana.com' };
const sha256File = async (f) => { const h = createHash('sha256'); for await (const c of createReadStream(f)) h.update(c); return h.digest('hex'); };
const std = (id) => { const s = Std.load()[id ?? die('--standard ID')] ?? die(`no standard ${id} in ${Std.configFile()}`); if (!s.data?.trusted) die(`standard ${id} has no trusted table pinned: it takes no data-only statements`); return s; };
const stdDir = (id) => (process.env.LPM_STANDARDS ? join(process.env.LPM_STANDARDS, '..', 'standards', id) : join(root, 'checker', 'standards', id));
const modulesOf = (s) => Object.keys(s.files).map((p) => p.replace(/\.lean$/, '').split('/').join('.'));
/** Runs a program of the project's toolchain inside the project (`lake env …`), its output to a file or inherited. */
function lake(project, a, { out = null, limit = null } = {}) {
  const cmdline = limit ? ['bash', '-c', `ulimit -t ${limit}; exec lake "$@"`, 'lake', ...a] : ['lake', ...a];
  const r = spawnSync(cmdline[0], cmdline.slice(1), { cwd: project, stdio: ['ignore', out ?? 'inherit', 'inherit'], env: { ...process.env, LEAN_NUM_THREADS: process.env.LEAN_NUM_THREADS || '4' }, maxBuffer: 1 << 30 });
  return r.status;
}
const bind = (a) => { const r = spawnSync(process.execPath, ['--max-old-space-size=1536', BIND, ...a], { encoding: 'utf8', maxBuffer: 64 << 20 }); let j = null; try { j = JSON.parse(r.stdout.trim().split('\n').pop()); } catch {} return { rc: r.status, json: j, err: r.stderr }; };
const cache = (project) => { const d = join(project, '.lake', 'lean-farms'); mkdirSync(d, { recursive: true }); return d; };

/** The trusted table, made here from the project's own environment: it must be the pinned one, which also shows
 * that the project builds against the pinned toolchain, kit and standard files. */
function trustedTable(project, id) {
  const s = std(id), f = join(cache(project), `trusted-${id}.table`);
  if (existsSync(f) && C.hex(C.sha256(readFileSync(f))) === s.data.trusted) return f;
  for (const [p, h] of Object.entries(s.files)) if (!existsSync(join(project, p)) || C.hex(C.sha256(readFileSync(join(project, p)))) !== h) die(`${p} in the project is not the standard's pinned file (lf-prove init puts it there)`);
  console.error(`making the trusted table of ${id} from this project's environment (about two minutes, once)…`);
  if (lake(project, ['build', ...modulesOf(s)]) !== 0) die('the standard does not build in this project');
  const exp = join(cache(project), 'all.ndjson');
  if (lake(project, ['env', 'leanexport', ...modulesOf(s)], { out: openFd(exp) }) !== 0) die('leanexport failed');
  const r = bind(['table', exp, '--out', f]);
  rmSync(exp, { force: true });
  if (r.rc !== 0) die(`trusted table: ${r.err}`);
  if (r.json.sha256 !== s.data.trusted) { rmSync(f, { force: true }); die(`the table of this environment is ${r.json.sha256}; ${id} pins ${s.data.trusted}. The project is not built with the pinned toolchain and kit (checker/envs.json), or its copy of the standard differs.`); }
  return f;
}
const openFd = (f) => openSync(f, 'w');
/** The table of the decoding in the project (Bounty/Built.lean, which `init` wrote from the program's code). */
function builtTable(project, id) {
  const t = trustedTable(project, id), src = join(project, 'Bounty', 'Built.lean');
  // (without it there is no decoding: the binding program then says so, for any statement about a build)
  if (!existsSync(src)) return null;
  const f = join(cache(project), `built-${C.hex(C.sha256(readFileSync(src))).slice(0, 16)}.table`);
  if (existsSync(f)) return f;
  if (lake(project, ['build', 'Bounty.Built']) !== 0) die('Bounty.Built does not build');
  const exp = join(cache(project), 'built.ndjson');
  if (lake(project, ['env', 'leanexport', 'Bounty.Built', '--', std(id).build.const], { out: openFd(exp) }) !== 0) die('leanexport failed');
  const r = bind(['table', exp, '--trusted', t, '--out', f]);
  rmSync(exp, { force: true });
  if (r.rc !== 0) die(`the decoding's table: ${r.err}`);
  return f;
}
async function codeOf() {
  if (opt.so) return readFileSync(opt.so);
  const cluster = opt.cluster || 'devnet', url = opt.rpc || RPC[cluster] || die('--cluster devnet|mainnet-beta');
  const p = await readProgram((m, a) => C.rpc(url, m, a), opt.program ?? die('--program ADDRESS (or --so FILE)'), { keep: true, commitment: 'finalized' });
  return p.bytes ?? die(`no program with code at ${opt.program} on ${cluster}`);
}
const specGen = (project) => { const f = join(project, '.lake', 'packages', 'lean-solana-kit', 'scripts', 'spec-gen.mjs'); return existsSync(f) ? f : die('the project does not have lean-solana-kit among its packages (require it at the pinned version, then `lake update`)'); };

try {
  if (cmd === 'init') {
    const project = resolve(args[0] ?? die('init PROJECT')), s = std(opt.standard);
    cpSync(join(stdDir(opt.standard), 'Bounty'), join(project, 'Bounty'), { recursive: true });
    const code = await codeOf(), tmp = join(cache(project), 'program.so');
    // the checker's own strict check and decoding (checker/elf.mjs): a program it refuses has no data-only statement
    const m = Elf.modelled(code);
    if (!m.ok) die(m.reason);
    writeFileSync(tmp, code);
    // the kit's generator writes the definition and its lemmas; the definition must be the checker's, to the letter
    const g = spawnSync(process.execPath, [specGen(project), tmp, 'prog'], { encoding: 'utf8', maxBuffer: 1 << 30 });
    if (g.status !== 0) die(`the kit's generator refuses these bytes: ${g.stderr.slice(0, 300)}`);
    if (Elf.defOf(g.stdout) !== Elf.builtLean(m.decode)) die('the kit\'s generator and the checker\'s decoder do not write the same definition for these bytes: the kit in this project is not the pinned one');
    writeFileSync(join(project, 'Bounty', 'Built.lean'), g.stdout.replace(basename(tmp), 'program.so'));
    const dg = digest(code), prog = s.build.of ? `(${s.build.of} ${s.build.const})` : s.build.const;
    console.log(`${Object.keys(s.files).length} files of ${opt.standard} and Bounty/Built.lean (the decoding of ${dg.length} bytes, sha256 ${dg.sha256}) are in ${project}.`);
    console.log(`The project needs a library for them:  [[lean_lib]]\n                                       name = "Bounty"`);
    console.log(`Prove, in a module of yours, for one slot (${Object.keys(s.slots).join(', ')}) and your adapter A : ${s.adapter ?? 'the standard\'s adapter type'}:\n`);
    console.log(`    theorem Solution.target : ${Object.values(s.slots)[0].const} ${prog} A := …\n`);
    console.log('(or `def Bounty.Target : Prop := <that>` and `theorem Solution.target : Bounty.Target`). Then: lf-prove export, lf-prove verify.');
  } else if (cmd === 'export') {
    const project = resolve(args[0] ?? die('export PROJECT MODULE')), mod = args[1] ?? die('export PROJECT MODULE');
    if (!/^[A-Za-z0-9_.]+$/.test(mod)) die('MODULE: a module name');
    const out = resolve(opt.out || `${mod}.ndjson.gz`), raw = join(cache(project), 'export.ndjson');
    if (lake(project, ['build', mod]) !== 0) die(`${mod} does not build`);
    if (lake(project, ['env', 'leanexport', mod, '--', 'Solution.target'], { out: openFd(raw) }) !== 0) die('leanexport failed (is there a theorem Solution.target in that module\'s scope?)');
    await pipeline(createReadStream(raw), createGzip({ level: 6 }), createWriteStream(out));
    const manifest = { v: 1, kind: 'lean-farms export upload', file: basename(out), sha256: await sha256File(out), bytes: statSync(out).size, unpacked: statSync(raw).size, module: mod, theorem: 'Solution.target', standard: opt.standard ?? null, bound: null };
    rmSync(raw, { force: true });
    if (opt.standard) {
      const bt = builtTable(project, opt.standard);
      const b = bind(['check', out, '--trusted', trustedTable(project, opt.standard), ...(bt ? ['--built', bt] : []), '--standards', Std.configFile(), '--standard', opt.standard, ...(process.env.LF_ALLOW_SOURCE ? ['--allow-source'] : [])]);
      manifest.bound = b.json?.ok ? { slot: b.json.slot, level: b.json.level, adapter: b.json.adapter, adapter_term: b.json.adapter_term, trusted: b.json.trusted, built: b.json.built } : { refused: b.json?.reason ?? b.err };
    }
    writeFileSync(out.replace(/(\.ndjson)?\.gz$/, '') + '.json', JSON.stringify(manifest, null, 1) + '\n');
    console.log(JSON.stringify(manifest, null, 1));
    if (manifest.bound?.refused) die(`the binding program refuses this export: ${manifest.bound.refused}`);
  } else if (cmd === 'verify') {
    const upload = resolve(args[0] ?? die('verify UPLOAD --project PROJECT --standard ID')), project = resolve(opt.project ?? die('--project PROJECT')), id = opt.standard ?? die('--standard ID');
    const Data = await import('../checker/data.mjs'), L = Data.LIMITS();
    if (statSync(upload).size > L.exportGz) die(`the upload is over ${L.exportGz} bytes compressed`);
    if (opt.docker) {
      // the checker's own code and sandbox; the tables are made in the sandbox too (kept under the project)
      process.env.LPM_STATE = process.env.LPM_STATE || join(cache(project), 'state');
      // the data environment's image (envs.json: the one marked `data`), by its digest
      const denv = JSON.parse(readFileSync(join(root, 'checker', 'envs.json'), 'utf8')).find((e) => e.data);
      if (denv && !process.env.LPM_IMAGE) process.env.LPM_IMAGE = denv.digest;
      const so = join(cache(project), 'program.so');
      const r = Data.checkExport(id, upload, { built: existsSync(so) ? Data.builtTable(id, readFileSync(so)) : null, allowSource: !!process.env.LF_ALLOW_SOURCE });
      console.log(r.log); console.log(JSON.stringify({ result: r.result, reason: r.reason, tools: r.tools, slot: r.bound?.slot, level: r.bound?.level, adapter: r.bound?.adapter }));
      process.exit(r.result === 'accept' ? 0 : 1);
    }
    const norm = join(cache(project), 'norm.ndjson');
    const bt = builtTable(project, id);
    const b = bind(['check', upload, '--trusted', trustedTable(project, id), ...(bt ? ['--built', bt] : []), '--standards', Std.configFile(), '--standard', id, '--norm', norm, '--max-bytes', String(L.exportBytes), ...(process.env.LF_ALLOW_SOURCE ? ['--allow-source'] : [])]);
    if (!b.json?.ok) { console.log(`bind: refused: ${b.json?.reason ?? b.err}`); console.log('verdict: rejected'); process.exit(1); }
    console.log(`bind: slot ${b.json.slot}, ${b.json.level} level, adapter ${b.json.adapter} (${b.json.adapter_term})`);
    const lc = lake(project, ['env', 'leanchecker', '--from-export', norm], { limit: L.kernelCpu });
    if (lc !== 0) { console.log(`leanchecker: refused (exit ${lc}${lc === 152 || lc === 137 ? ': its CPU limit' : ''})`); console.log('verdict: rejected'); process.exit(1); }
    const cfg = join(cache(project), 'nanoda.json');
    writeFileSync(cfg, JSON.stringify({ export_file_path: norm, permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'], unpermitted_axiom_hard_error: true, nat_extension: true, string_extension: true, pp_declars: [], pp_to_stdout: false, print_success_message: true }));
    // the checker's second kernel is nanoda 0.4.33 or later (its data environment); the Lean release ships 0.4.17.
    // NANODA names another nanoda_bin (built from github.com/ammkrn/nanoda_lib); --docker runs the checker's own.
    const nanoda = process.env.NANODA || 'nanoda_bin';
    const ver = /nanoda_bin (\d+)\.(\d+)\.(\d+)/.exec(spawnSync('bash', ['-c', 'lake env "$0" --help 2>/dev/null | head -n 1', nanoda], { cwd: project, encoding: 'utf8' }).stdout || '');
    const old = !ver || Number(ver[1]) * 1e6 + Number(ver[2]) * 1e3 + Number(ver[3]) < 4033;
    const nd = lake(project, ['env', nanoda, cfg], { limit: L.kernelCpu });
    rmSync(norm, { force: true });
    if (nd !== 0) { console.log(`nanoda: refused (exit ${nd})`); console.log('verdict: rejected'); process.exit(1); }
    if (old) console.log(`note: this nanoda is ${ver ? ver.slice(1).join('.') : 'of an unknown version'}; the checker runs 0.4.33, which checks more. Set NANODA to a 0.4.33 build, or use --docker, to run the checker's second kernel.`);
    console.log(`verdict: accepted${old ? ' by Lean\'s kernel and by an older nanoda than the checker\'s' : ''} (slot ${b.json.slot}; the upload's sha256 is ${await sha256File(upload)})`);
  } else if (cmd === 'adapter') {
    const project = resolve(args[0] ?? die('adapter PROJECT MODULE CONSTANT')), [, mod, name] = args, id = opt.standard ?? die('--standard ID');
    if (!mod || !name || !/^[A-Za-z0-9_.]+$/.test(mod)) die('adapter PROJECT MODULE CONSTANT');
    const raw = join(cache(project), 'adapter.ndjson');
    if (lake(project, ['build', mod]) !== 0) die(`${mod} does not build`);
    if (lake(project, ['env', 'leanexport', mod, '--', name], { out: openFd(raw) }) !== 0) die('leanexport failed');
    const b = bind(['adapter', raw, name, '--trusted', trustedTable(project, id), '--standards', Std.configFile(), '--standard', id]);
    rmSync(raw, { force: true });
    if (!b.json?.ok) die(`refused: ${b.json?.reason ?? b.err}`);
    console.log(`adapter ${b.json.adapter}\n\n${b.json.adapter_text}`);
  } else if (cmd === 'statement') {
    const bytes = await codeOf(), m = Elf.modelled(bytes);
    if (!m.ok) die(m.reason);
    const s = std(opt.standard), code = digest(bytes), cluster = opt.cluster || 'devnet';
    if (!s.slots[opt.slot]) die(`--slot: one of ${Object.keys(s.slots).join(', ')}`);
    const envs = JSON.parse(readFileSync(join(root, 'checker', 'envs.json'), 'utf8')).filter((e) => e.data);
    if (!envs.length) die('no environment in checker/envs.json takes data-only statements');
    const d = descriptor({ standard: opt.standard, trusted: s.data.trusted, slot: opt.slot, cluster, program: opt.program ?? die('--program ADDRESS'), code_sha256: code.sha256, code_length: code.length, adapter: opt.adapter || 'any', env: envs[0].name });
    const out = { descriptor: d, text: descriptorText(d), post: { statement_hash: descriptorHash(d), env_hash: envs[0].digest.replace(/^sha256:/, ''), build_hash: d.code_sha256, program_id: d.program } };
    if (opt.api) { const r = await fetch(`${opt.api.replace(/\/$/, '')}/api/standard-statements`, { method: 'POST', headers: { 'content-type': 'application/json' }, body: out.text }); out.posted = { status: r.status, answer: await r.json().catch(() => null) }; }
    console.log(JSON.stringify(out, null, 1));
  } else if (cmd === 'commitment') {
    const [upload, bounty, payee] = args;
    if (!upload || !bounty || !payee) die('commitment UPLOAD BOUNTY PAYEE');
    console.log(C.commitment(bounty, payee, await sha256File(upload)));
  } else {
    console.error(readFileSync(fileURLToPath(import.meta.url), 'utf8').split('\n').slice(1, 26).map((l) => l.replace(/^\/\/ ?/, '')).join('\n'));
    process.exit(2);
  }
} catch (e) { die(e.message); }
