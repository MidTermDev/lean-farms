#!/usr/bin/env node
// The signer (DESIGN.md §3.4, §3.5 S1-S5, §3.8). It never runs submission code and never loads a submission's
// .olean: it reads archives and packages in memory (common.mjs), and runs the kernels and Compare.lean on exports
// in a sandbox without network (sandbox.sh); the statement's own build for X_S (preflight) also runs there.
//
//   node sign.mjs preflight PACKAGE [JOB.json]            → signed preflight record (and X_S cached by statement hash)
//   node sign.mjs check JOB.json DIR                      → signed verdict record; Award if due (LPM_SEND=1 sends it)
//        JOB.json as /internal/jobs gives it; DIR holds package.tar.gz, archive.tar.gz (absent: lapsed check),
//        solution.ndjson, build.log, rc (the build host's export, log and exit code)
//   node sign.mjs kernels XS.ndjson SOLUTION.ndjson       → S3 only: leanchecker, nanoda, Compare (and con-ron)
//   node sign.mjs verify SIGNED.json                      → checks a signed record or receipt
//   node sign.mjs serve                                   → the loop over /internal/jobs?role=sign (§5.4)
//   node sign.mjs preflight-data DESCRIPTOR.json          → signed preflight record of a standard-slot statement (§3.12)
//
// The data-only path (§3.12, data.mjs): a statement that is a descriptor (a standard's slot of a program's code on
// chain) has no package, and a submission to its bounty is an export file, not sources. Nothing of either is built:
// the allow-list does not apply to them. A job is on this path only if the descriptor it carries hashes to the
// statement hash (for a check: the one on chain).
//
// Settings (environment): LPM_KEY (checker keypair file), LPM_CLUSTER (devnet), LPM_RPC, LPM_MARKET, LPM_CONFIG
// (official config), LPM_REVEAL (R, seconds; 600), LPM_ENV (lean-4.36.0-kit-0.2.0), LPM_STATE (state dir: X_S cache,
// record log), LPM_BACKEND_KEY (the backend's receipt key, base58), LPM_CHAIN_FIXTURE (tests: chain reads from a
// JSON file instead of RPC), LPM_API and LPM_TOKEN or LPM_TOKEN_FILE (serve), LPM_SEND=1 (send Award transactions), LPM_ALLOW (the
// allow-list file, or "open"; common.mjs). Under an allow-list a statement is built only if a listed wallet signed
// its upload (the job's statement_auth), and a submission is checked only if a listed wallet signed its Submit; a
// lapsed record (nothing built) is signed for anyone.
import { readFileSync, writeFileSync, mkdirSync, existsSync, appendFileSync, mkdtempSync, rmSync, copyFileSync, chmodSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { tmpdir } from 'node:os';
import { spawnSync } from 'node:child_process';
import * as C from './common.mjs';
import * as Std from './standards.mjs';
import * as Data from './data.mjs';
import * as Elf from './elf.mjs';
import { chainMatch as chainMatchOf, readProgram, digest } from '../server/programdata.mjs';

const E = process.env;
const cfg = {
  cluster: E.LPM_CLUSTER || 'devnet', rpc: E.LPM_RPC, market: E.LPM_MARKET || '', config: E.LPM_CONFIG || '',
  R: Number(E.LPM_REVEAL || 600), env: E.LPM_ENV || 'lean-4.36.0-kit-0.2.0', state: E.LPM_STATE || join(C.HERE, 'state'),
  kernelTimeout: Number(E.LPM_KERNEL_TIMEOUT || 1800), otherCluster: E.LPM_OTHER_CLUSTER || '', otherRpc: E.LPM_OTHER_RPC || '',
};
// Environments (envs.json): a bounty names one by its digest, and this signer serves every one listed, each in
// its own image. LPM_ENV is the default (a package's bounty.json names its own); an environment marked `data`
// is one whose two kernels the data-only path may rely on (§3.12: nanoda 0.4.33 or later).
const ENVS = JSON.parse(readFileSync(join(C.HERE, 'envs.json'), 'utf8')).map((e) => ({ ...e, hash: String(e.digest).replace(/^sha256:/, '') }));
const ENV = ENVS.find((e) => e.name === cfg.env) ?? C.fail(`unknown env ${cfg.env}`);
const envHash = ENV.hash;
const IMAGE0 = E.LPM_IMAGE; // (as given: the default environment's image; another environment runs by its digest)
/** Makes `env` the environment of the sandboxes started from here on (sandbox.sh reads LPM_IMAGE). */
function useEnv(env) {
  if (env.name === cfg.env) { if (IMAGE0 === undefined) delete process.env.LPM_IMAGE; else process.env.LPM_IMAGE = IMAGE0; } else process.env.LPM_IMAGE = E[`LPM_IMAGE_${env.name.replace(/[^A-Za-z0-9]/g, '_')}`] || env.digest;
  return env;
}
const ZERO = '0'.repeat(64);
const now = () => Math.floor(Date.now() / 1000);
const commit = () => spawnSync('git', ['-C', C.HERE, 'rev-parse', 'HEAD'], { encoding: 'utf8' }).stdout.trim() || 'unknown';
mkdirSync(join(cfg.state, 'xs'), { recursive: true });

// ---- S3: the kernels and the comparison, each in its own sandbox, verdict by exit code ----
export function kernels(xsFile, solFile, pp = true) {
  const d = mkdtempSync(join(tmpdir(), 'lpm-k-'));
  chmodSync(d, 0o755); // read by the sandbox's user 65534 (the files below are written 0644)
  try {
    copyFileSync(solFile, join(d, 'solution.ndjson')); chmodSync(join(d, 'solution.ndjson'), 0o644);
    if (xsFile) { copyFileSync(xsFile, join(d, 'xs.ndjson')); chmodSync(join(d, 'xs.ndjson'), 0o644); }
    writeFileSync(join(d, 'nanoda.json'), JSON.stringify({ export_file_path: '/in/e/solution.ndjson', permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
      unpermitted_axiom_hard_error: true, nat_extension: true, string_extension: true, pp_declars: pp ? ['Bounty.Target'] : [], pp_to_stdout: pp, print_success_message: true }));
    const run = (args, t = cfg.kernelTimeout) => C.sandbox(args, { input: { e: d }, timeout: t });
    const lc = run(['leanchecker', '--from-export', '/in/e/solution.ndjson']);
    const nd = run(['nanoda_bin', '/in/e/nanoda.json']);
    const cmp = xsFile ? run(['lean', '--run', '/compare/Compare.lean', '/in/e/xs.ndjson', '/in/e/solution.ndjson'])
      : run(['lean', '--run', '/compare/Compare.lean', '/in/e/solution.ndjson']);
    const cr = run(['con-ron', '--jobs=2', '/in/e/solution.ndjson'], 600);
    const word = (r, ok) => r.rc === 124 ? 'timeout' : r.rc === 125 ? 'error' : ok ? 'accept' : 'reject';
    const tools = {
      leanchecker: word(lc, lc.rc === 0 && lc.out.includes('Lean default kernel accepts the solution')),
      nanoda: word(nd, nd.rc === 0 && /Checked \d+ declarations with no (typechecker )?errors/.test(nd.out)),
      compare: word(cmp, cmp.rc === 0 && cmp.out.trim().endsWith('compare: accept')),
      con_ron: cr.rc === 124 ? 'timeout' : cr.rc === 0 ? 'accepted' : /declin/i.test(cr.out) ? 'declined' : 'rejected',
    };
    const print = nd.out.split('\n').filter((l) => l && !/^Checked \d+ declarations/.test(l)).join('\n').trim();
    const log = `## leanchecker (rc ${lc.rc})\n${lc.out}\n## nanoda (rc ${nd.rc})\n${nd.out}\n## compare (rc ${cmp.rc})\n${cmp.out}\n## con-ron (rc ${cr.rc}, advisory)\n${cr.out}\n`;
    const req = [tools.leanchecker, tools.nanoda, tools.compare];
    const result = req.every((x) => x === 'accept') ? 'accept' : req.some((x) => x === 'timeout' || x === 'error') ? 'error' : 'reject';
    // the two kernels disagreeing is an error for the owner, not a verdict (§3.5). nanoda also refuses axioms
    // outside the three, which leanchecker does not judge: a nanoda refusal is a disagreement only when Compare
    // (which checks the axioms) accepts.
    const disagree = (tools.leanchecker === 'reject' && tools.nanoda === 'accept') ||
      (tools.leanchecker === 'accept' && tools.nanoda === 'reject' && tools.compare === 'accept');
    const reason = disagree ? 'the two kernels disagree' : result === 'accept' ? '' :
      tools.compare === 'reject' ? lastLine(cmp.out) : tools.leanchecker !== 'accept' ? `leanchecker: ${(lc.out.split('\n').find((l) => /rejects/.test(l)) || lastLine(lc.out)).slice(0, 300)}` :
      `nanoda: ${(nd.out.split('\n').find((l) => /error/i.test(l)) || lastLine(nd.out)).slice(0, 300)}`;
    return { result: disagree ? 'error' : result, reason, tools, print, log };
  } finally { rmSync(d, { recursive: true, force: true }); }
}
// the most telling line of a failed build's log
const buildReason = (log) => `build: ${(log.split('\n').find((l) => /^(sandbox: |export: larger)/.test(l)) ||
  log.split('\n').find((l) => /^error: /.test(l)) || lastLine(log) || 'failed').replace(/^error: /, '').slice(0, 300)}`;
const lastLine = (s) => (s.trim().split('\n').filter((l) => l.trim()).pop() || '').slice(0, 300);

// ---- the chain (S1): the bounty account and the Submit of an index; RPC, or a fixture for tests ----
const MAGIC_BOUNTY = Buffer.from('LPMBNTY1');
export function parseBounty(data) {
  if (data.length !== 448 || !data.subarray(0, 8).equals(MAGIC_BOUNTY)) C.fail('not a bounty account');
  const k = (o) => C.b58enc(data.subarray(o, o + 32)), h = (o) => C.hex(data.subarray(o, o + 32)), u = (o) => Number(data.readBigUInt64LE(o));
  return { state: data[8], kind: data[9], submissions: data.readUInt32LE(12), config: k(16), sponsor: k(48), expiry: u(184), grace: u(192),
    program_id: h(208), build_hash: h(240), statement_hash: h(272), env_hash: h(304) };
}
async function chain(bounty, index) {
  if (E.LPM_CHAIN_FIXTURE) {
    const f = JSON.parse(readFileSync(E.LPM_CHAIN_FIXTURE, 'utf8'));
    const a = f.accounts[bounty] ?? C.fail('bounty account not found');
    return { now: f.now, owner: a.owner, data: Buffer.from(a.data, 'base64'), submit: f.submits[`${bounty}:${index}`] ?? null };
  }
  if (!cfg.rpc) C.fail('LPM_RPC is not set');
  const r = (m, p) => C.rpc(cfg.rpc, m, p), fin = { commitment: 'finalized' };
  const t = await r('getBlockTime', [await r('getSlot', [fin])]);
  const acc = await r('getAccountInfo', [bounty, { encoding: 'base64', ...fin }]);
  if (!acc?.value) C.fail('bounty account not found');
  const submit = await C.submitOnChain({ rpc: cfg.rpc, market: cfg.market }, bounty, index);
  return { now: t, owner: acc.value.owner, data: Buffer.from(acc.value.data[0], 'base64'), submit };
}
export const findSubmit = (tx, bounty, index) => C.findSubmit(tx, cfg.market, bounty, index);

// ---- records: the log, its chain, signatures ----
const logFile = () => join(cfg.state, 'records.jsonl');
const records = () => existsSync(logFile()) ? readFileSync(logFile(), 'utf8').split('\n').filter(Boolean).map((l) => JSON.parse(l)) : [];
// serve takes the chain's head from the backend before each job (the published chain is the backend's), and takes
// a record back out of the log if the backend did not store it
let head = null;
const prevHash = () => head ?? records().at(-1)?.verdict_hash ?? ZERO;
function publish(rec) {
  const key = C.loadKey(E.LPM_KEY ?? C.fail('LPM_KEY is not set'));
  const s = C.signRecord(rec, key);
  appendFileSync(logFile(), JSON.stringify(s) + '\n');
  return { signed: s, key };
}
function unpublish(s) {
  const lines = readFileSync(logFile(), 'utf8').split('\n').filter(Boolean);
  if (lines.length && JSON.parse(lines.at(-1)).verdict_hash === s.verdict_hash) writeFileSync(logFile(), lines.slice(0, -1).map((l) => l + '\n').join(''));
}

// ---- preflight (§3.4) ----
export async function preflight(pkgPath, job = {}) {
  // the allow-list: this function builds the package, so it is the one place that decides
  if (!C.statementWallet(job, readFileSync(pkgPath), cfg.cluster)) C.fail('not built: no allow-listed wallet signed this package\'s upload');
  const started = now(), flags = [];
  const base = { v: 1, kind: 'preflight', cluster: cfg.cluster, statement_hash: '', env_hash: envHash, build_hash: '', program: '', x_s_sha256: '',
    kernel_print: '', flags, sanity: { satisfiable: false, discriminates: false }, tools: {}, chain_match: 'none', result: 'refused', reason: '' };
  const done = (o) => {
    const r = { ...base, ...o, started, finished: now(), checker_commit: commit(), prev: prevHash() };
    return publish(Object.fromEntries((r.standard ? C.PREFLIGHT_KEYS_STD : C.PREFLIGHT_KEYS).map((k) => [k, r[k]]))).signed;
  };
  let files, bj;
  try { files = C.readPackage(pkgPath); bj = C.bountyJson(files); } catch (e) { return done({ reason: `package: ${e.message}` }); }
  base.statement_hash = C.manifestHash(files);
  base.program = bj.program ?? '';
  const penv = ENVS.find((e) => e.name === bj.env);
  if (!penv) return done({ reason: `bounty.json env ${bj.env} is not an environment of this checker (${ENVS.map((e) => e.name).join(', ')})` });
  base.env_hash = useEnv(penv).hash;
  // a statement may be about a program on the other cluster (LPM_OTHER_CLUSTER, read through LPM_OTHER_RPC:
  // account reads only, for the build match); the record's `cluster` stays the market's, where the bounty lives
  if (bj.cluster !== cfg.cluster && !(bj.cluster === cfg.otherCluster && cfg.otherRpc && bj.program)) return done({ reason: `bounty.json cluster ${bj.cluster} is not ${cfg.cluster}` });
  const so = files.find((f) => f.path === 'program.so');
  const errs = C.lintFiles(files.filter((f) => !(so && f.path === 'Bounty/Built.lean')));
  base.tools.lint = errs.length ? 'reject' : 'accept';
  if (errs.length) return done({ reason: `lint: ${errs.slice(0, 20).join('; ')}` });
  if (so) {
    base.build_hash = C.hex(C.sha256(so.data));
    try { const s = C.sbpfScan(so.data); if (s.version !== 3) flags.push(`NOT_SBPF_V3:${s.version}`); if (s.unmodelled.length) flags.push(`UNMODELLED_SYSCALL:${s.unmodelled.join(',')}`); }
    catch { flags.push('BAD_ELF'); }
    base.chain_match = await chainMatch(bj.program, so.data, bj.cluster === cfg.cluster ? cfg.rpc : cfg.otherRpc);
    if (base.chain_match === 'differs') flags.push('CHAIN_DIFFERS');
    if (base.chain_match === 'not_checked') flags.push('CHAIN_NOT_CHECKED');
  } else flags.push('MODEL_LEVEL');
  if (!files.some((f) => f.path === 'Bounty/Sanity.lean')) flags.push('NO_SANITY');
  // build Bounty and export X_S in the sandbox
  const out = mkdtempSync(join(tmpdir(), 'lpm-p-'));
  try {
    const b = spawnSync('bash', [join(C.HERE, 'build.sh'), 'statement', pkgPath, out], { encoding: 'utf8' });
    const blog = readFileSync(join(out, 'build.log'), 'utf8');
    base.tools.build = b.status === 0 ? 'ok' : 'failed';
    if (b.status !== 0 || !existsSync(join(out, 'xs.ndjson'))) return done({ reason: buildReason(blog) });
    for (const [p, f] of [['trivial', 'TRIVIAL'], ['refuted', 'REFUTED']]) if (blog.includes(`probe ${p}: proved`)) flags.push(f);
    const xs = join(out, 'xs.ndjson'), k = kernels(null, xs);
    Object.assign(base.tools, { leanchecker: k.tools.leanchecker, nanoda: k.tools.nanoda, compare: k.tools.compare, con_ron: k.tools.con_ron });
    base.kernel_print = k.print;
    if (k.result !== 'accept') return done({ reason: k.reason || 'kernels' });
    for (const t of ['satisfiable', 'discriminates']) {
      const f = join(out, `sanity-${t}.ndjson`);
      if (!existsSync(f)) continue;
      const s = kernels(null, f, false); // both kernels, nanoda with the axiom whitelist (Compare's statement mode does not apply)
      base.sanity[t] = s.tools.leanchecker === 'accept' && s.tools.nanoda === 'accept';
    }
    if (flags.includes('NO_SANITY') === false && !base.sanity.satisfiable) flags.push('NO_SATISFIABLE');
    const xsBytes = readFileSync(xs);
    base.x_s_sha256 = C.hex(C.sha256(xsBytes));
    writeFileSync(join(cfg.state, 'xs', `${base.statement_hash}.ndjson`), xsBytes);
    const tag = standardOf(files, out, xs, !!so);
    if (tag.named && !tag.standard) flags.push('STANDARD_NOT_RECOGNISED');
    return done({ result: 'ok', ...(tag.standard && { standard: tag.standard, slot: tag.slot, level: tag.level, adapter: tag.adapter }) });
  } finally { rmSync(out, { recursive: true, force: true }); }
}
// Program on chain = program.so followed by zeros? (the rule and the reader the backend's directory uses too)
async function chainMatch(program, so, url = cfg.rpc) {
  if (!program || !url || E.LPM_CHAIN_FIXTURE) return 'not_checked';
  return chainMatchOf((m, p) => C.rpc(url, m, p), program, so);
}
// Standard statements (§9.4): { named, standard, slot, level, adapter }. A package gets a slot only if it carries a standard's
// pinned files unchanged (standards.mjs, on the bytes) and Bounty.Target applies the slot's constant as those files
// declare it: read from the built library inside the sandbox (standard.json, which also says which module declares
// the constant), and read again here from the export the kernels just accepted.
function standardOf(files, out, xs, pinsBuild) {
  const { named, carried } = Std.candidates(files);
  if (!carried.length) return { named: named.length > 0 };
  let built = null, exported = null;
  try { built = JSON.parse(readFileSync(join(out, 'standard.json'), 'utf8')); } catch {}
  const d = mkdtempSync(join(tmpdir(), 'lpm-h-'));
  chmodSync(d, 0o755);
  try {
    copyFileSync(xs, join(d, 'xs.ndjson')); chmodSync(join(d, 'xs.ndjson'), 0o644);
    const r = C.sandbox(['lean', '--run', '/checker/Standard.lean', 'export', '/in/e/xs.ndjson'], { input: { e: d }, timeout: 600 });
    if (r.rc === 0) try { exported = JSON.parse(r.out.trim().split('\n').pop()); } catch {}
  } finally { rmSync(d, { recursive: true, force: true }); }
  const all = Std.load();
  for (const id of carried) { const t = Std.slotOf(all[id], built, exported, pinsBuild); if (t) return { named: true, standard: id, slot: t.slot, level: t.level, adapter: Std.adapterHash(all[id], files, built, pinsBuild, t.level) }; }
  return { named: true };
}

// ---- preflight of a standard-slot statement (§3.12): no package, nothing of the sponsor's is built ----
// The program's code is read from the chain here (or, in tests, from the fixture's `programs`); the statement names
// it by hash, so a preflight is of the code on chain now. What is elaborated is the decoding OUR generator writes
// from those bytes (data.mjs builtTable), in the sandbox, once per code.
async function codeOnChain(program, url) {
  if (E.LPM_CHAIN_FIXTURE) { const b = JSON.parse(readFileSync(E.LPM_CHAIN_FIXTURE, 'utf8')).programs?.[program]; return b ? Buffer.from(b, 'base64') : null; }
  if (!url) C.fail('no RPC for the program\'s cluster');
  return (await readProgram((m, p) => C.rpc(url, m, p), program, { keep: true, commitment: 'finalized' })).bytes ?? null;
}
export async function preflightData(desc) {
  const started = now(), flags = [];
  const base = { v: 1, kind: 'preflight', cluster: cfg.cluster, statement_hash: '', env_hash: envHash, build_hash: '', program: '', x_s_sha256: '',
    kernel_print: '', flags, sanity: { satisfiable: false, discriminates: false }, tools: {}, chain_match: 'none', result: 'refused', reason: '' };
  const done = (o) => {
    const r = { ...base, ...o, started, finished: now(), checker_commit: commit(), prev: prevHash() };
    return publish(Object.fromEntries((r.standard ? C.PREFLIGHT_KEYS_STD : C.PREFLIGHT_KEYS).map((k) => [k, r[k]]))).signed;
  };
  let d;
  try { d = Data.descriptor(desc); } catch (e) { C.fail(`not a standard statement: ${e.message}`); } // (nothing to sign: it has no hash)
  Object.assign(base, { statement_hash: Data.descriptorHash(d), build_hash: d.code_sha256, program: d.program });
  let std;
  try { std = Data.standard(d.standard); } catch (e) { return done({ reason: e.message }); }
  const denv = ENVS.find((e) => e.name === d.env);
  if (!denv?.data) return done({ reason: `env ${d.env} is not an environment the data-only path uses (${ENVS.filter((e) => e.data).map((e) => e.name).join(', ') || 'none'})` });
  base.env_hash = useEnv(denv).hash;
  if (!std.data?.trusted || d.trusted !== std.data.trusted) return done({ reason: `trusted table ${d.trusted} is not the one pinned for ${d.standard}` });
  if (!std.slots[d.slot]) return done({ reason: `${d.slot} is not a slot of ${d.standard}` });
  const url = d.cluster === cfg.cluster ? cfg.rpc : d.cluster === cfg.otherCluster ? cfg.otherRpc : null;
  if (!url && !E.LPM_CHAIN_FIXTURE) return done({ reason: `cluster ${d.cluster} is not read here` });
  let code;
  try { code = await codeOnChain(d.program, url); } catch (e) { C.fail(`chain: ${e.message}`); } // an infrastructure fault: no record, the job is tried again
  if (!code) return done({ reason: 'no program with code at that address' });
  const dg = digest(code);
  if (dg.sha256 !== d.code_sha256 || dg.length !== d.code_length) return done({ chain_match: 'differs', flags: ['CHAIN_DIFFERS'], reason: `the code on chain (${dg.length} bytes, sha256 ${dg.sha256}) is not the code the statement names` });
  base.chain_match = 'match';
  // The record will say "of the program at this address": the bytes must be a program the chain's strict sBPF v3
  // loader loads exactly as we decode it, making only system calls the model knows (elf.mjs). Anything else is
  // refused here, finally, with its flag: no bytecode-level statement exists about a program the model does not describe.
  const m = Elf.modelled(code);
  if (!m.ok) return done({ flags: m.flags, reason: m.reason, tools: { decode: 'refused' } });
  if (d.adapter === 'any') flags.push('ANY_ADAPTER');
  let built;
  try { built = Data.builtTable(d.standard, code); } catch (e) { if (!e.refuse) C.fail(`decoding: ${e.message}`); base.tools.decode = 'failed'; return done({ reason: e.message.slice(0, 400), flags: e.flags?.length ? e.flags : flags }); }
  base.tools.decode = 'ok';
  return done({ result: 'ok', x_s_sha256: built.sha256, kernel_print: Data.statementText(std, d), standard: d.standard, slot: d.slot, level: 'bytecode', adapter: d.adapter });
}

// ---- the check (§3.5 S1-S5) ----
export async function check(job, dir, { award = true } = {}) {
  const started = now();
  const f = (n) => join(dir, n), has = (n) => existsSync(f(n));
  const rec = { v: 1, kind: 'check', cluster: cfg.cluster, market: cfg.market, config: cfg.config, bounty: job.bounty, index: job.index,
    commitment: '', payee: '', archive_sha256: job.archive_sha256 ?? '', statement_hash: job.statement_hash, env_hash: job.env_hash,
    build_hash: '', result: 'error', reason: '', tools: { leanchecker: '', nanoda: '', compare: '', con_ron: '' },
    export_sha256: '', log_sha256: '', started, finished: 0, checker_commit: commit(), prev: '' };
  const done = async (result, reason) => {
    Object.assign(rec, { result, reason: String(reason).slice(0, 500), finished: now(), prev: prevHash() });
    if (result === 'error') return { record: rec, signed: null }; // infrastructure fault: retried, not published
    const { signed } = publish(rec);
    return { record: rec, signed, award: award ? await awardIfDue(rec.bounty) : null };
  };
  // S1: the chain, read by the signer itself
  let ch;
  try { ch = await chain(job.bounty, job.index); } catch (e) { return done('error', `chain: ${e.message}`); }
  let b;
  try { b = parseBounty(ch.data); } catch (e) { return done('rejected', e.message); }
  rec.build_hash = b.build_hash === ZERO ? '' : b.build_hash;
  if (ch.owner !== cfg.market) return done('rejected', 'bounty not owned by the market');
  if (b.config !== cfg.config) return done('rejected', 'bounty of another config');
  if (b.state !== 1) return done('error', 'bounty not OPEN (awarded: retried, in case of a Veto)');
  if (!(ch.now < b.expiry + b.grace)) return done('rejected', 'past expiry + grace');
  if (b.statement_hash !== job.statement_hash || b.env_hash !== job.env_hash) return done('rejected', 'statement or environment differs from the chain');
  const benv = ENVS.find((e) => e.hash === b.env_hash);
  if (!benv) return done('error', `environment ${b.env_hash} is not one of this signer's`);
  useEnv(benv);
  if (job.index >= b.submissions || !ch.submit) return done('error', 'Submit transaction not found');
  rec.commitment = ch.submit.commitment; rec.payee = ch.submit.payee;
  if (!has('archive.tar.gz')) {
    return ch.now > ch.submit.blockTime + cfg.R ? done('lapsed', 'not uploaded within R') : done('error', 'not yet uploaded');
  }
  const arc = readFileSync(f('archive.tar.gz'));
  rec.archive_sha256 = C.hex(C.sha256(arc));
  const rc = job.upload_receipt;
  if (!rc || (E.LPM_BACKEND_KEY && !C.verifyReceipt(rc, E.LPM_BACKEND_KEY)) || rc.receipt.bounty !== job.bounty || rc.receipt.index !== job.index ||
    rc.receipt.archive_sha256 !== rec.archive_sha256) return done('error', 'upload receipt missing or invalid');
  if (rc.receipt.uploaded > ch.submit.blockTime + cfg.R) return done('lapsed', 'uploaded after R');
  if (C.commitment(job.bounty, ch.submit.payee, rec.archive_sha256) !== ch.submit.commitment) return done('rejected', 'archive does not match the commitment');
  // the data-only path: the bounty's statement (on chain) is the hash of the descriptor the job carries
  if (job.descriptor) {
    let d = null; try { d = Data.descriptor(job.descriptor); } catch {}
    if (!d || Data.descriptorHash(d) !== b.statement_hash) return done('error', 'the descriptor is not the bounty\'s statement');
    // the bounty's environment is the descriptor's, and one the data-only path may use
    if (benv.name !== d.env || !benv.data) return done('rejected', `the bounty's environment is not the statement's (${d.env}), or not one the data-only path uses`);
    return checkData(d, f('archive.tar.gz'), rec, done);
  }
  // a source submission: before the archive's rules give a verdict, the statement must be known here as a package
  // (its export kept from the preflight, or the package itself, by its hash): a job that carries neither the
  // descriptor nor the package of the bounty's statement is a fault of whoever handed it out, not a rejection
  const xsKept = existsSync(join(cfg.state, 'xs', `${b.statement_hash}.ndjson`));
  if (!xsKept) {
    let h = null; try { h = has('package.tar.gz') ? C.manifestHash(C.packageFiles(readFileSync(f('package.tar.gz')))) : null; } catch {}
    if (h !== b.statement_hash) return done('error', 'the job carries neither the package nor the descriptor of the bounty\'s statement');
  }
  try { C.archiveFiles(arc); } catch (e) { return done('rejected', `archive: ${e.message}`); }
  // the allow-list: from here on the statement and the submission are built or their exports run through the
  // kernels, so both must come from listed wallets. Not a verdict: nothing is signed, the job waits.
  const wait = (reason) => ({ record: { ...rec, result: 'error', reason }, signed: null, waiting: true });
  const allow = C.allowList();
  if (allow && !allow.has(ch.submit.prover)) return wait(`not checked: the Submit signer ${ch.submit.prover} is not on the allow-list`);
  if (allow && !(has('package.tar.gz') && C.statementWallet(job, readFileSync(f('package.tar.gz')), cfg.cluster))) return wait('not checked: no allow-listed wallet signed the statement package\'s upload');
  // S2: X_S, from the preflight cache (built now if missing)
  const xs = join(cfg.state, 'xs', `${b.statement_hash}.ndjson`);
  if (!existsSync(xs)) {
    if (!has('package.tar.gz')) return done('error', 'no X_S and no package');
    if (C.manifestHash(C.packageFiles(readFileSync(f('package.tar.gz')))) !== b.statement_hash) return done('error', 'package does not match statement_hash');
    const p = await preflight(f('package.tar.gz'), job);
    if (p.record.result !== 'ok') return done('error', `preflight: ${p.record.reason}`);
  }
  // the build host's result (untrusted: only the export is used, and re-checked)
  const log = has('build.log') ? readFileSync(f('build.log')) : Buffer.alloc(0);
  rec.log_sha256 = C.hex(C.sha256(log));
  const brc = has('rc') ? readFileSync(f('rc'), 'utf8').trim() : '1';
  if (brc !== '0' || !has('solution.ndjson')) return done('rejected', buildReason(log.toString('utf8')));
  rec.export_sha256 = C.hex(C.sha256(readFileSync(f('solution.ndjson'))));
  // S3
  const k = kernels(xs, f('solution.ndjson'));
  rec.tools = k.tools;
  writeFileSync(join(cfg.state, `${rec.export_sha256}.kernels.log`), k.log);
  if (k.result === 'error') return done('error', k.reason);
  if (k.result !== 'accept') return done('rejected', k.reason);
  return done('accepted', '');
}
// A submission to a standard-slot bounty (§3.12): the upload is an export, read as data. Bound by inside/bind.mjs,
// checked by both kernels (data.mjs checkExport); accepted when it proves the bounty's slot, of the decoding of
// the code the statement names, with the adapter the statement fixes (or any). No allow-list: nothing is built.
async function checkData(d, upload, rec, done) {
  // the record's five more keys, in their place (CHECK_KEYS_STD)
  const finish = (result, reason, bound = null, textSha = '') => {
    const extra = { standard: d.standard, slot: bound?.slot ?? '', level: bound?.level ?? '', adapter: bound?.adapter ?? '', adapter_text_sha256: textSha };
    const r = Object.fromEntries(C.CHECK_KEYS_STD.map((k) => [k, k in extra ? extra[k] : rec[k]]));
    for (const k of Object.keys(rec)) delete rec[k];
    Object.assign(rec, r);
    return done(result, reason);
  };
  rec.build_hash = d.code_sha256;
  if (statSync(upload).size > Data.LIMITS().exportGz) return finish('rejected', `the upload is over ${Data.LIMITS().exportGz} bytes`);
  let built;
  try {
    const std = Data.standard(d.standard);
    if (!std.data?.trusted || std.data.trusted !== d.trusted) return finish('error', 'the statement\'s trusted table is not this checker\'s');
    built = Data.builtTableOf(d.standard, d.code_sha256);
    if (!built) {
      // the decoding is kept from the preflight; if it is gone, it is made again from the chain while the code is still there
      const url = d.cluster === cfg.cluster ? cfg.rpc : d.cluster === cfg.otherCluster ? cfg.otherRpc : null;
      const code = await codeOnChain(d.program, url);
      if (!code || digest(code).sha256 !== d.code_sha256) return finish('error', 'the decoding of the statement\'s code is not kept here, and the chain has other code now');
      built = Data.builtTable(d.standard, code);
    }
  } catch (e) { return e.refuse ? finish('rejected', `the statement's program is not one the model describes: ${e.message}`) : finish('error', `decoding: ${e.message}`); }
  // again, when the code is still on chain: a table is kept only for a program the strict check passed, and this
  // reads the bytes themselves once more (a kept table from another checker's state would not be believed)
  try {
    const url = d.cluster === cfg.cluster ? cfg.rpc : d.cluster === cfg.otherCluster ? cfg.otherRpc : null;
    const code = url || E.LPM_CHAIN_FIXTURE ? await codeOnChain(d.program, url) : null;
    if (code && digest(code).sha256 === d.code_sha256) { const m = Elf.modelled(code); if (!m.ok) return finish('rejected', `the statement's program is not one the model describes: ${m.reason}`); }
  } catch { /* the chain could not be read now: the kept table stands */ }
  const k = Data.checkExport(d.standard, upload, { built });
  rec.tools = k.tools; rec.export_sha256 = k.norm_sha256;
  const bound = k.bound?.ok ? k.bound : null;
  rec.log_sha256 = C.hex(C.sha256(Buffer.from(k.log)));
  writeFileSync(join(cfg.state, `${rec.log_sha256}.data.log`), k.log);
  if (k.result === 'error') return finish('error', k.reason, bound);
  if (k.result !== 'accept') return finish('rejected', k.reason, bound);
  if (bound.slot !== d.slot) return finish('rejected', `the export proves slot ${bound.slot}; the bounty asks for ${d.slot}`, bound);
  if (bound.level !== 'bytecode') return finish('rejected', 'not a statement about the bytes on chain', bound);
  if (d.adapter !== 'any' && bound.adapter !== d.adapter) return finish('rejected', `the export's adapter is ${bound.adapter}; the bounty fixes ${d.adapter}`, bound);
  // the adapter as the page shows it: a rendering of the kernel term by the binding program, kept by its hash
  const text = Buffer.from(`${bound.adapter_term}\n\n${bound.adapter_text}${bound.adapter_cut ? '\n\n… (cut: the hash covers all of it)' : ''}\n`);
  const textSha = C.hex(C.sha256(text));
  writeFileSync(join(cfg.state, `${textSha}.adapter.txt`), text);
  return finish('accepted', '', bound, textSha);
}

// S5: Award the lowest accepted index of a bounty once every lower index is resolved (rejected or lapsed by this
// signer). Awards that landed are logged in state/awards.jsonl; this runs only for a bounty the check just read
// OPEN, so an index awarded before was vetoed: it is never awarded again, and counts as resolved.
const awardsFile = () => join(cfg.state, 'awards.jsonl');
// The market config (200 bytes): the checker key in force at time t (a pending checker counts from next_from).
export function checkerAt(data, t) {
  if (data.length !== 200 || !data.subarray(0, 8).equals(Buffer.from('LPMCONF1'))) C.fail('not a market config');
  const from = Number(data.readBigUInt64LE(192));
  return C.b58enc(data.subarray(...(from && t >= from ? [160, 192] : [40, 72])));
}
export async function awardIfDue(bounty) {
  const before = existsSync(awardsFile()) ? readFileSync(awardsFile(), 'utf8').split('\n').filter(Boolean).map((l) => JSON.parse(l)).filter((a) => a.bounty === bounty) : [];
  const vetoed = new Set(before.map((a) => a.index));
  const mine = records().filter((x) => x.record.kind === 'check' && x.record.bounty === bounty);
  const acc = mine.filter((x) => x.record.result === 'accepted' && !vetoed.has(x.record.index)).sort((x, y) => x.record.index - y.record.index)[0];
  if (!acc) return null;
  for (let j = 0; j < acc.record.index; j++)
    if (!vetoed.has(j) && !mine.some((x) => x.record.index === j && ['rejected', 'lapsed'].includes(x.record.result))) return { status: 'waiting', index: acc.record.index, reason: `index ${j} unresolved` };
  const r = acc.record, key = C.loadKey(E.LPM_KEY), live = cfg.rpc && !E.LPM_CHAIN_FIXTURE, rpc = (m, p) => C.rpc(cfg.rpc, m, p);
  const blockhash = live ? (await rpc('getLatestBlockhash', [{ commitment: 'finalized' }])).value.blockhash : '11111111111111111111111111111111';
  const t = C.awardTx({ key, market: r.market, config: r.config, bounty, payee: r.payee, index: r.index, commitment: r.commitment, verdictHash: acc.verdict_hash, blockhash });
  const out = { status: 'due', index: r.index, verdict_hash: acc.verdict_hash, signature: t.signature, tx: t.tx.toString('base64') };
  if (E.LPM_SEND !== '1' || !live) return out;
  const conf = await rpc('getAccountInfo', [cfg.config, { encoding: 'base64', commitment: 'confirmed' }]);
  const inForce = checkerAt(Buffer.from(conf.value.data[0], 'base64'), await rpc('getBlockTime', [await rpc('getSlot', [{ commitment: 'confirmed' }])]));
  if (inForce !== C.b58enc(key.pub)) return { ...out, status: 'not sent', reason: `the checker in force is ${inForce}` };
  await rpc('sendTransaction', [out.tx, { encoding: 'base64', preflightCommitment: 'confirmed' }]);
  for (let i = 0; i < 60; i++) {
    const st = (await rpc('getSignatureStatuses', [[t.signature]])).value[0];
    if (st?.err) return { ...out, status: 'failed', reason: JSON.stringify(st.err) };
    if (st && ['confirmed', 'finalized'].includes(st.confirmationStatus)) {
      appendFileSync(awardsFile(), JSON.stringify({ bounty, index: r.index, verdict_hash: acc.verdict_hash, signature: t.signature }) + '\n');
      return { ...out, status: 'sent' };
    }
    await new Promise((res) => setTimeout(res, 1000));
  }
  return { ...out, status: 'unconfirmed' };
}

// ---- serve: the signer's side of §5.4 ----
async function serve() {
  const A = C.api(E.LPM_API ?? C.fail('LPM_API'), C.apiToken());
  C.allowList(); // (stops here when LPM_ALLOW is not set)
  for (;;) {
    let jobs = [];
    try { await C.syncAllow(A); jobs = await A.jobs('sign', 1); } catch (e) { console.error(e.message); }
    for (const job of jobs) {
      const dir = mkdtempSync(join(tmpdir(), 'lpm-s-'));
      let signed = null;
      // a record reaches the backend before any Award that names it
      const post = async (s) => { signed = s; await A.postResult(job.id, s); signed = null; };
      try {
        head = (await A.last()) ?? ZERO;
        let out;
        if (job.type === 'preflight' && job.descriptor) await post(await preflightData(job.descriptor));
        else if (job.type === 'preflight') {
          writeFileSync(join(dir, 'package.tar.gz'), await A.file(job.statement_file));
          await post(await preflight(join(dir, 'package.tar.gz'), job));
        } else {
          if (job.archive_sha256) writeFileSync(join(dir, 'archive.tar.gz'), await A.file(job.archive_sha256));
          if (job.statement_file) writeFileSync(join(dir, 'package.tar.gz'), await A.file(job.statement_file));
          for (const [n, h] of [['solution.ndjson', job.export_sha256], ['build.log', job.log_sha256]]) if (h) writeFileSync(join(dir, n), await A.file(h));
          writeFileSync(join(dir, 'rc'), String(job.exit_code ?? 1));
          // an infrastructure fault (RPC, the Submit not finalized yet) is tried again here, 5 times, 20 s apart,
          // rather than after the job's lease
          for (let i = 0; ; i++) {
            out = await check(job, dir, { award: false });
            if (out.record.result !== 'error' || out.waiting || i >= 4) break;
            console.log(`job ${job.id} (${job.bounty} #${job.index}): ${out.record.reason}; again in 20 s`);
            await new Promise((ok) => setTimeout(ok, 20000));
          }
          if (!out.signed) console.log(`job ${job.id}: ${out.waiting ? '' : 'error, not published: '}${out.record.reason}`);
          if (out.signed) {
            // what a data-only record names by hash goes first: the kernels' log, the adapter's rendering
            if (out.record.standard) for (const [h, kind, ext] of [[out.record.log_sha256, 'log', 'data.log'], [out.record.adapter_text_sha256, 'adapter', 'adapter.txt']])
              if (h && existsSync(join(cfg.state, `${h}.${ext}`))) await A.putFile(kind, readFileSync(join(cfg.state, `${h}.${ext}`)));
            await post(out.signed);
            const a = await awardIfDue(out.record.bounty);
            if (a) console.log(`award ${out.record.bounty}: ${a.status}${a.index != null ? ` index ${a.index}` : ''}${a.reason ? ` (${a.reason})` : ''}${a.signature && a.status === 'sent' ? ` ${a.signature}` : ''}`);
          }
        }
      } catch (e) { if (signed) unpublish(signed); console.error(`job ${job.id}: ${e.message}`); }
      finally { rmSync(dir, { recursive: true, force: true }); head = null; }
    }
    if (E.LPM_ONCE && jobs.length) return; // tests: one batch of jobs, then exit
    await new Promise((r) => setTimeout(r, jobs.length ? 1000 : 10000));
  }
}

// ---- CLI ----
const [cmd, a, b] = process.argv.slice(2);
try {
  if (cmd === 'preflight') console.log(JSON.stringify(await preflight(a, b ? JSON.parse(readFileSync(b, 'utf8')) : {}), null, 1));
  else if (cmd === 'preflight-data') console.log(JSON.stringify(await preflightData(JSON.parse(readFileSync(a, 'utf8'))), null, 1));
  else if (cmd === 'check') { const r = await check(JSON.parse(readFileSync(a, 'utf8')), b); console.log(JSON.stringify({ record: r.record, signed: r.signed, award: r.award }, null, 1)); process.exit(r.record.result === 'accepted' ? 0 : 1); }
  else if (cmd === 'kernels') { const k = kernels(a, b); console.log(k.log); console.log(JSON.stringify({ result: k.result, reason: k.reason, tools: k.tools })); process.exit(k.result === 'accept' ? 0 : 1); }
  else if (cmd === 'verify') {
    const s = JSON.parse(readFileSync(a, 'utf8'));
    const ok = s.receipt ? C.verifyReceipt(s, s.signer) : C.verifySigned(s);
    console.log(ok ? 'valid' : 'INVALID'); process.exit(ok ? 0 : 1);
  } else if (cmd === 'serve') await serve();
  else { console.error('usage: node sign.mjs preflight PACKAGE [JOB.json] | preflight-data DESCRIPTOR.json | check JOB.json DIR | kernels XS SOLUTION | verify SIGNED.json | serve'); process.exit(2); }
} catch (e) { console.error(`error: ${e.message}`); process.exit(1); }
