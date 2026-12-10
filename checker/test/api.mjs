// node test/api.mjs: the checker's API client side (§5.4) against a mock backend on 127.0.0.1 (this process).
// One check job of the toy statement goes through buildhost.mjs (role=build: fetch by hash, build in the sandbox,
// POST the export) and sign.mjs serve (role=sign: fetch, re-check, sign, POST the record); the record must be
// accepted and its signature valid. A preflight job is then signed the same way. The mock reads the bodies as
// server/index.mjs does (the format of common.mjs api()); server/test/run.mjs drives the real backend with api().
// Then the allow-list (LPM_ALLOW, DESIGN.md §3.11), with a `docker` that only leaves a mark first on PATH: jobs a
// (compromised) backend hands out for wallets that are not listed start no sandbox in either process; and with the
// real sandbox, a listed wallet's jobs are built and signed.
import { createServer } from 'node:http';
import { spawnSync, spawn } from 'node:child_process';
import { mkdtempSync, rmSync, readFileSync, writeFileSync, existsSync, mkdirSync, chmodSync } from 'node:fs';
import { join } from 'node:path';
import { tmpdir } from 'node:os';
import { gzipSync } from 'node:zlib';
import { randomBytes } from 'node:crypto';
import * as C from '../common.mjs';

const root = C.HERE, scratch = mkdtempSync(join(tmpdir(), 'lpm-api-')), token = randomBytes(16).toString('hex');
const tar = (files) => { // minimal ustar
  const b = [];
  for (const f of files) {
    const h = Buffer.alloc(512); h.write(f.path, 0); h.write('0000644\0', 100); h.write('0000000\0', 108); h.write('0000000\0', 116);
    h.write(f.data.length.toString(8).padStart(11, '0') + '\0', 124); h.write('00000000000\0', 136); h.write('0', 156); h.write('ustar\0', 257); h.write('00', 263);
    h.fill(32, 148, 156); let s = 0; for (const x of h) s += x; h.write(s.toString(8).padStart(6, '0') + '\0 ', 148);
    b.push(h, f.data, Buffer.alloc((512 - (f.data.length % 512)) % 512));
  }
  return gzipSync(Buffer.concat([...b, Buffer.alloc(1024)]));
};
const files = new Map(), put = (b) => { const h = C.hex(C.sha256(b)); files.set(h, b); return h; };
const pkg = tar(C.dirFiles(join(root, 'corpus/statements/toy'))), arc = tar(C.dirFiles(join(root, 'corpus/honest/toy')).filter((f) => f.path !== 'case'));
const statementFile = put(pkg), archiveSha = put(arc), statementHash = C.manifestHash(C.packageFiles(pkg));
const envHash = JSON.parse(readFileSync(join(root, 'envs.json'), 'utf8'))[0].digest.replace('sha256:', '');
const k58 = () => C.b58enc(randomBytes(32)), market = k58(), config = k58(), bounty = k58(), payee = k58();
const backend = C.loadKey(join(root, 'keys', 'test-backend.json')), now = Math.floor(Date.now() / 1000);
const d = Buffer.alloc(448); d.write('LPMBNTY1'); d[8] = 1; d.writeUInt32LE(1, 12); C.b58dec(config).copy(d, 16);
d.writeBigUInt64LE(BigInt(now + 3600), 184); d.writeBigUInt64LE(3600n, 192); Buffer.from(statementHash, 'hex').copy(d, 272); Buffer.from(envHash, 'hex').copy(d, 304);
writeFileSync(join(scratch, 'chain.json'), JSON.stringify({ now, accounts: { [bounty]: { owner: market, data: d.toString('base64') } },
  submits: { [`${bounty}:0`]: { commitment: C.commitment(bounty, payee, archiveSha), payee, blockTime: now - 100 } } }));
// the allow-list cases: a listed wallet and one that is not; index 1 committed by the listed wallet, index 2 by the other
mkdirSync(join(scratch, 'k'));
const listed = (C.keygen(join(scratch, 'k', 'listed.json')), C.loadKey(join(scratch, 'k', 'listed.json'))), other = (C.keygen(join(scratch, 'k', 'other.json')), C.loadKey(join(scratch, 'k', 'other.json')));
const L = C.b58enc(listed.pub), N = C.b58enc(other.pub);
writeFileSync(join(scratch, 'allow.txt'), `# the wallets this checker builds for\n${L}   # a listed wallet\n\nnot-an-address\n`);
const authBy = (key, hash = statementHash) => ({ wallet: C.b58enc(key.pub), signature: C.b58enc(key.sign(C.uploadMessage('devnet', hash))) });
{
  const f = JSON.parse(readFileSync(join(scratch, 'chain.json'), 'utf8')), acc = Buffer.from(d); acc.writeUInt32LE(3, 12);
  f.accounts[bounty].data = acc.toString('base64');
  const sub = (prover) => ({ commitment: C.commitment(bounty, payee, archiveSha), payee, blockTime: now - 100, prover });
  Object.assign(f.submits, { [`${bounty}:0`]: sub(N), [`${bounty}:1`]: sub(L), [`${bounty}:2`]: sub(N) });
  writeFileSync(join(scratch, 'chain-allow.json'), JSON.stringify(f));
}
const jobFor = (index, auth) => ({ ...job, id: `allow-${index}-${Math.random().toString(36).slice(2, 8)}`, index, statement_auth: auth,
  upload_receipt: C.signReceipt({ bounty, index, archive_sha256: archiveSha, uploaded: now - 50 }, backend) });
// a docker that starts nothing and leaves a mark
mkdirSync(join(scratch, 'bin'));
writeFileSync(join(scratch, 'bin', 'docker'), `#!/bin/sh\necho "$@" >> ${join(scratch, 'docker-called')}\nexit 125\n`); chmodSync(join(scratch, 'bin', 'docker'), 0o755);
const sandboxStarted = () => existsSync(join(scratch, 'docker-called'));
const job = { id: 'job-1', type: 'check', bounty, index: 0, statement_hash: statementHash, env_hash: envHash, archive_sha256: archiveSha,
  statement_file: statementFile, upload_receipt: C.signReceipt({ bounty, index: 0, archive_sha256: archiveSha, uploaded: now - 50 }, backend) };
const queue = { build: [job], sign: [] }, results = {}, allowSeen = [];
let last = null; const refuse = new Set(); // job ids whose result the mock refuses (HTTP 500)
const server = createServer(async (req, res) => {
  const body = await new Promise((r) => { const c = []; req.on('data', (x) => c.push(x)); req.on('end', () => r(Buffer.concat(c))); });
  if (req.headers.authorization !== `Bearer ${token}`) { res.writeHead(401).end(); return; }
  const u = new URL(req.url, 'http://x'); let m;
  if (req.method === 'GET' && u.pathname === '/api/verdicts') res.end(JSON.stringify({ last }));
  else if (req.method === 'GET' && u.pathname === '/internal/jobs') { const q = queue[u.searchParams.get('role')]; res.end(JSON.stringify({ jobs: q.splice(0, q.length) })); }
  else if (req.method === 'GET' && (m = /^\/internal\/files\/([0-9a-f]{64})$/.exec(u.pathname)) && files.has(m[1])) res.end(files.get(m[1]));
  else if (req.method === 'POST' && (m = /^\/internal\/jobs\/([\w-]+)\/export$/.exec(u.pathname))) {
    const L = Number(req.headers['x-log-length']), log = body.subarray(0, L), exp = body.subarray(L);
    const e = { exit_code: Number(req.headers['x-exit-code']), log_sha256: put(log), export_sha256: exp.length ? put(exp) : null };
    if (req.headers['content-type'] !== 'application/octet-stream') e.exit_code = NaN;
    queue.sign.push({ ...job, ...e }); results.export = e; results[`export:${m[1]}`] = e; res.end(JSON.stringify({ ok: true, ...e }));
  } else if (req.method === 'POST' && (m = /^\/internal\/jobs\/([\w-]+)\/result$/.exec(u.pathname))) {
    if (refuse.has(m[1])) { res.writeHead(500).end(); return; }
    results[m[1]] = JSON.parse(body); last = results[m[1]].verdict_hash; res.end(JSON.stringify({ ok: true, hash: last }));
  }
  else if (req.method === 'PUT' && u.pathname === '/internal/allow') { allowSeen.push(JSON.parse(body).wallets); res.end(JSON.stringify({ ok: true })); }
  else if (req.method === 'POST' && u.pathname === '/internal/files') { const h = put(body); (results.files ??= []).push({ kind: u.searchParams.get('kind'), sha256: h, type: req.headers['content-type'] }); res.end(JSON.stringify({ ok: true, sha256: h })); }
  else res.writeHead(404).end();
});
await new Promise((r) => server.listen(0, '127.0.0.1', r));
const env = { ...process.env, LPM_ALLOW: 'open', LPM_API: `http://127.0.0.1:${server.address().port}`, LPM_TOKEN: token, LPM_ONCE: '1', LPM_STATE: join(scratch, 'state'),
  LPM_KEY: join(root, 'keys', 'test-checker.json'), LPM_MARKET: market, LPM_CONFIG: config, LPM_CHAIN_FIXTURE: join(scratch, 'chain.json'), LPM_BACKEND_KEY: C.b58enc(backend.pub) };
let runEnv = env;
const run = (script, ...a) => new Promise((r) => spawn('node', [join(root, script), ...a], { env: runEnv, stdio: ['ignore', 'ignore', 'inherit'] }).on('exit', r));
let ok = true;
const expect = (name, cond) => { console.log(`${cond ? 'ok  ' : 'FAIL'} ${name}`); ok &&= cond; };
await run('buildhost.mjs');
expect('build host posted an export (exit code 0)', results.export?.exit_code === 0 && results.export.export_sha256.length === 64);
await run('sign.mjs', 'serve');
const r = results['job-1'];
expect('signer posted an accepted record', r?.record?.result === 'accepted' && r.record.payee === payee);
expect('record signature verifies', !!r && C.verifySigned(r));
expect('result body: {record, verdict_hash, signature, checker}', !!r && Object.keys(r).join() === 'record,verdict_hash,signature,checker');
queue.sign.push({ id: 'pf-1', type: 'preflight', statement_file: statementFile });
await run('sign.mjs', 'serve');
expect('preflight job signed (result ok), chained onto the backend\'s last record', results['pf-1']?.record?.result === 'ok' && C.verifySigned(results['pf-1']) && results['pf-1'].record.prev === r.verdict_hash);
const logged = () => readFileSync(join(scratch, 'state', 'records.jsonl'), 'utf8').split('\n').filter(Boolean).length;
const before = logged();
refuse.add('pf-2'); queue.sign.push({ id: 'pf-2', type: 'preflight', statement_file: statementFile });
await run('sign.mjs', 'serve');
expect('a record the backend refuses is taken back out of the signer\'s log', logged() === before && !results['pf-2']);

// ---- the allow-list ----
const allowEnv = { ...env, LPM_ALLOW: join(scratch, 'allow.txt'), LPM_CHAIN_FIXTURE: join(scratch, 'chain-allow.json') };
// 1. no sandbox for wallets that are not listed (docker is the marking stand-in): each batch is one job the backend
//    should never have handed out
runEnv = { ...allowEnv, PATH: `${join(scratch, 'bin')}:${process.env.PATH}` };
const denied = async (script, j, a = []) => { queue.build.length = queue.sign.length = 0; queue[script === 'buildhost.mjs' ? 'build' : 'sign'].push(j); await run(script, ...a); return !results[`export:${j.id}`] && !results[j.id] && !sandboxStarted(); };
expect('allow-list: the build host tells the backend the list it reads (comments and bad lines dropped)', await denied('buildhost.mjs', jobFor(2, [authBy(listed)])) && allowSeen.length === 1 && allowSeen[0].join() === L);
expect('build host: a submission whose Submit a wallet that is not listed signed (statement signed by a listed wallet): no sandbox, no export', await denied('buildhost.mjs', jobFor(2, [authBy(listed)])));
expect('build host: a listed wallet\'s submission, the statement signed only by a wallet that is not listed: no sandbox', await denied('buildhost.mjs', jobFor(1, [authBy(other)])));
expect('build host: a listed wallet named with another key\'s signature, or with its signature over another statement: no sandbox',
  await denied('buildhost.mjs', jobFor(1, [{ wallet: L, signature: authBy(other).signature }])) && await denied('buildhost.mjs', jobFor(1, [authBy(listed, 'a'.repeat(64))])));
expect('build host: no statement signature at all: no sandbox', await denied('buildhost.mjs', jobFor(1, undefined)));
expect('build host: an archive that is not the one the listed wallet committed: no sandbox', await (async () => {
  const otherArc = put(tar([{ path: 'Solution.lean', data: Buffer.from('-- not the committed archive\n') }]));
  return denied('buildhost.mjs', { ...jobFor(1, [authBy(listed)]), archive_sha256: otherArc });
})());
expect('signer: a preflight job with no signature, or signed by a wallet that is not listed: no sandbox, no record',
  await denied('sign.mjs', { id: 'pf-n1', type: 'preflight', statement_file: statementFile }, ['serve']) && await denied('sign.mjs', { id: 'pf-n2', type: 'preflight', statement_file: statementFile, statement_auth: [authBy(other)] }, ['serve']));
expect('signer: a check job for a wallet that is not listed (export and log supplied by the backend): no sandbox, no record',
  await denied('sign.mjs', { ...jobFor(2, [authBy(listed)]), ...results.export }, ['serve']));
expect('signer: a check job for a listed wallet whose statement no listed wallet signed: no sandbox, no record',
  await denied('sign.mjs', { ...jobFor(1, [authBy(other)]), ...results.export }, ['serve']));
expect('allow-list: the signer tells the backend the list too', allowSeen.length > 5 && allowSeen.every((w) => w.join() === L));
{
  const r1 = spawnSync('node', [join(root, 'buildhost.mjs')], { env: { ...runEnv, LPM_ALLOW: '' }, encoding: 'utf8' }), r2 = spawnSync('node', [join(root, 'sign.mjs'), 'serve'], { env: { ...runEnv, LPM_ALLOW: '' }, encoding: 'utf8' });
  expect('without LPM_ALLOW neither process starts', r1.status !== 0 && /LPM_ALLOW/.test(r1.stderr) && r2.status !== 0 && /LPM_ALLOW/.test(r2.stderr) && !sandboxStarted());
}
{ // the control: a job that is allowed does reach the stand-in docker
  queue.build.length = queue.sign.length = 0; queue.build.push(jobFor(1, [authBy(listed)]));
  await run('buildhost.mjs');
  expect('control: the same job for a listed wallet with a signed statement does start a sandbox (the stand-in is called)', sandboxStarted());
}
// 2. with the real sandbox: the listed wallet's submission (index 1) is built and signed, its statement preflighted
runEnv = { ...allowEnv, LPM_STATE: join(scratch, 'state-allow') };
queue.build.length = queue.sign.length = 0; last = null;
const j1 = jobFor(1, [authBy(other), authBy(listed)]);
queue.sign.push({ id: 'pf-l', type: 'preflight', statement_file: statementFile, statement_auth: [authBy(listed)] });
await run('sign.mjs', 'serve');
expect('allow-list: a listed wallet\'s statement is preflighted (ok)', results['pf-l']?.record?.result === 'ok' && C.verifySigned(results['pf-l']));
queue.build.push(j1);
await run('buildhost.mjs');
expect('allow-list: a listed wallet\'s submission is built (exit code 0)', results[`export:${j1.id}`]?.exit_code === 0);
queue.sign.length = 0; queue.sign.push({ ...j1, ...results[`export:${j1.id}`] });
await run('sign.mjs', 'serve');
expect('allow-list: and checked: an accepted record', results[j1.id]?.record?.result === 'accepted' && results[j1.id].record.index === 1 && C.verifySigned(results[j1.id]));

// ---- standard statements (DESIGN.md §9.4): the stand-in standard of corpus/standards.json ----
{
  const Std = await import('../standards.mjs');
  const cfgStd = JSON.parse(readFileSync(join(root, 'corpus/standards.json'), 'utf8')), demo = cfgStd['demo-std-v0'];
  const pkgOf = (name) => C.dirFiles(join(root, 'corpus/statements', name));
  // the file rule, on bytes
  expect('standard: a package with the pinned files unchanged carries the standard', Std.candidates(pkgOf('std-bytecode'), cfgStd).carried.join() === 'demo-std-v0');
  expect('standard: one changed file in the standard\'s folder: named, not carried', (() => { const c = Std.candidates(pkgOf('std-forged-files'), cfgStd); return c.named.join() === 'demo-std-v0' && c.carried.length === 0; })());
  expect('standard: an extra file in the standard\'s folder, or a missing one: not carried', Std.candidates([...pkgOf('std-model'), { path: 'Bounty/DemoStd/Extra.lean', data: Buffer.from('') }], cfgStd).carried.length === 0 &&
    Std.candidates(pkgOf('std-model').filter((f) => f.path !== 'Bounty/DemoStd/Defs.lean'), cfgStd).carried.length === 0);
  expect('standard: a standard with no pinned file is carried by nothing; a package with one file of the Farm Safety Standard\'s folder does not carry it', (() => {
    const real = JSON.parse(readFileSync(join(root, 'standards.json'), 'utf8')), s = real['farm-safety-v1.4'];
    const c = Std.candidates([{ path: 'Bounty/FarmSafety/Spec.lean', data: Buffer.from('def FarmSafety.P1 : Prop := True\n') }], real);
    return c.named.join() === 'farm-safety-v1.4,farm-safety-v1.3,farm-safety-v1.1,farm-safety-v1' && c.carried.length === 0 && Std.candidates([{ path: 'Bounty/X.lean', data: Buffer.from('') }], { e: { dir: 'Bounty/E', files: {} } }).named.length === 0
      && Std.candidates([{ path: 'Bounty/FarmSafety.lean', data: Buffer.from('-- other\n') }], real).named.join() === 'farm-safety-v1.4,farm-safety-v1.3,farm-safety-v1.1,farm-safety-v1' && Object.keys(s.files).length === 3;
  })());
  // the application rule, on the sandbox's two reports
  const rep = (head, mod, args) => ({ head, head_module: mod, args });
  const prog = { const: ['Spec', 'Built', 'prog'], module: ['Bounty', 'Built'] }, other = { const: null, module: null };
  const sl = (t) => (t ? `${t.slot}/${t.level}` : null);
  const good = rep(['DemoStd', 'S2'], ['Bounty', 'DemoStd', 'Slots'], [prog, other]), x = (r) => ({ ...r, head_module: null, args: r.args.map((a) => ({ ...a, module: null })) });
  expect('standard: the slot\'s constant from a pinned module, applied to the generated build: the slot', sl(Std.slotOf(demo, good, x(good), true)) === 'S2/bytecode' && sl(Std.slotOf(demo, rep(['DemoStd', 'S1'], ['Bounty', 'DemoStd', 'Slots'], [other, other]), x(rep(['DemoStd', 'S1'], null, [other, other])), false)) === 'S1/model');
  expect('standard: the same name declared by another module: no slot', Std.slotOf(demo, { ...good, head_module: ['Bounty', 'Other'] }, x(good), true) === null);
  expect('standard: a name that only prints alike (one component "DemoStd.S2"): no slot', Std.slotOf(demo, { ...good, head: ['DemoStd.S2'] }, x({ ...good, head: ['DemoStd.S2'] }), true) === null);
  expect('standard: a build is pinned and the build argument is another term, or Spec.Built.prog of another module: no slot',
    Std.slotOf(demo, rep(good.head, good.head_module, [other, other]), x(rep(good.head, null, [other, other])), true) === null &&
    Std.slotOf(demo, rep(good.head, good.head_module, [{ ...prog, module: ['Bounty', 'Mine'] }, other]), x(good), true) === null);
  expect('standard: the export names another head than the built library, or no report at all: no slot',
    Std.slotOf(demo, good, x({ ...good, head: ['DemoStd', 'S1'] }), true) === null && Std.slotOf(demo, null, x(good), true) === null && Std.slotOf(demo, good, null, true) === null);
  expect('standard: not an application of a constant, or the wrong number of arguments: no slot',
    Std.slotOf(demo, rep(null, null, []), rep(null, null, []), false) === null && Std.slotOf(demo, rep(good.head, good.head_module, [prog]), x(rep(good.head, null, [prog])), true) === null);
  // a standard whose slots take a semantics (the Farm Safety Standard's shape; the production file's entry)
  {
    const real = JSON.parse(readFileSync(join(root, 'standards.json'), 'utf8')), fs = real['farm-safety-v1.4'];
    const SM = ['Bounty', 'FarmSafety', 'Chain'], PM = ['Bounty', 'FarmSafety', 'Standard'], adapter = { const: ['LeanFarms', 'adapter'], module: ['Bounty', 'LeanFarms', 'Adapter'] };
    const entry = { const: ['LeanFarms', 'entrypoint'], module: ['Bounty', 'LeanFarms', 'Program'] };
    const app = (head, mod, args) => ({ const: null, module: null, app: { head, head_module: mod, args } });
    const xa = (a) => (a.app ? app(a.app.head, null, a.app.args.map((y) => ({ ...y, module: null }))) : { ...a, module: null });
    const st = (prog, pins, o = {}) => { const b = { ...rep(['FarmSafety', 'P3'], PM, [prog, adapter]), ...o }; return sl(Std.slotOf(fs, b, { ...b, head_module: null, args: b.args.map(xa) }, pins)); };
    const src = app(['FarmSafety', 'ofSource'], SM, [entry]), bld = app(['FarmSafety', 'ofBuild'], SM, [prog]);
    expect('standard: farm-safety-v1.4 is pinned: three files, seven slots, the slots take ofBuild or ofSource, two arguments; v1.1 and v1 stay pinned as superseded, and a package carries the one whose files it has', Object.keys(fs.slots).join() === 'P1,P2,P3,P4,P5,P6,P7' && real['farm-safety-v1'].superseded_by === 'farm-safety-v1.1' && real['farm-safety-v1.1'].superseded_by === 'farm-safety-v1.3' && Object.keys(real)[0] === 'farm-safety-v1.4' && real['farm-safety-v1.3'].superseded_by === 'farm-safety-v1.4'
      && Std.candidates(C.dirFiles(join(root, 'standards/farm-safety-v1.4')), real).carried.join() === 'farm-safety-v1.4' && Std.candidates(C.dirFiles(join(root, 'standards/farm-safety-v1.1')), real).carried.join() === 'farm-safety-v1.1' && Std.candidates(C.dirFiles(join(root, 'standards/farm-safety-v1')), real).carried.join() === 'farm-safety-v1' && Object.keys(fs.files).join() === 'Bounty/FarmSafety.lean,Bounty/FarmSafety/Chain.lean,Bounty/FarmSafety/Standard.lean'
      && fs.build.of === 'FarmSafety.ofBuild' && fs.build.source === 'FarmSafety.ofSource' && fs.arity === 2
      && Object.entries(fs.files).every(([p, h]) => C.hex(C.sha256(readFileSync(join(root, 'standards/farm-safety-v1.4', p)))) === h));
    expect('level: the slot of ofSource of an entrypoint is source level, with or without a pinned build', st(src, true) === 'P3/source' && st(src, false) === 'P3/source');
    expect('level: the slot of ofBuild of the generated build, in a package that pins it, is bytecode level', st(bld, true) === 'P3/bytecode');
    expect('level: ofBuild without a pinned build, of another program, of Spec.Built.prog from another module, or of two arguments: no slot', st(bld, false) === null
      && st(app(['FarmSafety', 'ofBuild'], SM, [{ const: ['Mine', 'prog'], module: ['Bounty', 'Mine'] }]), true) === null && st(app(['FarmSafety', 'ofBuild'], SM, [{ ...prog, module: ['Bounty', 'Mine'] }]), true) === null
      && st(app(['FarmSafety', 'ofBuild'], SM, [other]), true) === null && st(app(['FarmSafety', 'ofBuild'], SM, [prog, prog]), true) === null);
    expect('level: a semantics of the package\'s own (another head, or the standard\'s name declared by another module), the bare build, or a term written in place: no slot',
      st(app(['Mine', 'ofBuild'], ['Bounty', 'Mine'], [prog]), true) === null && st(app(['FarmSafety', 'ofBuild'], ['Bounty', 'Mine'], [prog]), true) === null
      && st(app(['FarmSafety', 'ofSource'], ['Bounty', 'Mine'], [entry]), true) === null && st(prog, true) === null && st(other, true) === null && st(other, false) === null);
    expect('level: the export must show the same application as the built library', (() => {
      const b = rep(['FarmSafety', 'P3'], PM, [bld, adapter]), e = { ...b, head_module: null, args: [xa(src), xa(adapter)] }, e2 = { ...b, head_module: null, args: [xa(app(['FarmSafety', 'ofBuild'], SM, [entry])), xa(adapter)] };
      return Std.slotOf(fs, b, e, true) === null && Std.slotOf(fs, b, e2, true) === null && Std.slotOf(fs, b, { ...b, head_module: null, args: [{ const: null, module: null }, xa(adapter)] }, true) === null;
    })());
    const files = (bounty) => [{ path: 'Bounty.lean', data: Buffer.from(bounty) }, { path: 'Bounty/LeanFarms/Adapter.lean', data: Buffer.from('a') }, { path: 'Bounty/LeanFarms/Program.lean', data: Buffer.from('p') },
      ...Object.keys(fs.files).map((p) => ({ path: p, data: readFileSync(join(root, 'standards/farm-safety-v1.4', p)) }))];
    const ah = (bounty, prog2, level, extra = []) => Std.adapterHash(fs, [...files(bounty), ...extra], rep(['FarmSafety', 'P3'], PM, [prog2, adapter]), true, level);
    expect('adapter: source-level slots over one entrypoint and one adapter file have one hash; another entrypoint, or a changed source file, another',
      ah('P1', src, 'source') === ah('P7', src, 'source') && ah('P1', src, 'source') !== ah('P1', app(['FarmSafety', 'ofSource'], SM, [{ const: ['Other', 'entrypoint'], module: ['Bounty', 'LeanFarms', 'Program'] }]), 'source')
      && ah('P1', src, 'source') !== ah('P1', src, 'source', [{ path: 'Bounty/More.lean', data: Buffer.from('x') }]) && ah('P1', bld, 'bytecode') === ah('P2', bld, 'bytecode') && ah('P1', bld, 'bytecode') !== ah('P1', src, 'source')
      && ah('P1', app(['FarmSafety', 'ofSource'], SM, [other]), 'source') !== ah('P2', app(['FarmSafety', 'ofSource'], SM, [other]), 'source'));
  }
  // the statement lint and the word `init` (a constructor's name in the standard; an attribute only inside @[…])
  expect('lint: `init` as a name passes; as an attribute, and `attribute`, `initialize`, `builtin_initialize` are refused',
    C.lint('inductive R : Prop\n  | init : R\ntheorem t : R := .init\n').length === 0 && C.lint('@[init] def f : IO Unit := pure ()\n').length > 0 && C.lint('@[builtin_init] def f : IO Unit := pure ()\n').length > 0
    && C.lint('def f : IO Unit := pure ()\nattribute [init] f\n').length > 0 && C.lint('initialize pure ()\n').length > 0 && C.lint('builtin_initialize pure ()\n').length > 0
    && C.lintFiles(C.dirFiles(join(root, 'standards/farm-safety-v1.4'))).length === 0 && C.lintFiles(C.dirFiles(join(root, 'standards/farm-safety-v1'))).length === 0);
  // the adapter's hash
  const AD = (name, args, pins = true) => Std.adapterHash(demo, pkgOf(name), rep(good.head, good.head_module, args), pins);
  const named = { const: ['Bounty', 'Adapter', 'farm'], module: ['Bounty', 'Adapter'] }, withFile = (name, path, text) => [...pkgOf(name), { path, data: Buffer.from(text) }];
  const adOf = (files, args) => Std.adapterHash(demo, files, rep(good.head, good.head_module, args), true);
  const fA = withFile('std-bytecode', 'Bounty/Adapter.lean', 'def Bounty.Adapter.farm : DemoStd.Adapter := { bound := 3 }\n');
  const otherSlot = fA.map((f) => (f.path === 'Bounty.lean' ? { ...f, data: Buffer.from(f.data.toString().replace('S2', 'S1')) } : f));
  expect('adapter: two slots applied to the same named constant from the same files have one hash, whatever Bounty.lean says', adOf(fA, [prog, named]) === adOf(otherSlot, [prog, named]) && /^[0-9a-f]{64}$/.test(adOf(fA, [prog, named])));
  expect('adapter: the adapter\'s file changed by one byte, another constant, or another file added: another hash',
    adOf(withFile('std-bytecode', 'Bounty/Adapter.lean', 'def Bounty.Adapter.farm : DemoStd.Adapter := { bound := 4 }\n'), [prog, named]) !== adOf(fA, [prog, named])
    && adOf(fA, [prog, { ...named, const: ['Bounty', 'Adapter', 'other'] }]) !== adOf(fA, [prog, named]) && adOf(withFile('std-bytecode', 'Bounty/More.lean', '-- x\n').concat(fA.slice(-1)), [prog, named]) !== adOf(fA, [prog, named]));
  expect('adapter: an argument written in place, or declared by Bounty.lean itself, makes the hash that statement\'s alone', adOf(fA, [prog, other]) !== adOf(otherSlot, [prog, other])
    && adOf(fA, [prog, { const: ['Bounty', 'mine'], module: ['Bounty'] }]) !== adOf(otherSlot, [prog, { const: ['Bounty', 'mine'], module: ['Bounty'] }]) && AD('std-bytecode', [prog, other]) !== AD('std-forged-build', [prog, other]));
  // through the signer's loop, with the real sandbox
  runEnv = { ...env, LPM_STANDARDS: join(root, 'corpus/standards.json'), LPM_STATE: join(scratch, 'state-std') };
  queue.build.length = queue.sign.length = 0; last = null;
  const pf = async (id, name) => { queue.sign.push({ id, type: 'preflight', statement_file: put(tar(pkgOf(name))) }); await run('sign.mjs', 'serve'); return results[id]; };
  const a = await pf('pf-std', 'std-bytecode');
  expect('standard: an instance is preflighted with standard and slot in its signed record (four keys after chain_match: standard, slot, level, adapter)',
    a?.record?.result === 'ok' && a.record.standard === 'demo-std-v0' && a.record.slot === 'S2' && a.record.level === 'bytecode' && /^[0-9a-f]{64}$/.test(a.record.adapter) && C.verifySigned(a) && Object.keys(a.record).join() === C.PREFLIGHT_KEYS_STD.join());
  const b = await pf('pf-forged', 'std-forged-shadow');
  expect('standard: a package that carries the files and takes the slot\'s name in a module of its own gets no slot (flag STANDARD_NOT_RECOGNISED; the record\'s keys as before)',
    b?.record?.result === 'ok' && !('standard' in b.record) && !('slot' in b.record) && b.record.flags.includes('STANDARD_NOT_RECOGNISED') && C.verifySigned(b) && Object.keys(b.record).join() === C.PREFLIGHT_KEYS.join());
  runEnv = { ...env, LPM_STATE: join(scratch, 'state-std2') }; last = null;
  const c = await pf('pf-unpinned', 'std-bytecode');
  expect('standard: under a configuration that does not pin that standard, the same package gets no slot', c?.record?.result === 'ok' && !('standard' in c.record));
}

// ---- the data-only path (DESIGN.md §3.12) through `sign.mjs serve`: a statement that is a descriptor, a submission
// that is an export. The allow-list lists one wallet, and it is not the prover's: nothing is built, so the jobs are
// done all the same, and the only sandboxes are the binding program's and the kernels'. ----
{
  const D = await import('../data.mjs'), { digest } = await import('../../server/programdata.mjs');
  const std = JSON.parse(readFileSync(join(root, 'corpus/standards.json'), 'utf8'))['demo-sem-v0'];
  const denv = JSON.parse(readFileSync(join(root, 'envs.json'), 'utf8')).find((e) => e.data), dEnvHash = denv.digest.replace('sha256:', '');
  const so = Buffer.concat([readFileSync(join(root, 'corpus/statements/std-sem-bytecode/program.so')), Buffer.alloc(64)]), code = digest(so), program = k58();
  const desc = { v: 1, kind: 'standard-slot', standard: 'demo-sem-v0', trusted: std.data.trusted, slot: 'S1', cluster: 'devnet', program, code_sha256: code.sha256, code_length: code.length, adapter: 'any', env: denv.name };
  const upload = readFileSync(join(root, 'test/fixtures/demo-proof.ndjson.gz')), upSha = put(upload), dBounty = k58(), dPayee = k58(), hash = D.descriptorHash(desc);
  const acc = Buffer.from(d); acc.writeUInt32LE(1, 12); Buffer.from(hash, 'hex').copy(acc, 272); Buffer.from(dEnvHash, 'hex').copy(acc, 304);
  writeFileSync(join(scratch, 'chain-data.json'), JSON.stringify({ now, programs: { [program]: so.toString('base64') }, accounts: { [dBounty]: { owner: market, data: acc.toString('base64') } },
    submits: { [`${dBounty}:0`]: { commitment: C.commitment(dBounty, dPayee, upSha), payee: dPayee, blockTime: now - 100, prover: N } } }));
  runEnv = { ...allowEnv, LPM_CHAIN_FIXTURE: join(scratch, 'chain-data.json'), LPM_STANDARDS: join(root, 'corpus/standards.json'), LPM_STATE: join(scratch, 'state-data') };
  queue.build.length = queue.sign.length = 0; last = null; results.files = [];
  queue.sign.push({ id: 'pf-data', type: 'preflight', statement_hash: hash, descriptor: desc, statement_file: null, statement_auth: [] });
  await run('sign.mjs', 'serve');
  const p = results['pf-data'];
  expect('data-only: a descriptor is preflighted with no package and no listed wallet (ok; standard, slot, bytecode level)', p?.record?.result === 'ok' && p.record.statement_hash === hash && p.record.standard === 'demo-sem-v0' && p.record.slot === 'S1'
    && p.record.level === 'bytecode' && p.record.adapter === 'any' && p.record.chain_match === 'match' && Object.keys(p.record).join() === C.PREFLIGHT_KEYS_STD.join() && C.verifySigned(p));
  queue.sign.push({ id: 'ck-data', type: 'check', bounty: dBounty, index: 0, statement_hash: hash, env_hash: dEnvHash, archive_sha256: upSha, descriptor: desc, statement_auth: [],
    upload_receipt: C.signReceipt({ bounty: dBounty, index: 0, archive_sha256: upSha, uploaded: now - 50 }, backend) });
  await run('sign.mjs', 'serve');
  const c = results['ck-data'];
  expect('data-only: an export from a wallet that is not listed is checked: accepted, with what it was bound to in the record', c?.record?.result === 'accepted' && c.record.slot === 'S1' && c.record.level === 'bytecode' && /^[0-9a-f]{64}$/.test(c.record.adapter)
    && c.record.tools.bind === 'accept' && c.record.tools.leanchecker === 'accept' && c.record.tools.nanoda === 'accept' && Object.keys(c.record).join() === C.CHECK_KEYS_STD.join() && C.verifySigned(c) && c.record.prev === p.verdict_hash);
  expect('data-only: the log and the adapter\'s rendering reach the backend before the record, by the hashes the record names',
    results.files.some((f) => f.kind === 'log' && f.sha256 === c?.record?.log_sha256) && results.files.some((f) => f.kind === 'adapter' && f.sha256 === c?.record?.adapter_text_sha256 && /Demo\.adapter/.test(files.get(f.sha256).toString())));
}
server.close(); rmSync(scratch, { recursive: true, force: true });
process.exit(ok ? 0 : 1);
