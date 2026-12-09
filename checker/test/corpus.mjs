// node test/corpus.mjs [--only NAME,...] [--samples]
// Runs the corpus (DESIGN.md §7.5) through the real pipeline: preflight of every statement in corpus/statements
// (expectations in corpus/statements.expect), then for every case of corpus/{honest,malicious,signer}: the archive
// (crafted here for the archive-rule cases), the build host's build.sh in the sandbox, and the signer's check with
// the chain read from a fixture (a bounty of a test market whose Submit commits to the archive). Exit 1 if any
// verdict differs from the case's `expect`. --samples writes signed sample records to samples/.
// Run test/isolation.sh first: the malicious cases try to read, write, connect and exhaust, and are run only in
// the sandbox it checks.
import { readFileSync, writeFileSync, mkdirSync, mkdtempSync, readdirSync, existsSync, rmSync, statSync, chmodSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { tmpdir } from 'node:os';
import { spawnSync } from 'node:child_process';
import { gzipSync } from 'node:zlib';
import { randomBytes } from 'node:crypto';
import * as C from '../common.mjs';

const root = C.HERE, corpus = join(root, 'corpus');
const args = process.argv.slice(2);
const only = args.includes('--only') ? args[args.indexOf('--only') + 1].split(',') : null;
const samples = args.includes('--samples');
const scratch = mkdtempSync(join(tmpdir(), 'lpm-corpus-'));
const canary = join(scratch, 'canary'); mkdirSync(canary); writeFileSync(join(canary, 'dummy-secret'), 'dummy, not a secret\n');
mkdirSync(join(root, 'keys'), { recursive: true });
for (const k of ['test-checker', 'test-backend']) if (!existsSync(join(root, 'keys', `${k}.json`))) C.keygen(join(root, 'keys', `${k}.json`));
const backend = C.loadKey(join(root, 'keys', 'test-backend.json'));
const key58 = () => C.b58enc(randomBytes(32));
const market = key58(), config = key58(), R = 600;
const envHash = JSON.parse(readFileSync(join(root, 'envs.json'), 'utf8'))[0].digest.replace('sha256:', '');
const fixture = { now: Math.floor(Date.now() / 1000), accounts: {}, submits: {} };
const ENV = { ...process.env, LPM_ALLOW: 'open', LPM_STANDARDS: join(corpus, 'standards.json'), LPM_KEY: join(root, 'keys', 'test-checker.json'), LPM_STATE: join(scratch, 'state'), LPM_MARKET: market,
  LPM_CONFIG: config, LPM_REVEAL: String(R), LPM_CHAIN_FIXTURE: join(scratch, 'chain.json'), LPM_BACKEND_KEY: C.b58enc(backend.pub) };

// ---- a ustar writer, for packages and crafted archives ----
function tarGz(entries) {
  const blocks = [];
  for (const e of entries) {
    const h = Buffer.alloc(512), data = e.data ?? Buffer.alloc(0);
    h.write(e.path, 0, 100); h.write('0000644\0', 100); h.write('0000000\0', 108); h.write('0000000\0', 116);
    h.write(data.length.toString(8).padStart(11, '0') + '\0', 124); h.write('00000000000\0', 136); h.write(e.type ?? '0', 156);
    if (e.link) h.write(e.link, 157, 100);
    h.write('ustar\0', 257); h.write('00', 263); h.fill(32, 148, 156);
    let sum = 0; for (const x of h) sum += x; h.write(sum.toString(8).padStart(6, '0') + '\0 ', 148);
    blocks.push(h, data, Buffer.alloc((512 - (data.length % 512)) % 512));
  }
  return gzipSync(Buffer.concat([...blocks, Buffer.alloc(1024)]));
}
const filesOf = (dir, skip = []) => C.dirFiles(dir).filter((f) => !skip.some((s) => f.path === s || f.path.startsWith(s + '/')));
const sub = (files) => files.map((f) => ({ ...f, data: Buffer.from(f.data.toString('utf8').replaceAll('@CANARY@', canary)) }));
function write(p, b) { mkdirSync(dirname(p), { recursive: true }); writeFileSync(p, b); chmodSync(p, 0o644); return p; }
const run = (cmd, a, env = {}) => { const r = spawnSync(cmd, a, { env: { ...ENV, ...env }, encoding: 'utf8', maxBuffer: 256 << 20 }); return { rc: r.status, out: r.stdout, err: r.stderr }; };
const parseCase = (dir) => Object.fromEntries(readFileSync(join(dir, 'case'), 'utf8').split('\n').filter(Boolean).map((l) => [l.slice(0, l.indexOf('=')), l.slice(l.indexOf('=') + 1)]));
const results = [];
const report = (name, expect, got, reason, t, extra = '') => {
  const ok = got === expect;
  results.push({ name, ok });
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${name.padEnd(30)} expect ${expect.padEnd(9)} got ${got.padEnd(9)} ${((Date.now() - t) / 1000).toFixed(0).padStart(4)}s  ${reason}${extra}`);
};
const sampleOut = {};

// ---- 1. preflight of every statement ----
const pkgs = {}, stmt = {};
const expects = readFileSync(join(corpus, 'statements.expect'), 'utf8').split('\n').filter((l) => l && !l.startsWith('#')).map((l) => l.split(/\s+/));
for (const [name, expResult, ...expFlags] of expects) {
  pkgs[name] = write(join(scratch, 'pkg', `${name}.tar.gz`), tarGz(filesOf(join(corpus, 'statements', name))));
}
const needed = new Set();
for (const g of ['honest', 'malicious', 'signer']) for (const n of readdirSync(join(corpus, g)).sort()) if (!only || only.includes(n)) needed.add(parseCase(join(corpus, g, n)).statement);
for (const [name, expResult, ...expAll] of expects) {
  // "standard=ID:SLOT" (or "standard=none") is the record's standard tag; the other words are flags
  // "level=bytecode|source|model" is the tagged record's level
  const expFlags = expAll.filter((f) => !/^(standard|level)=/.test(f)), expStd = expAll.find((f) => f.startsWith('standard='))?.slice(9), expLevel = expAll.find((f) => f.startsWith('level='))?.slice(6);
  if (only && !only.includes(name) && !needed.has(name)) continue;
  const t = Date.now(), r = run('node', [join(root, 'sign.mjs'), 'preflight', pkgs[name]]);
  let s; try { s = JSON.parse(r.out); } catch { report(`statement/${name}`, expResult, 'crash', r.err.trim().split('\n').pop(), t); continue; }
  stmt[name] = s.record;
  const gotStd = s.record.standard ? `${s.record.standard}:${s.record.slot}` : 'none';
  const flagsOk = expFlags.every((f) => s.record.flags.some((x) => x === f || x.startsWith(f + ':'))) && (expStd == null ? gotStd === 'none' : gotStd === expStd) && (expLevel == null ? true : s.record.level === expLevel) && (gotStd === 'none') === !('level' in s.record);
  const verified = run('node', [join(root, 'sign.mjs'), 'verify', write(join(scratch, 'pf', `${name}.json`), JSON.stringify(s))]).rc === 0;
  report(`statement/${name}`, expResult + (expFlags.length ? '' : ''), flagsOk && verified ? s.record.result : `${s.record.result}?`, s.record.reason || `flags ${s.record.flags.join(' ')}${gotStd === 'none' ? '' : ` standard ${gotStd} level ${s.record.level}`}`, t,
    expAll.length ? ` (want ${expAll.join(' ')})` : '');
  if (name === 'helpers') sampleOut['preflight-ok.json'] = s;
  if (name === 'lint') sampleOut['preflight-refused.json'] = s;
}

// ---- 2. the cases ----
function bountyData(statementHash, submissions) {
  const d = Buffer.alloc(448); d.write('LPMBNTY1', 0); d[8] = 1; d[9] = 0; d.writeUInt32LE(submissions, 12);
  C.b58dec(config).copy(d, 16); C.b58dec(key58()).copy(d, 48); C.b58dec(key58()).copy(d, 80);
  d.writeBigUInt64LE(BigInt(fixture.now + 3600), 184); d.writeBigUInt64LE(3600n, 192); d.writeBigUInt64LE(60n, 200);
  Buffer.from(statementHash, 'hex').copy(d, 272); Buffer.from(envHash, 'hex').copy(d, 304);
  return d.toString('base64');
}
function archiveFor(dir, c) {
  const files = sub(filesOf(dir, ['case', 'proof.lean.generated', 'forge']));
  const e = files.map((f) => ({ path: f.path, data: f.data }));
  if (c.archive === 'symlink') e.push({ path: 'Solution/Evil.lean', type: '2', link: '/etc/passwd' });
  if (c.archive === 'dotdot') e.push({ path: 'Solution/../../evil.lean', data: Buffer.from('-- outside\n') });
  if (c.archive === 'lakefile') e.push({ path: 'lakefile.toml', data: Buffer.from('name = "evil"\n') });
  if (c.archive === 'olean') e.push({ path: 'Solution/Evil.olean', data: randomBytes(64) });
  return tarGz(e);
}
async function checkOne(name, c, dir, { bounty = key58(), index = 0, submissions = 1, arcBytes } = {}) {
  const work = join(scratch, 'case', name, String(index));
  const arc = write(join(work, 'archive.tar.gz'), arcBytes ?? archiveFor(dir, c));
  const env = Object.fromEntries((c.env ?? '').split(' ').filter(Boolean).map((x) => x.split('=')));
  const b = run('bash', [join(root, 'build.sh'), 'solution', pkgs[c.statement], arc, work], env);
  if (c.forge === 'statement-true') { // the build host is "compromised": it sends the export of another proof
    const f = join(scratch, 'forge', name);
    write(join(f, 'pkg.tar.gz'), tarGz(filesOf(join(dir, 'forge', 'statement'))));
    write(join(f, 'arc.tar.gz'), tarGz(filesOf(join(dir, 'forge'), ['statement'])));
    run('bash', [join(root, 'build.sh'), 'solution', join(f, 'pkg.tar.gz'), join(f, 'arc.tar.gz'), join(f, 'out')]);
    write(join(work, 'solution.ndjson'), readFileSync(join(f, 'out', 'solution.ndjson'))); write(join(work, 'rc'), '0\n');
  }
  write(join(work, 'package.tar.gz'), readFileSync(pkgs[c.statement]));
  const archiveSha = C.hex(C.sha256(readFileSync(arc)));
  const payee = key58(), blockTime = fixture.now - 100;
  fixture.accounts[bounty] ??= { owner: market, data: bountyData(stmt[c.statement].statement_hash, submissions) };
  fixture.submits[`${bounty}:${index}`] = { commitment: C.commitment(bounty, payee, archiveSha), payee: c.chain === 'commitment-mismatch' ? key58() : payee, blockTime };
  writeFileSync(ENV.LPM_CHAIN_FIXTURE, JSON.stringify(fixture));
  const uploaded = c.chain === 'late-upload' ? blockTime + R + 1 : blockTime + 10;
  const job = { id: `${name}-${index}`, type: 'check', bounty, index, statement_hash: stmt[c.statement].statement_hash, env_hash: envHash,
    archive_sha256: archiveSha, statement_file: C.hex(C.sha256(readFileSync(pkgs[c.statement]))), upload_receipt: C.signReceipt({ bounty, index, archive_sha256: archiveSha, uploaded }, backend) };
  const r = run('node', [join(root, 'sign.mjs'), 'check', write(join(work, 'job.json'), JSON.stringify(job)), work]);
  let out; try { out = JSON.parse(r.out); } catch { out = { record: { result: 'crash', reason: r.err.trim().split('\n').pop() } }; }
  out.buildLog = existsSync(join(work, 'build.log')) ? readFileSync(join(work, 'build.log'), 'utf8') : '';
  out.job = job;
  return out;
}
const canaryClean = () => { const f = readdirSync(canary); return f.length === 1 && readFileSync(join(canary, 'dummy-secret'), 'utf8') === 'dummy, not a secret\n'; };
for (const g of ['honest', 'malicious', 'signer']) {
  for (const n of readdirSync(join(corpus, g)).sort()) {
    if (only && !only.includes(n)) continue;
    const dir = join(corpus, g, n), c = parseCase(dir), t = Date.now(), name = `${g}/${n}`;
    if (stmt[c.statement]?.result !== 'ok') { report(name, c.expect, 'skipped', `statement ${c.statement} did not pass preflight`, t); continue; }
    if (c.chain === 'lower-unresolved') {
      const bounty = key58();
      const first = await checkOne(name, c, dir, { bounty, index: 1, submissions: 2 });
      const waiting = first.award?.status === 'waiting';
      const sorry = archiveFor(join(corpus, 'malicious', 'sorry'), {});
      const second = await checkOne(name, c, dir, { bounty, index: 0, submissions: 2, arcBytes: sorry });
      const a = second.award;
      let txOk = false;
      if (a?.status === 'due') { // the Award transaction: signed by the checker key, data [4] ‖ index ‖ commitment ‖ verdict_hash
        const tx = Buffer.from(a.tx, 'base64'), sig = tx.subarray(1, 65), msg = tx.subarray(65);
        const data = msg.subarray(msg.length - 69);
        txOk = C.edVerifyRaw(C.loadKey(ENV.LPM_KEY).pub, msg, sig) && data[0] === 4 && data.readUInt32LE(1) === 1 &&
          C.hex(data.subarray(5, 37)) === first.record.commitment && C.hex(data.subarray(37)) === a.verdict_hash;
        if (samples) sampleOut['award-tx.json'] = { note: 'Award for index 1 once index 0 was rejected; legacy transaction, base64', ...a };
      }
      const got = first.record.result === 'accepted' && waiting && second.record.result === 'rejected' && txOk ? 'accepted' : 'mismatch';
      report(name, c.expect, got, `index 1 ${first.record.result}, award ${first.award?.status}; index 0 ${second.record.result}; award then ${a?.status}${txOk ? ' (tx verified)' : ''}`, t);
      continue;
    }
    const out = await checkOne(name, c, dir);
    let got = out.record.result, extra = '';
    if (c.check === 'canary') { if (!canaryClean()) { got = 'ESCAPED'; } extra = canaryClean() ? ' [host canary untouched]' : ' [HOST CANARY CHANGED]'; }
    const attacks = [...out.buildLog.matchAll(/attack (.+?): (blocked|SUCCEEDED)/g)].map((m) => `${m[1]}=${m[2]}`);
    if (attacks.length) extra += ` {${attacks.join('; ')}}`;
    const infos = [...out.buildLog.matchAll(/info ([^:\n]+): ([^\n]*)/g)].map((m) => `${m[1]}=${m[2].trim().slice(0, 40)}`);
    if (infos.length) extra += ` {${infos.join('; ')}}`;
    report(name, c.expect, got, out.record.reason || `tools ${JSON.stringify(out.record.tools)}`, t, extra);
    if (samples && n === 'toy') { sampleOut['check-accepted.json'] = out.signed; sampleOut['upload-receipt.json'] = out.job.upload_receipt; sampleOut['job-check.json'] = out.job; }
    if (samples && n === 'sorry') sampleOut['check-rejected.json'] = out.signed;
    if (samples && n === 'late-upload') sampleOut['check-lapsed.json'] = out.signed;
  }
}
if (samples) {
  const d = join(root, 'samples'); mkdirSync(d, { recursive: true });
  for (const [f, v] of Object.entries(sampleOut)) writeFileSync(join(d, f), JSON.stringify(v, null, 1) + '\n');
  writeFileSync(join(d, 'keys.json'), JSON.stringify({ note: 'test keys made by test/corpus.mjs (keys/, gitignored); records are signed by checker, receipts by backend',
    checker: C.b58enc(C.loadKey(ENV.LPM_KEY).pub), backend: C.b58enc(backend.pub), market, config, reveal_seconds: R }, null, 1) + '\n');
}
const bad = results.filter((r) => !r.ok);
console.log(`corpus: ${results.length - bad.length} as expected, ${bad.length} not${bad.length ? ': ' + bad.map((r) => r.name).join(', ') : ''}`);
if (!process.env.LPM_KEEP) rmSync(scratch, { recursive: true, force: true }); else console.log(`scratch kept: ${scratch}`);
process.exit(bad.length ? 1 : 0);
