// node test/refuse.mjs: the stalling fix. A `refused` record resolves an index the checker gives no verdict on, so
// that it no longer holds back the accepted submissions after it; it is signed only on the signer's own grounds
// and never before LPM_REFUSE_AFTER after the Submit's block time. The signer runs as `sign.mjs check` against a
// chain fixture whose clock the test moves; `docker` is a stand-in first on PATH that answers as the kernels would
// (accepting, or never answering), and leaves a mark each time it is called: nothing here starts a sandbox.
import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync, readFileSync, writeFileSync, existsSync, mkdirSync, chmodSync } from 'node:fs';
import { join } from 'node:path';
import { tmpdir } from 'node:os';
import { gzipSync } from 'node:zlib';
import { randomBytes } from 'node:crypto';
import * as C from '../common.mjs';

const root = C.HERE, scratch = mkdtempSync(join(tmpdir(), 'lpm-refuse-'));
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
let ok = true;
const expect = (name, cond, detail = '') => { console.log(`${cond ? 'ok  ' : 'FAIL'} ${name}${!cond && detail ? `  (${detail})` : ''}`); ok &&= !!cond; };

const pkg = tar(C.dirFiles(join(root, 'corpus/statements/toy'))), arc = tar(C.dirFiles(join(root, 'corpus/honest/toy')).filter((f) => f.path !== 'case'));
const statementHash = C.manifestHash(C.packageFiles(pkg)), archiveSha = C.hex(C.sha256(arc));
const envHash = JSON.parse(readFileSync(join(root, 'envs.json'), 'utf8'))[0].digest.replace('sha256:', '');
const k58 = () => C.b58enc(randomBytes(32)), market = k58(), config = k58(), bounty = k58(), payee = k58();
mkdirSync(join(scratch, 'k'));
const key = (n) => (C.keygen(join(scratch, 'k', `${n}.json`)), C.loadKey(join(scratch, 'k', `${n}.json`)));
const checker = key('checker'), backend = key('backend'), listed = key('listed'), other = key('other');
const L = C.b58enc(listed.pub), N = C.b58enc(other.pub);
const T0 = Math.floor(Date.now() / 1000) - 5000, R = 600, AFTER = 1000;
// the bounty as the v2 market writes it (464 bytes): OPEN, four submissions, far from expiry
const d = Buffer.alloc(464); d.write('LPMBNTY2'); d[8] = 1; d.writeUInt32LE(4, 12); C.b58dec(config).copy(d, 16);
d.writeBigUInt64LE(BigInt(T0 + 100000), 184); d.writeBigUInt64LE(3600n, 192); Buffer.from(statementHash, 'hex').copy(d, 272); Buffer.from(envHash, 'hex').copy(d, 304);
// index 0: a wallet that is not listed; 1, 2, 3: the listed wallet
const sub = (prover) => ({ commitment: C.commitment(bounty, payee, archiveSha), payee, blockTime: T0, prover });
let extra = { accounts: {}, submits: {} };
const chainAt = (now) => writeFileSync(join(scratch, 'chain.json'), JSON.stringify({ now, accounts: { [bounty]: { owner: market, data: d.toString('base64') }, ...extra.accounts },
  submits: { [`${bounty}:0`]: sub(N), [`${bounty}:1`]: sub(L), [`${bounty}:2`]: sub(L), [`${bounty}:3`]: sub(L), ...extra.submits } }));
const allow = (...w) => writeFileSync(join(scratch, 'allow.txt'), w.join('\n') + '\n');
allow(L);
// the stand-in docker: `exec` answers as the tool named would when it accepts; in mode "timeout" the tools print
// nothing and the container is gone (sandbox.sh then reports 124)
mkdirSync(join(scratch, 'bin'));
writeFileSync(join(scratch, 'bin', 'docker'), `#!/bin/sh
echo "$@" >> ${join(scratch, 'docker-called')}
mode=$(cat ${join(scratch, 'mode')} 2>/dev/null)
case "$1" in
  inspect) [ "$mode" = timeout ] && echo false || echo true ;;
  exec) [ "$mode" = timeout ] && exit 1
    case "$*" in
      *leanchecker*) echo "Lean default kernel accepts the solution" ;;
      *nanoda_bin*) echo "Checked 3 declarations with no errors" ;;
      *Compare.lean*) echo "compare: accept" ;;
    esac ;;
esac
exit 0
`); chmodSync(join(scratch, 'bin', 'docker'), 0o755);
const called = () => existsSync(join(scratch, 'docker-called')) ? readFileSync(join(scratch, 'docker-called'), 'utf8').split('\n').filter(Boolean).length : 0;
// what the build host would have left for a check: the archive, the package, an export and a clean exit
const dir = join(scratch, 'job'); mkdirSync(dir);
writeFileSync(join(dir, 'archive.tar.gz'), arc); writeFileSync(join(dir, 'package.tar.gz'), pkg);
writeFileSync(join(dir, 'solution.ndjson'), '{"an":"export"}\n'); writeFileSync(join(dir, 'build.log'), 'built\n'); writeFileSync(join(dir, 'rc'), '0');
const bare = join(scratch, 'bare'); mkdirSync(bare); // what a job that asks for a refusal carries: the archive alone
writeFileSync(join(bare, 'archive.tar.gz'), arc); writeFileSync(join(bare, 'package.tar.gz'), pkg);
const state = join(scratch, 'state'); mkdirSync(join(state, 'xs'), { recursive: true });
writeFileSync(join(state, 'xs', `${statementHash}.ndjson`), '{"the":"statement"}\n');
const auth = [{ wallet: L, signature: C.b58enc(listed.sign(C.uploadMessage('devnet', statementHash))) }];
const jobOf = (index, more = {}) => ({ id: `j${index}`, type: 'check', bounty, index, statement_hash: statementHash, env_hash: envHash, archive_sha256: archiveSha, statement_auth: auth,
  upload_receipt: C.signReceipt({ bounty, index, archive_sha256: archiveSha, uploaded: T0 + 50 }, backend), ...more });
const env = { ...process.env, PATH: `${join(scratch, 'bin')}:${process.env.PATH}`, LPM_ALLOW: join(scratch, 'allow.txt'), LPM_STATE: state, LPM_KEY: join(scratch, 'k', 'checker.json'),
  LPM_CLUSTER: 'devnet', LPM_MARKET: market, LPM_CONFIG: config, LPM_CHAIN_FIXTURE: join(scratch, 'chain.json'), LPM_BACKEND_KEY: C.b58enc(backend.pub),
  LPM_REVEAL: String(R), LPM_REFUSE_AFTER: String(AFTER), LPM_REFUSE_ATTEMPTS: '3', LPM_REFUSE_GAP: '2', LPM_KERNEL_TIMEOUT: '5' };
const run = (job, from = dir, now = null) => {
  if (now != null) chainAt(now);
  writeFileSync(join(scratch, 'job.json'), JSON.stringify(job));
  const r = spawnSync('node', [join(root, 'sign.mjs'), 'check', join(scratch, 'job.json'), from], { env, encoding: 'utf8' });
  try { return JSON.parse(r.stdout); } catch { return { failed: r.stdout + r.stderr }; }
};
const log = () => existsSync(join(state, 'records.jsonl')) ? readFileSync(join(state, 'records.jsonl'), 'utf8').split('\n').filter(Boolean).map((l) => JSON.parse(l)) : [];
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

// ---- the stall, and its end: index 0 revealed by a wallet that is not listed, index 1 accepted ----
const a1 = run(jobOf(1), dir, T0 + 700);
expect('index 1 (a listed wallet) is accepted, and not awarded: index 0 is unresolved', a1.signed?.record.result === 'accepted' && a1.award?.status === 'waiting' && /index 0 unresolved/.test(a1.award.reason), JSON.stringify(a1).slice(0, 400));
let c = called();
const e0 = run(jobOf(0, { refuse: true }), bare, T0 + AFTER - 1);
expect('index 0 one second before the refusal time: no record at all, nothing built', e0.signed === null && /not on the allow-list/.test(e0.record.reason) && log().length === 1 && called() === c, JSON.stringify(e0).slice(0, 400));
const r0 = run(jobOf(0, { refuse: true }), bare, T0 + AFTER);
expect('index 0 at the refusal time: a refused record, reason not-invited, nothing built', r0.signed?.record.result === 'refused' && r0.signed.record.reason === 'not-invited' && called() === c, JSON.stringify(r0).slice(0, 400));
expect('the refused record is a check record: the frozen keys in their order, signed by the checker, chained onto the accepted one',
  !!r0.signed && Object.keys(r0.signed.record).join() === C.CHECK_KEYS.join() && C.verifySigned(r0.signed) && r0.signed.checker === C.b58enc(checker.pub) && r0.signed.record.prev === a1.signed.verdict_hash
  && r0.signed.record.commitment === sub(N).commitment && r0.signed.record.payee === payee && r0.signed.record.archive_sha256 === archiveSha);
expect('and index 1 is now due its Award', r0.award?.status === 'due' && r0.award.index === 1 && r0.award.verdict_hash === a1.signed.verdict_hash, JSON.stringify(r0.award));
// the job's `refuse` flag is a hint: the same refusal is reached without it, and the flag alone refuses nobody
const n = log().length;
const again = run(jobOf(0), dir, T0 + AFTER + 50);
expect('a refused index stays refused: no second record for it, even a full check job', again.signed === null && /already resolved/.test(again.record.reason) && log().length === n, JSON.stringify(again).slice(0, 300));
allow(L, N);
const invited = run(jobOf(0), dir, T0 + AFTER + 60);
expect('nor once its wallet is invited (it may submit again): the index is final, and never awarded', invited.signed === null && log().length === n && invited.record.result === 'error');

// ---- a lying backend ----
allow(L);
c = called();
const l2 = run(jobOf(2, { refuse: true }), bare, T0 + AFTER + 100);
expect('a refusal asked for a listed wallet\'s submission: no record (not refused, and not rejected for its missing build)', l2.signed === null && /not refused/.test(l2.record.reason) && log().length === n && called() === c, JSON.stringify(l2).slice(0, 300));
const l3 = run(jobOf(2, { refuse: true, statement_auth: [] }), bare, T0 + AFTER + 100);
expect('the same with the statement\'s signatures withheld: it waits, no record', l3.signed === null && log().length === n && called() === c, JSON.stringify(l3).slice(0, 300));
const l4 = run(jobOf(0, { refuse: true, upload_receipt: C.signReceipt({ bounty, index: 0, archive_sha256: archiveSha, uploaded: T0 + 50 }, checker) }), bare, T0 + AFTER + 100);
expect('a refusal with a receipt the backend\'s key did not sign: no record', l4.signed === null && log().length === n);
allow(); // the listed wallet is taken off the list after its verdict
const l1 = run(jobOf(1, { refuse: true }), bare, T0 + AFTER + 100);
expect('an index that has its verdict is never refused afterwards', l1.signed === null && /already resolved/.test(l1.record.reason) && log().length === n, JSON.stringify(l1).slice(0, 300));
allow(L);

// ---- no answer from the kernels: refused after three counted runs, not before the refusal time ----
writeFileSync(join(scratch, 'mode'), 'timeout');
const tries = () => existsSync(join(state, 'attempts.jsonl')) ? readFileSync(join(state, 'attempts.jsonl'), 'utf8').split('\n').filter(Boolean).length : 0;
const t1 = run(jobOf(2), dir, T0 + 700), t1b = run(jobOf(2), dir, T0 + 700);
expect('kernels that do not answer: an error, not published; two runs within the gap count once', t1.signed === null && t1.record.result === 'error' && t1b.signed === null && tries() === 1 && log().length === n, JSON.stringify(t1).slice(0, 300));
await sleep(2100); const t2 = run(jobOf(2), dir, T0 + 800);
await sleep(2100); const t3 = run(jobOf(2), dir, T0 + AFTER - 1);
expect('three counted runs before the refusal time: still no record', t2.signed === null && t3.signed === null && tries() === 3 && log().length === n);
const t4 = run(jobOf(2), dir, T0 + AFTER);
expect('at the refusal time: refused, reason over-budget (every run ran out of time)', t4.signed?.record.result === 'refused' && t4.signed.record.reason === 'over-budget' && t4.signed.record.tools.leanchecker === 'timeout', JSON.stringify(t4).slice(0, 400));
// one run only, late: not enough
const t5 = run(jobOf(3), dir, T0 + AFTER + 500);
expect('a first run without an answer, long after the refusal time: an error, no record (the count is the signer\'s own)', t5.signed === null && t5.record.result === 'error' && log().length === n + 1);
writeFileSync(join(scratch, 'mode'), '');
const a3 = run(jobOf(3), dir, T0 + AFTER + 600);
expect('and when the kernels answer, the same submission is accepted', a3.signed?.record.result === 'accepted', JSON.stringify(a3).slice(0, 300));

// ---- the chain ----
const recs = log();
expect('the signer\'s log: accepted, refused, refused, accepted; every record signed, each chained onto the one before',
  recs.map((x) => `${x.record.index}:${x.record.result}`).join() === '1:accepted,0:refused,2:refused,3:accepted' && recs.every((x) => C.verifySigned(x))
  && recs.every((x, i) => x.record.prev === (i ? recs[i - 1].verdict_hash : '0'.repeat(64))), recs.map((x) => `${x.record.index}:${x.record.result}`).join());

// ---- a payee Award never takes (the third red team's L1): the checker's own key, the config: refused at once ----
{
  const ck = C.b58enc(checker.pub), bp = k58(), bq = k58();
  const at = (b, p) => ({ commitment: C.commitment(b, p, archiveSha), payee: p, blockTime: T0, prover: L });
  extra = { accounts: { [bp]: { owner: market, data: d.toString('base64') }, [bq]: { owner: market, data: d.toString('base64') } }, submits: { [`${bp}:0`]: at(bp, ck), [`${bq}:0`]: at(bq, config) } };
  const pj = (b) => jobOf(0, { id: `p-${b}`, bounty: b, upload_receipt: C.signReceipt({ bounty: b, index: 0, archive_sha256: archiveSha, uploaded: T0 + 50 }, backend) });
  const p1 = run(pj(bp), dir, T0 + 700), p2 = run(pj(bq), dir, T0 + 700);
  expect('an accepted proof whose payee is the checker\'s own key (Award names it beside the payee: BadPayee): refused at once, bad-payee, never awarded', p1.signed?.record.result === 'refused' && p1.signed.record.reason === 'bad-payee' && p1.award === null, JSON.stringify(p1).slice(0, 300));
  expect('…and one whose payee is the config account: the same', p2.signed?.record.result === 'refused' && p2.signed.record.reason === 'bad-payee', JSON.stringify(p2).slice(0, 300));
}

rmSync(scratch, { recursive: true, force: true });
console.log(ok ? '\nall passed' : '\nFAILED');
process.exit(ok ? 0 : 1);
