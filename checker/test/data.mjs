// node test/data.mjs [--farm DIR]
// The data-only path (DESIGN.md §3.12) through the real pipeline: the sandbox, the binding program, both kernels,
// the signer with the chain read from a fixture. Needs Docker and the environment image (as test/corpus.mjs).
//   1. the trusted table of the stand-in standard demo-sem-v0, made in the sandbox from its pinned files, is the
//      one pinned (corpus/standards.json), and the decoding of the fixture program is one declaration;
//   2. preflight of standard-slot statements (no package): ok, and the refusals;
//   3. checks of export uploads to such a bounty under an allow-list that lists NOBODY (nothing is built, so it
//      does not apply): the honest export is accepted and its Award is due; sorry is refused by the binding
//      program; an export the binding program passes and whose proof is wrong is refused by Lean's kernel; a
//      kernel stopped by its memory limit is a final refusal; another adapter than the bounty fixes is refused
//      (that a source submission still waits for the allow-list is test/api.mjs's);
//   4. --farm DIR (or LF_EXPORTS): the reference farm's seven v1.4 exports, DIR/P1.ndjson … P7.ndjson (a prover's
//      exports of Solution.target; scripts/lf-prove.mjs makes them): each is bound to its slot and accepted by both
//      kernels, all under one adapter hash. They are statements about the farm's Lean SOURCE, so they are bound
//      here under the test flag only (`allowSource`): no slot of v1.4 is proven of a build yet, and without the
//      flag each is refused, which is checked too.
// Exit 1 if anything differs.
import { readFileSync, writeFileSync, mkdtempSync, rmSync, existsSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';
import { tmpdir } from 'node:os';
import { spawnSync } from 'node:child_process';
import { gunzipSync, gzipSync } from 'node:zlib';
import { randomBytes } from 'node:crypto';
import * as C from '../common.mjs';

const root = C.HERE, fx = join(root, 'test', 'fixtures'), scratch = mkdtempSync(join(tmpdir(), 'lpm-data-'));
const args = process.argv.slice(2), farm = args.includes('--farm') ? args[args.indexOf('--farm') + 1] : process.env.LF_EXPORTS || null;
for (const k of ['test-checker', 'test-backend']) { mkdirSync(join(root, 'keys'), { recursive: true }); if (!existsSync(join(root, 'keys', `${k}.json`))) C.keygen(join(root, 'keys', `${k}.json`)); }
const backend = C.loadKey(join(root, 'keys', 'test-backend.json'));
const k58 = () => C.b58enc(randomBytes(32)), market = k58(), config = k58(), program = k58(), now = Math.floor(Date.now() / 1000);
// the environment of the data-only path: the one marked `data` (nanoda 0.4.33); its image must be built (env/…/local.sh)
const envs = JSON.parse(readFileSync(join(root, 'envs.json'), 'utf8')), denv = envs.find((e) => e.data), envHash = denv.digest.replace('sha256:', '');
writeFileSync(join(scratch, 'allow.txt'), '# nobody is invited\n');
const ENV = { ...process.env, LPM_ALLOW: join(scratch, 'allow.txt'), LPM_STANDARDS: join(root, 'corpus', 'standards.json'), LPM_KEY: join(root, 'keys', 'test-checker.json'), LPM_STATE: join(scratch, 'state'),
  LPM_MARKET: market, LPM_CONFIG: config, LPM_REVEAL: '600', LPM_CHAIN_FIXTURE: join(scratch, 'chain.json'), LPM_BACKEND_KEY: C.b58enc(backend.pub) };
const node = (a, env = {}) => { const r = spawnSync(process.execPath, a, { env: { ...ENV, ...env }, encoding: 'utf8', maxBuffer: 256 << 20 }); return { rc: r.status, out: r.stdout, err: r.stderr }; };
let failed = 0, n = 0;
const ok = (name, cond, detail = '') => { n++; if (!cond) failed++; console.log(`${cond ? 'ok  ' : 'FAIL'} ${name}${cond ? '' : `   ${String(detail).slice(0, 700)}`}`); };
const signedOf = (r) => { try { const j = JSON.parse(r.out); return j.signed ?? j; } catch { return null; } };

// ---- 1. the trusted table, and the decoding ----
const std = JSON.parse(readFileSync(ENV.LPM_STANDARDS, 'utf8'))['demo-sem-v0'];
{
  const t = node([join(root, 'data.mjs'), 'trusted', 'demo-sem-v0']);
  ok('the trusted table made in the sandbox from the pinned files is the pinned one', t.rc === 0 && JSON.parse(t.out).sha256 === std.data.trusted && std.data.trusted === readFileSync(join(fx, 'demo-full.table.sha256'), 'utf8').trim(), t.out + t.err);
}
const so = readFileSync(join(root, 'corpus', 'statements', 'std-sem-bytecode', 'program.so'));
const padded = Buffer.concat([so, Buffer.alloc(300)]); // on chain a program's account is larger than its file: zeros follow
const { digest } = await import('../../server/programdata.mjs');

const code = digest(padded);
const D = await import('../data.mjs');
const desc = (o = {}) => ({ v: 1, kind: 'standard-slot', standard: 'demo-sem-v0', trusted: std.data.trusted, slot: 'S1', cluster: 'devnet', program, code_sha256: code.sha256, code_length: code.length, adapter: 'any', env: denv.name, ...o });
const fixture = { now, accounts: {}, submits: {}, programs: { [program]: padded.toString('base64') } };
const saveChain = () => writeFileSync(join(scratch, 'chain.json'), JSON.stringify(fixture));
saveChain();

// ---- 2. preflight of a standard-slot statement ----
const pre = (d) => { writeFileSync(join(scratch, 'd.json'), JSON.stringify(d)); return node([join(root, 'sign.mjs'), 'preflight-data', join(scratch, 'd.json')]); };
{
  const r = pre(desc()), s = signedOf(r), rec = s?.record;
  ok('preflight of a standard-slot statement: ok, tagged, bytecode level, no package', r.rc === 0 && rec?.result === 'ok' && rec.standard === 'demo-sem-v0' && rec.slot === 'S1' && rec.level === 'bytecode' && rec.adapter === 'any'
    && rec.statement_hash === D.descriptorHash(desc()) && rec.build_hash === code.sha256 && rec.program === program && rec.chain_match === 'match' && rec.flags.includes('ANY_ADAPTER') && C.verifySigned(s), r.out + r.err);
  ok('its statement is printed from the standard\'s own names', /^DemoSem\.S1 \(DemoSem\.ofBuild Spec\.Built\.prog\) <any adapter/.test(rec?.kernel_print ?? ''), rec?.kernel_print);
  const bt = node([join(root, 'data.mjs'), 'built', 'demo-sem-v0', join(root, 'corpus', 'statements', 'std-sem-bytecode', 'program.so')]);
  const table = bt.rc === 0 ? readFileSync(JSON.parse(bt.out).path, 'utf8').split('\n') : [];
  ok('the decoding of the bytes is one declaration beside the trusted table, kept by the code\'s hash (zeros after the file do not change it)', bt.rc === 0 && table.length === 4 && JSON.parse(bt.out).sha256 === rec?.x_s_sha256, bt.out + bt.err);
  for (const [name, d, why] of [
    ['other code on chain than the statement names', desc({ code_sha256: 'ab'.repeat(32) }), /is not the code the statement names/],
    ['a slot the standard does not have', desc({ slot: 'S9' }), /S9 is not a slot/],
    ['another trusted table than the pinned one', desc({ trusted: 'cd'.repeat(32) }), /is not the one pinned/],
    ['a standard without a pinned table', desc({ standard: 'demo-std-v0' }), /is not the one pinned|no trusted table/],
    ['a program that is not there', desc({ program: k58() }), /no program with code/],
  ]) { const x = signedOf(pre(d))?.record; ok(`preflight refused: ${name}`, x?.result === 'refused' && why.test(x.reason) && !('standard' in x), JSON.stringify(x)); }
}

// ---- 3. checks of export uploads ----
const honest = readFileSync(join(fx, 'demo-proof.ndjson.gz'));
const lines = gunzipSync(honest).toString('utf8').split('\n').filter(Boolean);
// an export the binding program passes (the records are well formed, the statement is the slot) whose proof is not
// one: the theorem's value is replaced by the statement's own definition body
const wrong = (() => {
  const o = lines.map((l) => JSON.parse(l)), t = o.findLast((x) => x.thm).thm, target = o.findLast((x) => x.def && x.def.name !== undefined && o.some((y) => y.ie === t.type && y.const?.name === x.def.name)).def;
  t.value = target.value;
  return gzipSync(Buffer.from(o.map((x) => JSON.stringify(x)).join('\n') + '\n'));
})();
let idx = 0;
function job(d, upload, { prover = k58() } = {}) {
  const bounty = k58(), payee = k58(), sha = C.hex(C.sha256(upload));
  const acc = Buffer.alloc(448); acc.write('LPMBNTY1'); acc[8] = 1; acc.writeUInt32LE(1, 12); C.b58dec(config).copy(acc, 16);
  acc.writeBigUInt64LE(BigInt(now + 3600), 184); acc.writeBigUInt64LE(3600n, 192); C.b58dec(d.program).copy(acc, 208); Buffer.from(d.code_sha256, 'hex').copy(acc, 240);
  Buffer.from(D.descriptorHash(d), 'hex').copy(acc, 272); Buffer.from(envHash, 'hex').copy(acc, 304);
  fixture.accounts[bounty] = { owner: market, data: acc.toString('base64') };
  fixture.submits[`${bounty}:0`] = { commitment: C.commitment(bounty, payee, sha), payee, blockTime: now - 100, prover };
  saveChain();
  const dir = join(scratch, `j${idx++}`); mkdirSync(dir);
  writeFileSync(join(dir, 'archive.tar.gz'), upload);
  writeFileSync(join(dir, 'job.json'), JSON.stringify({ id: `data-${idx}`, type: 'check', bounty, index: 0, statement_hash: D.descriptorHash(d), env_hash: envHash, archive_sha256: sha, descriptor: d,
    upload_receipt: C.signReceipt({ bounty, index: 0, archive_sha256: sha, uploaded: now - 50 }, backend) }));
  return { dir, bounty, payee };
}
const check = (j, env) => { const r = node([join(root, 'sign.mjs'), 'check', join(j.dir, 'job.json'), j.dir], env); let o = null; try { o = JSON.parse(r.out); } catch {} return { ...r, o }; };
let adapterHash = null;
{
  const j = job(desc(), honest), r = check(j), rec = r.o?.record;
  adapterHash = rec?.adapter;
  ok('an honest export from a wallet nobody invited: accepted, the Award due', r.rc === 0 && rec?.result === 'accepted' && rec.standard === 'demo-sem-v0' && rec.slot === 'S1' && rec.level === 'bytecode' && /^[0-9a-f]{64}$/.test(rec.adapter)
    && rec.tools.bind === 'accept' && rec.tools.leanchecker === 'accept' && rec.tools.nanoda === 'accept' && rec.tools.nanoda_version === '0.4.33' && rec.env_hash === envHash && rec.export_sha256 === C.hex(C.sha256(gunzipSync(honest))) && /^[0-9a-f]{64}$/.test(rec.adapter_text_sha256)
    && Object.keys(rec).join() === C.CHECK_KEYS_STD.join() && C.verifySigned(r.o.signed) && r.o.award?.status === 'due', r.out.slice(-1500) + r.err);
  const text = existsSync(join(ENV.LPM_STATE, `${rec?.adapter_text_sha256}.adapter.txt`)) ? readFileSync(join(ENV.LPM_STATE, `${rec.adapter_text_sha256}.adapter.txt`), 'utf8') : '';
  ok('the adapter\'s rendering is kept by the hash the record names', /^Demo\.adapter\n\ndef Demo\.adapter : DemoSem\.Adapter :=/.test(text), text);
}
{
  const r = check(job(desc(), readFileSync(join(fx, 'case-Sorry.ndjson.gz')))), rec = r.o?.record;
  ok('sorry: rejected by the binding program, no kernel started', rec?.result === 'rejected' && /sorryAx/.test(rec.reason) && rec.tools.bind === 'reject' && rec.tools.leanchecker === '' && rec.slot === '' && Object.keys(rec).join() === C.CHECK_KEYS_STD.join(), r.out.slice(-800) + r.err);
}
{
  const r = check(job(desc(), wrong)), rec = r.o?.record;
  ok('a well-formed export of the right statement with a wrong proof: rejected by Lean\'s kernel', rec?.result === 'rejected' && rec.tools.bind === 'accept' && rec.tools.leanchecker === 'reject' && rec.tools.nanoda === '' && /leanchecker/.test(rec.reason), r.out.slice(-800) + r.err);
}
{
  const r = check(job(desc(), honest), { LPM_KERNEL_MEM: '12m' }), rec = r.o?.record;
  ok('a kernel stopped by its memory limit: a final refusal, not a retry', rec?.result === 'rejected' && rec.tools.bind === 'accept' && rec.tools.leanchecker === 'limit' && /limit/.test(rec.reason), r.out.slice(-800) + r.err);
}
{
  const r = check(job(desc(), honest), { LPM_EXPORT_MAX: '100000' }), rec = r.o?.record;
  ok('an export over the size limit: rejected by the binding program', rec?.result === 'rejected' && /larger than 100000 bytes/.test(rec.reason), r.out.slice(-800) + r.err);
}
{
  const fixed = desc({ adapter: adapterHash }), r = check(job(fixed, honest)), rec = r.o?.record;
  ok('a bounty that fixes the adapter by hash: the export with that adapter is accepted', rec?.result === 'accepted' && rec.adapter === adapterHash, r.out.slice(-800) + r.err);
  const r2 = check(job(fixed, readFileSync(join(fx, 'case-Inline.ndjson.gz')))), rec2 = r2.o?.record;
  ok('… and an export with another adapter is rejected', rec2?.result === 'rejected' && /the bounty fixes/.test(rec2.reason) && rec2.tools.nanoda === 'accept', r2.out.slice(-800) + r2.err);
}
{
  // a job that says it is a data job with a descriptor that is not the bounty's statement: no verdict
  const j = job(desc(), honest), bad = JSON.parse(readFileSync(join(j.dir, 'job.json'), 'utf8')); bad.descriptor = desc({ slot: 'S2' });
  writeFileSync(join(j.dir, 'job.json'), JSON.stringify(bad));
  const r = check(j);
  ok('a descriptor that is not the bounty\'s statement: no record', r.o?.signed === null && /descriptor is not the bounty's statement/.test(r.o.record.reason), r.out.slice(-600));
  // and a job that carries no descriptor (and no package) for an export upload is a fault, not a rejection
  delete bad.descriptor; writeFileSync(join(j.dir, 'job.json'), JSON.stringify(bad));
  const r2 = check(j);
  ok('an export upload handed out without its descriptor: no record (not a rejected archive)', r2.o?.signed === null && /neither the package nor the descriptor/.test(r2.o.record.reason), r2.out.slice(-600));
}

// ---- 3b. programs the model does not describe get no statement: refused at preflight, finally, and again at a check ----
{
  const Elf = await import('../elf.mjs');
  const progs = { v0: readFileSync(join(root, '..', 'farm', 'tests', 'fixtures', 'mainnet', 'ptoken.so')), junk: Buffer.from('not an ELF file: nothing a loader would take, for a while longer than a header is long.....'),
    syscall: readFileSync(join(root, 'corpus', 'statements', 'syscall', 'program.so')), cut: so.subarray(0, 600) };
  const at = {};
  for (const [n, b] of Object.entries(progs)) { at[n] = k58(); fixture.programs[at[n]] = b.toString('base64'); }
  saveChain();
  const dOf = (n) => { const c = digest(progs[n]); return desc({ program: at[n], code_sha256: c.sha256, code_length: c.length }); };
  for (const [n, flag, why] of [['v0', /^NOT_SBPF_V3:0$/, /sBPF version 0/], ['junk', /^BAD_ELF$/, /not a program the model describes/], ['cut', /^BAD_ELF$/, /not a program the model describes/], ['syscall', /^UNMODELLED_SYSCALL:0x[0-9a-f]+/, /system calls the model does not know/]]) {
    const x = signedOf(pre(dOf(n)))?.record;
    ok(`preflight refused, finally: ${n === 'v0' ? 'a program of another sBPF version (mainnet\'s p-token build)' : n === 'junk' ? 'bytes that are not a program' : n === 'cut' ? 'a program cut short' : 'a program with a system call the model does not know'}`,
      x?.result === 'refused' && why.test(x.reason) && x.flags.length === 1 && flag.test(x.flags[0]) && !('standard' in x) && !('level' in x) && x.x_s_sha256 === '', JSON.stringify(x));
  }
  // a bounty posted for such a statement all the same (no preflight is needed to post): the check refuses it too
  const j = job(dOf('v0'), honest), r = check(j), rec = r.o?.record;
  ok('a check of a statement about such a program: rejected (no table of its decoding exists, and none is made)', rec?.result === 'rejected' && /not one the model describes/.test(rec.reason) && rec.tools.bind === '' && Object.keys(rec).join() === C.CHECK_KEYS_STD.join(), r.out.slice(-600) + r.err);
  // the kit's generator and the checker's decoder write the same definition for the programs both take (in the image)
  const dir = join(scratch, 'gen'); mkdirSync(dir); spawnSync('chmod', ['755', dir]);
  const names = { farm: join(root, '..', 'farm', 'build', 'lean_farms.so'), market: join(root, '..', 'build', 'market.so'), small: join(root, 'corpus', 'statements', 'std-sem-bytecode', 'program.so') };
  for (const [n, f] of Object.entries(names)) { writeFileSync(join(dir, `${n}.so`), readFileSync(f)); }
  spawnSync('chmod', ['-R', 'a+rX', dir]);
  const outDir = join(scratch, 'gen-out');
  const g = spawnSync('bash', [join(root, 'sandbox.sh'), '-t', '300', '-m', '2g', '-i', `${dir}:p`, ...Object.keys(names).map((n) => ['-o', `out/${n}.lean`]).flat(), '--', 'sh', '-c',
    `mkdir -p /job/out; for n in ${Object.keys(names).join(' ')}; do node /opt/env/kit/scripts/spec-gen.mjs /in/p/$n.so prog > /job/out/$n.lean || exit 1; done`], { env: { ...ENV, LPM_OUT: outDir }, encoding: 'utf8' });
  const same = g.status === 0 && Object.entries(names).every(([n, f]) => Elf.defOf(readFileSync(join(outDir, 'out', `${n}.lean`), 'utf8').replace(`${n}.so:`, 'program.so:')) === Elf.builtLean(Elf.strictV3(readFileSync(f))));
  ok('the kit\'s generator writes, for the farm, the market and the small program, the definition the checker\'s strict decoder writes', same, g.stdout + g.stderr);
}

// ---- 4. the reference farm's seven v1.4 exports (source level: under the test flag only) ----
if (farm) {
  const env = { ...ENV, LPM_STANDARDS: join(root, 'standards.json'), LPM_STATE: process.env.LPM_STATE || join(scratch, 'farm-state') };
  const adapters = new Set();
  for (let i = 1; i <= 7; i++) {
    const f = join(farm, `P${i}.ndjson`), t0 = Date.now();
    const plain = node([join(root, 'inside', 'bind.mjs'), 'check', f, '--trusted', JSON.parse(node([join(root, 'data.mjs'), 'trusted', 'farm-safety-v1.4'], env).out).path, '--standards', env.LPM_STANDARDS, '--standard', 'farm-safety-v1.4'], env);
    ok(`farm P${i}: without the test flag a source-level statement is refused`, plain.rc === 1 && /ofSource/.test(JSON.parse(plain.out).reason), plain.out.slice(0, 300) + plain.err);
    const r = node([join(root, 'data.mjs'), 'check', 'farm-safety-v1.4', f, '--allow-source'], env);
    let o = null; try { o = JSON.parse(r.out.trim().split('\n').pop()); } catch {}
    ok(`farm P${i}: bound to its slot (source level, test flag) and accepted by both kernels (${Math.round((Date.now() - t0) / 1000)} s)`, r.rc === 0 && o?.result === 'accept' && o.slot === `P${i}` && o.level === 'source' && o.tools.leanchecker === 'accept' && o.tools.nanoda === 'accept', r.out.slice(-600) + r.err);
    ok(`farm P${i}: the normal form the kernels were given is the exporter's own bytes`, o?.norm_sha256 === C.hex(C.sha256(readFileSync(f))), o?.norm_sha256);
    if (o?.adapter) adapters.add(o.adapter);
  }
  ok('the seven statements have one adapter hash', adapters.size === 1, [...adapters].join(' '));
} else console.log('(the reference farm\'s seven exports were not given: --farm DIR)');

rmSync(scratch, { recursive: true, force: true });
console.log(`\n${n - failed} of ${n} passed`);
process.exit(failed ? 1 : 0);
