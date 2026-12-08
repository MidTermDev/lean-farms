// node test/api.mjs: the checker's API client side (§5.4) against a mock backend on 127.0.0.1 (this process).
// One check job of the toy statement goes through buildhost.mjs (role=build: fetch by hash, build in the sandbox,
// POST the export) and sign.mjs serve (role=sign: fetch, re-check, sign, POST the record); the record must be
// accepted and its signature valid. A preflight job is then signed the same way. The mock reads the bodies as
// server/index.mjs does (the format of common.mjs api()); server/test/run.mjs drives the real backend with api().
import { createServer } from 'node:http';
import { spawnSync, spawn } from 'node:child_process';
import { mkdtempSync, rmSync, readFileSync, writeFileSync } from 'node:fs';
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
const job = { id: 'job-1', type: 'check', bounty, index: 0, statement_hash: statementHash, env_hash: envHash, archive_sha256: archiveSha,
  statement_file: statementFile, upload_receipt: C.signReceipt({ bounty, index: 0, archive_sha256: archiveSha, uploaded: now - 50 }, backend) };
const queue = { build: [job], sign: [] }, results = {};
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
    queue.sign.push({ ...job, ...e }); results.export = e; res.end(JSON.stringify({ ok: true, ...e }));
  } else if (req.method === 'POST' && (m = /^\/internal\/jobs\/([\w-]+)\/result$/.exec(u.pathname))) {
    if (refuse.has(m[1])) { res.writeHead(500).end(); return; }
    results[m[1]] = JSON.parse(body); last = results[m[1]].verdict_hash; res.end(JSON.stringify({ ok: true, hash: last }));
  }
  else res.writeHead(404).end();
});
await new Promise((r) => server.listen(0, '127.0.0.1', r));
const env = { ...process.env, LPM_API: `http://127.0.0.1:${server.address().port}`, LPM_TOKEN: token, LPM_ONCE: '1', LPM_STATE: join(scratch, 'state'),
  LPM_KEY: join(root, 'keys', 'test-checker.json'), LPM_MARKET: market, LPM_CONFIG: config, LPM_CHAIN_FIXTURE: join(scratch, 'chain.json'), LPM_BACKEND_KEY: C.b58enc(backend.pub) };
const run = (script, ...a) => new Promise((r) => spawn('node', [join(root, script), ...a], { env, stdio: ['ignore', 'ignore', 'inherit'] }).on('exit', r));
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
server.close(); rmSync(scratch, { recursive: true, force: true });
process.exit(ok ? 0 : 1);
