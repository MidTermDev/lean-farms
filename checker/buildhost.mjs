#!/usr/bin/env node
// The build host's side of the checker API (DESIGN.md §5.4; B1 and B4 of §3.5). Holds no key and signs nothing.
//   LPM_API=https://… LPM_TOKEN=… node buildhost.mjs
// Loop: GET /internal/jobs?role=build&limit=1; for each check job, fetch the archive (archive_sha256) and the
// statement package (statement_file: the sha256 of its .tar.gz) from /internal/files, re-checked by hash; run
// build.sh solution (the sandbox); POST /internal/jobs/:id/export with JSON
//   {exit_code, log, log_sha256, export_sha256, export}   (log ≤ 8 MB and export, both base64; "" if none)
import { readFileSync, writeFileSync, existsSync, mkdtempSync, rmSync } from 'node:fs';
import { join } from 'node:path';
import { tmpdir } from 'node:os';
import { spawnSync } from 'node:child_process';
import * as C from './common.mjs';

const A = C.api(process.env.LPM_API ?? C.fail('LPM_API is not set'), process.env.LPM_TOKEN ?? C.fail('LPM_TOKEN is not set'));
for (;;) {
  let jobs = [];
  try { jobs = await A.jobs('build', 1); } catch (e) { console.error(e.message); }
  for (const job of jobs) {
    if (job.type !== 'check') continue;
    const d = mkdtempSync(join(tmpdir(), 'lpm-b-'));
    try {
      writeFileSync(join(d, 'archive.tar.gz'), await A.file(job.archive_sha256));
      writeFileSync(join(d, 'package.tar.gz'), await A.file(job.statement_file));
      spawnSync('bash', [join(C.HERE, 'build.sh'), 'solution', join(d, 'package.tar.gz'), join(d, 'archive.tar.gz'), join(d, 'out')], { stdio: 'inherit' });
      const rd = (n) => existsSync(join(d, 'out', n)) ? readFileSync(join(d, 'out', n)) : Buffer.alloc(0);
      const log = rd('build.log'), exp = rd('solution.ndjson');
      await A.postExport(job.id, { exit_code: Number(rd('rc').toString().trim() || 1), log: log.toString('base64'), log_sha256: C.hex(C.sha256(log)),
        export_sha256: exp.length ? C.hex(C.sha256(exp)) : '', export: exp.toString('base64') });
    } catch (e) { console.error(`job ${job.id}: ${e.message}`); }
    finally { rmSync(d, { recursive: true, force: true }); }
  }
  if (process.env.LPM_ONCE && jobs.length) break; // tests: one batch of jobs, then exit
  await new Promise((r) => setTimeout(r, jobs.length ? 1000 : 10000));
}
