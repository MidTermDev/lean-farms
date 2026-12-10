// The backend's side of the data-only path (DESIGN.md §3.12) on the fixture chain: standard-slot statements given
// as a descriptor, export uploads to their bounties, the queue's bounds and the wait after a refusal, what the
// signer's records carry and what the directory makes of them. The allow-list lists NOBODY throughout: none of
// this is built, so none of it waits.   node server/test/data.mjs
import { createHash } from "node:crypto";
import { mkdtempSync, writeFileSync, readFileSync } from "node:fs";
import path from "node:path";
import { tmpdir } from "node:os";
import { gzipSync } from "node:zlib";
import * as M from "../../web/src/market.js";
import { descriptor, descriptorHash, descriptorText } from "../../web/src/standard.js";
import { CHECK_KEYS_STD, PREFLIGHT_KEYS_STD, PREFLIGHT_KEYS, api as checkerApi } from "../../checker/common.mjs";
import { encodeBounty } from "./encode.mjs";
import { boot, seed, api, auth, TOKEN } from "./harness.mjs";
import { addr, keyOf, addTx, submitLogs, setAccount, setProgram, archiveOf, ENV_HASH } from "./world.mjs";
import { digest } from "../programdata.mjs";

let failed = 0, passed = 0;
const check = (what, ok, detail = "") => { if (ok) passed++; else failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${!ok && detail ? `  (${String(detail).slice(0, 500)})` : ""}`); };
const H = (b) => createHash("sha256").update(b).digest("hex");
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const scratch = mkdtempSync(path.join(process.env.SCRATCH || tmpdir(), "lpm-data-test-"));

// the test's standards file, with a trusted table pinned for the standard in force (any 64 hex digits: the backend
// only compares it with what a descriptor names; the checker is the one that has the table)
const TRUSTED = "7a".repeat(32);
const stds = JSON.parse(readFileSync(new URL("./standards.json", import.meta.url), "utf8")), STD = Object.keys(stds)[0];
stds[STD].data = { trusted: TRUSTED };
writeFileSync(path.join(scratch, "standards.json"), JSON.stringify(stds));
// two environments, as the checker has them: the first for packages, the second (marked `data`) for this path
const ENVN = "lean-4.36.0-kit-0.2.0-nanoda-0.4.33", DATA_ENV_HASH = "9c".repeat(32);
writeFileSync(path.join(scratch, "envs.json"), JSON.stringify([{ name: "lean-4.36.0-kit-0.2.0", digest: `sha256:${ENV_HASH}` }, { name: ENVN, digest: `sha256:${DATA_ENV_HASH}`, data: true }]));
const BENV = { PROGRAMS_REFRESH: "1", PROGRAMS_TICK: "150", ALLOW_LIST: "", STANDARDS_FILE: path.join(scratch, "standards.json"), ENVS_FILE: path.join(scratch, "envs.json"), EXPORT_MAX_GZ: "300000", DATA_QUEUE_MAX: "3", DATA_BACKOFF: "3", DATA_PREFLIGHTS_MAX: "3" };

const h = await boot({ port: 18470, reveal: 7200, env: BENV });
try {
  await seed(h).catch(() => {}); // (under the empty allow-list the seeded packages wait; the world's records are not posted)
  const A = checkerApi(h.base, TOKEN), T = Math.floor(Date.now() / 1000);
  const json = (b, ip = "198.51.100.7") => ({ method: "POST", headers: { "Content-Type": "application/json", "X-Real-IP": ip }, body: JSON.stringify(b) });
  const so = Buffer.concat([Buffer.from("\x7fELF a program for the data-only path "), Buffer.alloc(900, 7)]), prog = addr("data-program"), other = addr("data-other-program");
  setProgram(h.w, prog, { so, authority: addr("data-upgrade-authority") }); setProgram(h.w, other, { so: Buffer.concat([so, Buffer.from("x")]) });
  const code = digest(Buffer.concat([so, Buffer.alloc(300)]));
  const D = (o = {}) => ({ v: 1, kind: "standard-slot", standard: STD, trusted: TRUSTED, slot: "P3", cluster: "devnet", program: prog, code_sha256: code.sha256, code_length: code.length, adapter: "any", env: ENVN, ...o });
  const cfg = (await api(h, "/api/config")).json;
  check("the data-only path is open while source checking is by allow-list", cfg.checking === "allow-list" && cfg.data_checking === "open" && cfg.data_limits.export_gz === 300000 && cfg.data_limits.waiting_per_wallet === 2);

  // ---- the statement: a descriptor ----
  const st = (d, ip) => api(h, "/api/standard-statements", json(d, ip));
  check("a statement about a program that is not listed is refused", (await st(D())).status === 400);
  for (const p of [prog, other]) await api(h, "/api/programs", json({ address: p, cluster: "devnet" }, "198.51.100.9"));
  const bad = [[{ ...D(), title: "safe" }, /fields are/], [D({ standard: "nope" }), /no standard/], [D({ trusted: "00".repeat(32) }), /trusted: the table pinned/], [D({ slot: "P9" }), /slot:/],
    [D({ env: "other-env" }), /env:/], [D({ env: "lean-4.36.0-kit-0.2.0" }), /env: a statement without a package names/], [D({ adapter: "ANY" }), /adapter/], [D({ code_length: 0 }), /code_length/], [D({ cluster: "testnet" }), /cluster/], [D({ program: "x" }), /program/]];
  const answers = []; for (const [d] of bad) answers.push(await st(d));
  check("descriptors with an unknown field, standard, table, slot, environment, adapter, length, cluster or program are refused", answers.every((r, i) => r.status === 400 && bad[i][1].test(r.json.error)), answers.map((r) => `${r.status} ${r.json?.error}`).join(" | "));
  check("only JSON is taken, and little of it", (await api(h, "/api/standard-statements", { method: "POST", headers: { "Content-Type": "text/plain" }, body: "{}" })).status === 415
    && (await api(h, "/api/standard-statements", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ x: "y".repeat(3000) }) })).status === 413);
  // ---- the descriptor's canonical form (web/src/standard.js): one hash however it was written ----
  {
    const d = D(), canon = descriptorText(d), throws = (x) => { try { descriptor(x); return false; } catch { return true; } };
    const shuffled = Object.fromEntries(Object.entries(d).reverse());
    check("canonical form: the key order of what is sent does not matter; the hash is over the one order", descriptorText(shuffled) === canon && descriptorHash(shuffled) === descriptorHash(d) && canon.startsWith('{"v":1,"kind":"standard-slot","standard":'));
    check("canonical form: a number written otherwise (1.6e4 for 16000) is the same statement; a text, a fraction, a negative or an inexact number is refused",
      descriptorHash(JSON.parse(canon.replace(`"code_length":${d.code_length}`, `"code_length":${(d.code_length / 100).toFixed(2)}e2`))) === descriptorHash(d)
      && [String(d.code_length), d.code_length + 0.5, -1, 2 ** 53, null, [d.code_length]].every((v) => throws({ ...d, code_length: v })));
    check("canonical form: look-alike and invisible characters, other cases of hex, and values of other types are refused, not normalised",
      [{ slot: "P3" + String.fromCharCode(0x200b) }, { slot: String.fromCharCode(0x420) + "3" }, { standard: STD + " " }, { standard: STD.toUpperCase() === STD ? STD + "x" : STD.toUpperCase() + String.fromCharCode(0x301) }, { adapter: "AB".repeat(32) }, { code_sha256: d.code_sha256.toUpperCase() }, { trusted: TRUSTED + "0" },
        { cluster: "Devnet" }, { program: d.program + " " }, { program: d.program.replace(/.$/, "0") }, { env: ENVN + String.fromCharCode(10) }, { v: 2 }, { kind: "standard" }, { v: "1" }, { adapter: 5 }, { slot: ["P3"] }, { extra: 1 }].every((o) => throws({ ...d, ...o })));
    // a key given twice in the JSON that is sent: the parser keeps the last, and the hash is of what was kept
    const twice = canon.replace('"slot":"P3"', '"slot":"P1","slot":"P3"');
    check("canonical form: a key written twice is read once (the last), and the answer's hash is the canonical statement's", twice !== canon && descriptorHash(JSON.parse(twice)) === descriptorHash(d));
  }
  const s1 = await st(D(), "198.51.100.10");
  const hash = descriptorHash(D());
  check("a standard-slot statement is taken without a package: its hash is over the descriptor", s1.status === 200 && s1.json.statement_hash === hash && hash === H("lean-farms standard statement v1\n" + descriptorText(D())) && !!s1.json.job
    && s1.json.post.build_hash === code.sha256 && s1.json.post.program_id === prog && s1.json.post.env_hash === DATA_ENV_HASH, JSON.stringify(s1.json));
  check("posting it again changes nothing", (await st(D(), "198.51.100.11")).json.job === s1.json.job);
  const sv = (await api(h, `/api/statements/${hash}`)).json;
  check("it is shown with its descriptor, no files, not waiting for the allow-list", sv.data?.slot === "P3" && sv.files.length === 0 && sv.waiting === null && sv.title === `P3 ${stds[STD].slots.P3.title}` && (await api(h, `/api/statements/${hash}/package`)).status === 404, JSON.stringify(sv).slice(0, 300));
  // (a job is handed out once per lease: what the signer was given is remembered here)
  const given = new Map(), take = async () => { for (const j of await A.jobs("sign", 20)) given.set(j.type === "preflight" ? `p:${j.statement_hash}` : `c:${j.bounty}:${j.index}`, j); return [...given.values()]; };
  const pj = (await take()).filter((j) => j.type === "preflight");
  check("its preflight job goes to the signer with the descriptor, though nobody is on the allow-list (the packages wait)", pj.length === 1 && pj[0].statement_hash === hash && pj[0].descriptor.program === prog && pj[0].statement_file === null && pj[0].statement_auth.length === 0, JSON.stringify(pj));
  // the bound on waiting preflights (three here): the fourth new statement is told to come back
  const more = []; for (const slot of ["P1", "P2", "P4"]) more.push(await st(D({ slot }), "198.51.100.8"));
  check("at most DATA_PREFLIGHTS_MAX statements wait for a preflight at once", more.map((r) => r.status).join() === "200,200,503", more.map((r) => r.status).join());
  // the signer's preflight record (the keys of a tagged preflight; the adapter is "any")
  const pre = (d, o = {}) => h.ck.signRec(Object.fromEntries(PREFLIGHT_KEYS_STD.filter((k) => k !== "prev").map((k) => [k, ({ v: 1, kind: "preflight", cluster: "devnet", statement_hash: descriptorHash(d), env_hash: DATA_ENV_HASH, build_hash: d.code_sha256,
    program: d.program, x_s_sha256: H("built table"), kernel_print: "FarmSafety.P3 (FarmSafety.ofBuild Spec.Built.prog) <any adapter>", flags: ["ANY_ADAPTER"], sanity: { satisfiable: false, discriminates: false }, tools: { decode: "ok" },
    chain_match: "match", standard: d.standard, slot: d.slot, level: "bytecode", adapter: d.adapter, result: "ok", reason: "", started: T, finished: T + 5, checker_commit: "c0ffee1", ...o })[k]])));
  const postRec = (jobId, rec) => A.postResult(jobId, { record: JSON.parse(rec.text), verdict_hash: rec.hash, signature: rec.signature, checker: h.ck.key.publicKey });
  await postRec(pj[0].id, pre(D()));
  const sv2 = (await api(h, `/api/statements/${hash}`)).json;
  check("after the preflight: ok, bytecode level, the standard's tag", sv2.preflight?.result === "ok" && sv2.subject === "bytecode" && sv2.flags.includes("ANY_ADAPTER") && JSON.parse(sv2.preflight.record).standard === STD, JSON.stringify(sv2).slice(0, 400));

  // ---- the bounty (the unchanged market program), commitments, export uploads ----
  const sponsor = addr("data-sponsor"), bounty = addr("bounty-data"), bountyX = addr("bounty-data-x");
  const mk = (b, d, programId, submissions) => {
    setAccount(h.w, b, { owner: h.market, lamports: BigInt(M.BOUNTY_RENT) + 1_000_000_000n, data: encodeBounty({ state: 1, kind: 0, submissions, config: h.config, sponsor, base: M.BOUNTY_RENT, expiry: T + 86400, grace: 604800, delay: 172800,
      programId, buildHash: d.code_sha256, statementHash: descriptorHash(d), envHash: DATA_ENV_HASH }) });
    addTx(h.w, { ixs: [M.post({ market: h.market, kind: M.SOL, sponsor, bounty: b, config: h.config, expiry: T + 86400, programId, buildHash: d.code_sha256, statementHash: descriptorHash(d), envHash: DATA_ENV_HASH })], payer: sponsor, time: T });
  };
  mk(bounty, D(), prog, 6);
  const exp = (name) => gzipSync(Buffer.from(`{"meta":"a stand-in for an export"}\n${name}\n`));
  const w1 = keyOf("data-prover-1"), w2 = keyOf("data-prover-2"), w3 = keyOf("data-prover-3");
  const commit = (b, index, prover, upload) => { const payee = addr(`payee-${index}-${prover.publicKey}`); addTx(h.w, { ixs: [M.submit({ market: h.market, prover: prover.publicKey, bounty: b, payee, commitment: M.hex(M.commitment(b, payee, H(upload))) })], payer: prover.publicKey, time: T, logs: submitLogs(h.market, index) }); return payee; };
  const up = (b, index, bytes, ip = `203.0.113.${index + 1}`) => api(h, `/api/submissions/${b}/${index}/archive`, { method: "POST", headers: { "Content-Type": "application/gzip", "X-Real-IP": ip }, body: bytes });
  const sub = async (b, index) => (await api(h, `/api/bounties/${b}`)).json.submission_list[index];
  const e0 = exp("zero"), e1 = exp("one"), e2 = exp("two"), e3 = exp("three"), big = gzipSync(Buffer.from(Array.from({ length: 60000 }, () => Math.random().toString(36)).join("")));
  const payees = [commit(bounty, 0, w1, e0), commit(bounty, 1, w1, e1), commit(bounty, 2, w1, e2), commit(bounty, 3, w2, e3), commit(bounty, 4, w3, big), commit(bounty, 5, w3, Buffer.from("not gzip"))];
  for (let i = 0; i < 50 && !(await api(h, `/api/bounties/${bounty}`)).json?.statement; i++) await sleep(200);
  const bv = (await api(h, `/api/bounties/${bounty}`)).json;
  check("the bounty shows its statement: a standard slot of the bytes, from the descriptor", bv.statement?.data?.slot === "P3" && bv.statement.subject === "bytecode" && bv.program_id === prog && bv.build_hash === code.sha256, JSON.stringify(bv.statement));
  const r0 = await up(bounty, 0, e0);
  check("an export from a wallet nobody invited is stored with a receipt and does not wait", r0.status === 200 && r0.json.receipt.archive_sha256 === H(e0) && !r0.json.waiting && (await sub(bounty, 0)).status === "revealed" && (await sub(bounty, 0)).export.size === e0.length, JSON.stringify(r0.json));
  check("its job goes to the signer, never to the build host, and carries the descriptor", (await A.jobs("build", 20)).length === 0 && (await take()).some((j) => j.type === "check" && j.bounty === bounty && j.index === 0 && j.archive_sha256 === H(e0) && j.descriptor?.slot === "P3" && j.upload_receipt));
  check("what is not gzip is refused", (await up(bounty, 5, Buffer.from("not gzip"))).status === 400);
  check("an export over the size limit is refused", (await up(bounty, 4, big)).status === 413);
  const r1 = await up(bounty, 1, e1), r2 = await up(bounty, 2, e2);
  check("a wallet has at most two exports waiting: its third is told to wait", r1.status === 200 && r2.status === 429 && /2 exports of this wallet are waiting/.test(r2.json.error), `${r1.status} ${r2.status} ${r2.json?.error}`);
  const r3 = await up(bounty, 3, e3);
  check("another wallet's export is taken", r3.status === 200);
  // the global bound (three here): a fourth waiting export, from a third wallet, is told to come back
  const e4 = exp("four"), b2 = addr("bounty-data-2"); mk(b2, D({ slot: "P1" }), prog, 2);
  commit(b2, 0, w3, e4);
  for (let i = 0; i < 50 && !(await api(h, `/api/bounties/${b2}`)).json?.statement; i++) await sleep(200);
  const r4 = await up(b2, 0, e4, "203.0.113.50");
  check("at most DATA_QUEUE_MAX exports wait in all", r4.status === 503 && /queue is full/.test(r4.json.error), `${r4.status} ${r4.json?.error}`);

  // ---- the signer's records ----
  const jobs = (await take()).filter((j) => j.type === "check" && j.bounty === bounty);
  const jobOf = (i) => jobs.find((j) => j.index === i);
  const ADAPTER = "ad".repeat(32), text = Buffer.from("Demo.adapter\n\ndef Demo.adapter : FarmSafety.Adapter :=\n  FarmSafety.Adapter.mk 1\n"), log = Buffer.from("## bind (rc 0)\n## leanchecker\nLean default kernel accepts the solution\n");
  const fields = (index, upload, result, o = {}) => (Object.fromEntries(CHECK_KEYS_STD.filter((k) => k !== "prev").map((k) => [k, ({ v: 1, kind: "check", cluster: "devnet", market: h.market, config: h.config, bounty, index,
    commitment: M.hex(M.commitment(bounty, payees[index], H(upload))), payee: payees[index], archive_sha256: H(upload), statement_hash: hash, env_hash: DATA_ENV_HASH, build_hash: code.sha256, result, reason: result === "accepted" ? "" : "bind: an axiom other than propext, Classical.choice and Quot.sound: sorryAx",
    tools: { bind: result === "accepted" ? "accept" : "reject", leanchecker: result === "accepted" ? "accept" : "", nanoda: result === "accepted" ? "accept" : "" }, standard: STD, slot: result === "accepted" ? "P3" : "", level: result === "accepted" ? "bytecode" : "",
    adapter: result === "accepted" ? ADAPTER : "", adapter_text_sha256: result === "accepted" ? H(text) : "", export_sha256: H("normal form"), log_sha256: H(log), started: T, finished: T + 60, checker_commit: "c0ffee1", ...o })[k]])));
  const rec = (...a) => h.ck.signRec(fields(...a));
  check("the signer stores the log and the adapter's rendering by hash; only with the checker's token", (await A.putFile("log", log)) === H(log) && (await A.putFile("adapter", text)) === H(text)
    && (await api(h, "/internal/files?kind=adapter", { method: "POST", body: text })).status === 404 && (await api(h, "/internal/files?kind=other", { method: "POST", headers: auth, body: text })).status === 400);
  // index 0 refused, index 1 accepted
  await postRec(jobOf(0).id, rec(0, e0, "rejected"));
  await postRec(jobOf(1).id, rec(1, e1, "accepted"));
  const v0 = await sub(bounty, 0), v1 = await sub(bounty, 1);
  check("a refused export shows its reason; an accepted one its slot and adapter", v0.status === "rejected" && /sorryAx/.test(v0.verdict.reason) && v1.status === "accepted" && v1.verdict.slot === "P3" && v1.verdict.adapter === ADAPTER && v1.verdict.adapter_text_sha256 === H(text), JSON.stringify([v0, v1]).slice(0, 500));
  // ---- a record replayed: for another job, another bounty, another cluster, another upload ----
  {
    const post = (jobId, obj) => api(h, `/internal/jobs/${jobId}/result`, { method: "POST", headers: { ...auth, "Content-Type": "application/json" }, body: JSON.stringify(obj) });
    const again = JSON.parse((await api(h, `/api/bounties/${bounty}`)).json.verdicts.find((v) => v.index === 1).record), sig = (await api(h, `/api/bounties/${bounty}`)).json.verdicts.find((v) => v.index === 1).signature;
    const j3 = jobOf(3);
    const r1 = await post(j3.id, { record: again, signature: sig, checker: h.ck.key.publicKey });
    const count = async () => (await api(h, "/api/verdicts?limit=1")).json.total;
    const n0 = await count();
    // (a record already stored is answered as a duplicate and changes nothing: index 3 stays unresolved)
    check("replay: the accepted record of one submission sent as the result of another's job stores nothing and resolves nothing", (r1.status === 200 ? r1.json.duplicate === true : r1.status === 400) && (await sub(bounty, 3)).status !== "accepted" && (await count()) === n0, `${r1.status} ${r1.text}`);
    // forged variants need the checker's key: a record signed by the checker for another bounty, cluster or upload is refused for this job
    const variant = async (o) => { const f = fields(3, e3, "accepted", o); const text = JSON.stringify({ ...f, prev: (await api(h, "/api/verdicts?limit=1")).json.last }); const hh = createHash("sha256").update(text).digest(); const { signedBytes } = await import("../chain.mjs"); return post(j3.id, { record: JSON.parse(text), signature: h.ck.key.sign(signedBytes(hh)).toString("hex"), checker: h.ck.key.publicKey }); };
    const vs = [await variant({ bounty: bountyX }), await variant({ cluster: "mainnet-beta" }), await variant({ index: 1 }), await variant({ archive_sha256: H(e1) }), await variant({ market: addr("another-market") }), await variant({ config: addr("another-config") })];
    check("replay: a record the checker signed about another bounty, cluster, index, upload, market or config is not taken for this job", vs.every((r) => r.status === 400) && (await count()) === n0, vs.map((r) => `${r.status} ${r.json?.error}`).join(" | "));
  }
  check("the adapter's rendering and the log are served by hash, as text", (await api(h, `/api/adapters/${H(text)}`)).text === text.toString() && (await api(h, `/api/logs/${H(log)}`)).text === log.toString() && (await api(h, `/api/adapters/${H(log)}`)).status === 404);
  check("a refused export's bytes are not kept; an accepted one's are", (await api(h, `/internal/files/${H(e0)}`, { headers: auth })).status === 404 && (await api(h, `/internal/files/${H(e1)}`, { headers: auth })).status === 200);
  // the wait after a refusal: w1's export for index 2 (still inside the reveal window) is refused until it is over
  const again = await up(bounty, 2, e2);
  check("after a refusal a wallet's next export waits (DATA_BACKOFF, doubling)", again.status === 429 && /was refused: its next one is taken after/.test(again.json.error), `${again.status} ${again.json?.error}`);
  await sleep(3500);
  check("… and is taken once the wait is over", (await up(bounty, 2, e2)).status === 200);

  // ---- the directory ----
  const row = async (p) => (await api(h, `/api/programs/${p}?cluster=devnet`)).json.program;
  const pr = await row(prog), prop = pr.properties.find((x) => x.statement_hash === hash);
  check("the directory: a slot proven of the bytes on chain, with the adapter the accepted export was bound to", prop?.slot === "P3" && prop.subject === "bytecode" && prop.build === "match" && prop.counts === true && prop.adapter === ADAPTER
    && prop.adapter_text === H(text) && prop.data === true && prop.adapter_fixed === false && pr.slots.P3?.level === "bytecode" && pr.build_match === "match", JSON.stringify(prop ?? pr).slice(0, 600));
  // hostile: the same statement's bounty posted under another program's address shows nothing there
  mk(bountyX, D(), other, 1);
  const eX = exp("x"), payeeX = commit(bountyX, 0, w2, eX);
  for (let i = 0; i < 50 && !(await api(h, `/api/bounties/${bountyX}`)).json?.statement; i++) await sleep(200);
  await sleep(3200); // (w2 has no refusal; this is the per-address upload pace only)
  const rx = await up(bountyX, 0, eX, "203.0.113.60");
  const jx = (await take()).find((j) => j.bounty === bountyX);
  if (jx) await postRec(jx.id, h.ck.signRec(fields(1, e1, "accepted", { bounty: bountyX, index: 0, commitment: M.hex(M.commitment(bountyX, payeeX, H(eX))), payee: payeeX, archive_sha256: H(eX) })));
  const orow = await row(other);
  check("hostile: a bounty that names another program than its statement does: no property on that program's row", rx.status === 200 && !!jx && orow.properties.length === 0 && orow.tier === "listed", JSON.stringify(orow.properties).slice(0, 300));
  // a restart keeps all of it
  h.child.kill(); await sleep(300);
  const h2 = await boot({ port: 18471, world: h, dataDir: h.data, env: BENV });
  try {
    const p2 = (await api(h2, `/api/programs/${prog}?cluster=devnet`)).json.program, s2 = (await api(h2, `/api/bounties/${bounty}`)).json.submission_list;
    check("restart: the statement, the uploads, the records and the row come back from the volume", (await api(h2, `/api/statements/${hash}`)).json.data?.slot === "P3" && s2[0].status === "rejected" && s2[1].status === "accepted" && ["revealed", "checking"].includes(s2[2].status)
      && p2.slots.P3?.level === "bytecode" && (await api(h2, `/api/adapters/${H(text)}`)).status === 200, JSON.stringify(s2.map((x) => x.status)));
    // ---- the program is upgradeable, and is swapped after the proof was checked ----
    check("before the swap: proven, upgradeable (never above the third tier), the slot counted", p2.tier === "proven_upgradeable" && p2.facts.frozen === "upgradeable" && p2.properties.find((x) => x.statement_hash === hash).counts === true);
    setProgram(h.w, prog, { so: Buffer.concat([so, Buffer.from(" with a drain")]), authority: addr("data-upgrade-authority"), slot: 300_700_000 });
    let p3 = null;
    for (let i = 0; i < 80; i++) { p3 = (await api(h2, `/api/programs/${prog}?cluster=devnet`)).json.program; if (p3.facts.last_deploy_slot === 300_700_000) break; await sleep(200); }
    const pr3 = p3.properties.find((x) => x.statement_hash === hash);
    check("swapped after checking: at the next reading the code is other code, the slot is stale and counts for nothing, the row is listed, unproven", p3.facts.last_deploy_slot === 300_700_000 && p3.facts.code_sha256 !== code.sha256 && pr3.build === "stale" && pr3.counts === false
      && p3.slots.P3 === null && p3.tier === "listed" && p3.build_match === "stale", JSON.stringify({ tier: p3.tier, build: pr3.build, slot: p3.slots.P3, bm: p3.build_match }));
    // and a new statement about the swapped code is another statement (another hash), with no proof
    const d3 = D({ code_sha256: p3.facts.code_sha256, code_length: p3.facts.code_length });
    check("the swapped code needs a statement of its own: another hash, nothing proven", descriptorHash(d3) !== hash);
  } finally { h2.stop(); }
} finally { h.stop(); }
void PREFLIGHT_KEYS; void archiveOf;
console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
