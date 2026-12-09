// The app/backend tests (DESIGN.md §7.5): market.js and pkg.js against the design's formats, the indexer against
// the fixture chain, uploads and their commitment checks and limits, the checker's API, the relay's whitelist, crash
// requests, a restart from the volume, the cranks, and the watchdog. Everything local: a fake RPC node on loopback,
// the backend as a child process on a port above 18000.   node server/test/run.mjs
import { execFileSync, spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, mkdirSync, writeFileSync } from "node:fs";
import net from "node:net";
import path from "node:path";
import { tmpdir } from "node:os";
import { gunzipSync, gzipSync } from "node:zlib";
import { fileURLToPath } from "node:url";
import * as M from "../../web/src/market.js";
import { encodeBounty, encodeConfig, encodeTreasury } from "./encode.mjs";
import { readTar, checkPackage, checkArchive } from "../../web/src/pkg.js";
import { buildTransaction, checkRecord, signedBytes, verify58, sha256 } from "../chain.mjs";
import { dueReleases, buybackPlan } from "../crank.mjs";
import { boot, seed, api, gz, auth } from "./harness.mjs";
import { addr, keyOf, addTx, submitLogs, archiveOf, buildWorld, checker } from "./world.mjs";
import { tar, pkgTar, toyStatement } from "./tar.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const scratch = mkdtempSync(path.join(process.env.SCRATCH || tmpdir(), "lpm-test-"));
let failed = 0, passed = 0;
const check = (what, ok, detail = "") => { if (ok) passed++; else failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${!ok && detail ? `  (${detail})` : ""}`); };
const throws = (f) => { try { f(); return null; } catch (e) { return e.message; } };
const throwsAsync = async (f) => { try { await f(); return null; } catch (e) { return e.message; } };
const H = (b) => createHash("sha256").update(b).digest("hex");
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

// ------------------------------------------------------------------ market.js: the frozen formats (§2.3, §2.4)
{
  const k = (n) => addr(n), h = H("x");
  const lens = [M.initConfig({ market: k("p"), admin: k("a"), config: k("c"), checker: k("k"), feeVault: k("f"), leanMint: k("m"), delay: 1, grace: 2 }),
    M.setConfig({ market: k("p"), admin: k("a"), config: k("c"), newAdmin: k("n"), checker: k("k"), feeVault: k("f"), delay: 1, grace: 2 }),
    M.post({ market: k("p"), kind: 0, sponsor: k("s"), bounty: k("b"), config: k("c"), expiry: 5, programId: null, buildHash: null, statementHash: h, envHash: h }),
    M.submit({ market: k("p"), prover: k("s"), bounty: k("b"), payee: k("y"), commitment: h }),
    M.award({ market: k("p"), checker: k("k"), config: k("c"), bounty: k("b"), payee: k("y"), index: 7, commitment: h, verdictHash: h }),
    M.veto({ market: k("p"), admin: k("a"), config: k("c"), bounty: k("b") }),
    M.release(k("p"), k("b"), { kind: 0, winner: k("w"), feeVault: k("f"), sponsor: k("s") }),
    M.refund(k("p"), k("b"), { kind: 0, sponsor: k("s") })].map((x) => [x.data[0], x.data.length, x.keys.length]);
  check("instruction tags, data lengths and account counts (§2.4)", JSON.stringify(lens) === JSON.stringify([[0, 17, 5], [1, 17, 5], [2, 139, 3], [3, 33, 3], [4, 69, 4], [5, 1, 3], [6, 1, 4], [7, 1, 2]]), JSON.stringify(lens));
  const lp = M.post({ market: k("p"), kind: 1, sponsor: k("s"), bounty: k("b"), config: k("c"), refundTo: k("r"), vault: k("v"), vaultAuth: k("va"), bump: 250, expiry: 99, programId: k("prog"), buildHash: h, statementHash: h, envHash: H("e") });
  const d = M.decodeIx(lp.data, lp.keys.map((x) => x.pubkey));
  check("Post ($LEAN) encodes and decodes: 7 accounts, vault_auth writable, the four hashes", lp.keys.length === 7 && lp.keys[5].isWritable && d.kind === 1 && d.bump === 250 && d.expiry === 99 && d.programId === k("prog") && d.buildHash === h && d.envHash === H("e") && d.accounts.vault === k("v"));
  const aw = M.decodeIx(M.award({ market: k("p"), checker: k("k"), config: k("c"), bounty: k("b"), payee: k("y"), index: 7, commitment: h, verdictHash: H("v") }).data, [k("k"), k("c"), k("b"), k("y")]);
  check("Award data: index u32 at 1, commitment at 5, verdict hash at 37", aw.index === 7 && aw.commitment === h && aw.verdictHash === H("v"));
  const bytes = encodeBounty({ state: 2, kind: 1, vaultBump: 3, submissions: 9, config: k("c"), sponsor: k("s"), refundTo: k("r"), vault: k("v"), base: 4_008_960, expiry: 1000, grace: 20, delay: 30,
    programId: k("prog"), buildHash: h, statementHash: H("s"), envHash: H("e"), winner: k("w"), commitment: H("c"), verdictHash: H("v"), awardTime: 77, awardIndex: 4 });
  const b = M.decodeBounty(bytes, k("b"));
  check("bounty layout: 448 bytes, magic u64 0x3159544e424d504c, fields at the design's offsets", bytes.length === 448 && Buffer.from(bytes).readBigUInt64LE(0) === 0x3159544e424d504cn && bytes[8] === 2 && Buffer.from(bytes).readUInt32LE(12) === 9
    && H(Buffer.from(bytes.subarray(272, 304))) === H(Buffer.from(H("s"), "hex")) && Buffer.from(bytes).readBigUInt64LE(432) === 77n && Buffer.from(bytes).readUInt32LE(440) === 4);
  check("bounty decodes back", b.state === 2 && b.kind === 1 && b.vaultBump === 3 && b.vault === k("v") && b.feeVault === null && b.base === 4_008_960n && b.statementHash === H("s") && b.winner === k("w") && b.awardIndex === 4);
  const cfg = encodeConfig({ admin: k("a"), checker: k("k"), feeVault: k("f"), leanMint: k("m"), delay: 60, grace: 3600 });
  check("config layout: 200 bytes, magic u64 0x31464e4f434d504c", cfg.length === 200 && Buffer.from(cfg).readBigUInt64LE(0) === 0x31464e4f434d504cn && M.decodeConfig(cfg).checker === k("k") && M.decodeConfig(cfg).grace === 3600);
  check("rent: bounty 4,008,960, config 2,282,880, treasury 3,229,440", M.BOUNTY_RENT === 4_008_960 && M.rent(448) === 4_008_960n && M.rent(200) === 2_282_880n && M.rent(336) === 3_229_440n);
  const pend = encodeConfig({ admin: k("a"), checker: k("k"), feeVault: k("f"), leanMint: k("m"), delay: 60, grace: 3600, nextChecker: k("k2"), nextFrom: 1000 });
  check("checkerAt: a pending checker takes over at next_from", M.checkerAt(M.decodeConfig(pend), 999) === k("k") && M.checkerAt(M.decodeConfig(pend), 1000) === k("k2"));
  const arch = Buffer.from("archive bytes"), c = M.hex(M.commitment(k("b"), k("y"), H(arch)));
  const want = createHash("sha256").update(Buffer.concat([Buffer.from("lpm-commit-v1"), Buffer.from(M.b58decode(k("b"))), Buffer.from(M.b58decode(k("y"))), createHash("sha256").update(arch).digest()])).digest("hex");
  check("commitment = sha256(\"lpm-commit-v1\" ‖ bounty ‖ payee ‖ sha256(archive)) (13 + 96 bytes)", c === want);
  check("Submit's sol_log_64 read back", JSON.stringify(M.submitIndices(["Program log: 0x4c504d53, 0x0, 0x0, 0x0, 0x0", "Program log: hi", "Program log: 0x4c504d53, 0x2a, 0x0, 0x0, 0x0"])) === "[0,42]");
  const fees = [0n, 1n, 19n, 20n, 21n, 1_000_000_000n, 2n ** 63n].map((a) => { const s = M.solPayout(a, { base: 0n }); return s.fee + s.winner === a && s.fee === a / 20n; });
  check("fee split ⌊a/20⌋ conserves 0, 1, 19, 20, 21, 1 SOL, 2^63", fees.every(Boolean));
  const pda = M.createProgramAddress([Buffer.from("vlt1"), M.key(k("b")), [254]], k("p"));
  const pdaWant = M.b58encode(createHash("sha256").update(Buffer.concat([Buffer.from("vlt1"), Buffer.from(M.b58decode(k("b"))), Buffer.from([254]), Buffer.from(M.b58decode(k("p"))), Buffer.from("ProgramDerivedAddress")])).digest());
  check("vault_auth = create_program_address([\"vlt1\", bounty, bump], market)", pda === pdaWant);
}

// ------------------------------------------------------------------ pkg.js: the file rules and the statement hash (§3.2)
{
  const dir = path.join(scratch, "pkg");
  mkdirSync(path.join(dir, "Bounty"), { recursive: true });
  for (const [p, t] of Object.entries({ ...toyStatement(), "Bounty/Model.lean": "namespace Bounty.Model\nend Bounty.Model\n", "program.so": "\x7fELF..." })) writeFileSync(path.join(dir, p), t);
  const shell = execFileSync("bash", ["-c", `(cd ${dir} && find . -type f | sed 's|^\\./||' | LC_ALL=C sort | xargs -d '\\n' sha256sum) | sha256sum`]).toString().split(" ")[0];
  execFileSync("tar", ["czf", path.join(scratch, "pkg.tar.gz"), "-C", dir, "."]);
  const p = await checkPackage(readTar(gunzipSync(execFileSync("cat", [path.join(scratch, "pkg.tar.gz")]))));
  check("statement_hash equals the design's shell pipeline (a package made by GNU tar, ./ paths and folders)", p.statementHash === shell, `${p.statementHash} vs ${shell}`);
  const bad = async (files, extra = []) => throwsAsync(async () => checkPackage(readTar(gunzipSync(tar([...Object.entries(files).map(([path, data]) => ({ path, data })), ...extra])))));
  check("package: a symlink is refused", !!(await bad(toyStatement(), [{ path: "Bounty/x.lean", type: "2", link: "/etc/passwd" }])));
  check("package: Solution.lean is refused", !!(await bad({ ...toyStatement(), "Solution.lean": "x" })));
  check("package: lakefile.toml and lean-toolchain are refused", !!(await bad({ ...toyStatement(), "lakefile.toml": "x" })) && !!(await bad({ ...toyStatement(), "lean-toolchain": "x" })));
  check("package: ../ is refused", !!(await bad({ ...toyStatement(), "Bounty/../../x.lean": "x" })));
  check("package: README.md missing is refused", !!(await bad({ "Bounty.lean": toyStatement()["Bounty.lean"], "bounty.json": toyStatement()["bounty.json"] })));
  check("package: bounty.json with an unknown key or a bad cluster is refused", !!(await bad({ ...toyStatement(), "bounty.json": '{"version":1,"env":"e","cluster":"devnet","program":null,"verify":null,"campaign":null,"x":1}' }))
    && !!(await bad({ ...toyStatement(), "bounty.json": '{"version":1,"env":"e","cluster":"testnet","program":null,"verify":null,"campaign":null}' })));
  check("package: no def Bounty.Target : Prop is refused", !!(await bad({ ...toyStatement(), "Bounty.lean": "def X : Prop := True" })));
  const arch = (entries) => throws(() => checkArchive(readTar(gunzipSync(tar(entries)))));
  check("archive: Solution.lean and Solution/A/B.lean pass, with their folders", arch([{ path: "Solution/", type: "5" }, { path: "Solution.lean", data: "x" }, { path: "Solution/A/B.lean", data: "y" }]) === null);
  check("archive: ./Solution.lean (tar -C dir .) passes", arch([{ path: "./Solution.lean", data: "x" }]) === null);
  check("archive: an .olean, a lakefile, Solution/../x.lean, a look-alike name (Cyrillic о) are refused",
    !!arch([{ path: "Solution.lean" }, { path: "Solution/X.olean" }]) && !!arch([{ path: "Solution.lean" }, { path: "lakefile.lean" }])
    && !!arch([{ path: "Solution.lean" }, { path: "Solution/../x.lean" }]) && !!arch([{ path: "Solutiоn.lean" }]));
  check("archive: a symlink and a hard link are refused", !!arch([{ path: "Solution.lean", type: "2", link: "/etc/passwd" }]) && !!arch([{ path: "Solution.lean" }, { path: "Solution/B.lean", type: "1", link: "Solution.lean" }]));
  check("archive: no Solution.lean is refused", !!arch([{ path: "Solution/A.lean", data: "x" }]));
  check("archive: 501 files are refused", !!arch(Array.from({ length: 501 }, (_, i) => ({ path: `Solution/F${i}.lean`, data: "x" }))));
  check("archive: over 50 MB unpacked is refused", !!throws(() => readTar(gunzipSync(tar([{ path: "Solution.lean", data: Buffer.alloc(51 << 20) }])), { max: 50 << 20 })));
}

// ------------------------------------------------------------------ the backend on the fixture chain
const h = await boot({ port: 18400 });
try {
  await seed(h);
  const list = (await api(h, "/api/bounties")).json.bounties, by = Object.fromEntries(list.map((b) => [b.address, b]));
  check("indexer: five bounties, open, awarded and closed", list.length === 5 && by[h.B.counter].state === "open" && by[h.B.amm].state === "awarded" && by[h.B.deposit].state === "closed" && by[h.B.deposit].closed.how === "released");
  check("indexer: live reward (SOL escrow above base, with the top-up; $LEAN vault balance)", by[h.B.counter].reward === "3000000000" && by[h.B.vault].reward === "250000000000" && by[h.B.amm].reward === "10000000000");
  check("indexer: a closed bounty from the program's own transactions (reward, how)", by[h.B.deposit].reward === "1000000000" && by[h.B.deposit].submissions === 1);
  check("indexer: listing minimum (0.02 SOL is not listed)", by[h.B.zero].listed === false && by[h.B.counter].listed === true);
  check("indexer: statement kind labels (bytecode for a pinned build, model otherwise)", by[h.B.counter].statement.subject === "bytecode" && by[h.B.vault].statement.subject === "model" && by[h.B.zero].statement.flags.includes("TRIVIAL"));
  const d = (await api(h, `/api/bounties/${h.B.counter}`)).json;
  check("detail: submissions with index, payee, commitment and status (lapsed, rejected, committed)", JSON.stringify(d.submission_list.map((s) => [s.index, s.status])) === '[[0,"lapsed"],[1,"rejected"],[2,"committed"]]'
    && d.submission_list[2].payee === h.subs["counter:2"].payee && d.submission_list[2].commitment === h.subs["counter:2"].commitment);
  check("detail: timeline and top-ups (the funding and a third party's)", d.events.map((e) => e.name).join() === "Post,Submit,Submit,Submit" && d.topups.length === 2 && d.topups[1].from === addr("fan"));
  check("detail: preflight record with the kernel's print", d.preflight?.record.includes("kernel_print") && d.preflight.signed === true);
  const amm = (await api(h, `/api/bounties/${h.B.amm}`)).json;
  check("detail: the awarded submission is \"awarded\", its verdict accepted", amm.submission_list[0].status === "awarded" && amm.submission_list[0].verdict.result === "accepted" && amm.submission_list[1].status === "rejected");
  const dep = (await api(h, `/api/bounties/${h.B.deposit}`)).json;
  check("detail: a released bounty's winner is \"paid\"", dep.submission_list[0].status === "paid");
  const t = (await api(h, "/api/treasury")).json;
  check("treasury: fees above base, two buybacks with what they received, the funded bounty", t.fees === "170000000" && t.buybacks.length === 2 && t.buybacks[0].received === "59000000000" && t.funded.length === 1 && t.bounties.length === 1);
  const cfg = (await api(h, "/api/config")).json;
  check("config: checker key, reveal window, environment with its env_hash", cfg.checker === h.ck.key.publicKey && cfg.reveal_window === 7200 && cfg.environments[0].env_hash?.length === 64);
  const mine = (await api(h, `/api/bounties?wallet=${addr("prover-a")}`)).json.bounties;
  check("my claims: a prover's bounties with its submissions", mine.length === 2 && mine.every((b) => b.mine.claims.length === 1));

  // statements
  const st = await api(h, "/api/statements", gz(h.pk.commutes.gz));
  check("statement upload: 200 with the statement hash", st.status === 200 && st.json.statement_hash === h.pk.commutes.statementHash);
  const again = await api(h, "/api/statements", gz(h.pk.commutes.gz));
  check("statement upload again: the same job", again.json.job === st.json.job);
  const jobs = (await api(h, "/internal/jobs?role=sign&limit=20", { headers: auth })).json.jobs;
  const pj = jobs.find((j) => j.id === st.json.job);
  check("preflight job queued for the signer, with the package file", pj?.type === "preflight" && pj.statement_file && (await fetch(`${h.base}/internal/files/${pj.statement_file}`, { headers: auth }).then((r) => r.arrayBuffer())).byteLength === h.pk.commutes.gz.length);
  const sv = (await api(h, `/api/statements/${h.pk.commutes.statementHash}`)).json;
  check("statement view: files with sources, job state", sv.files.find((f) => f.path === "Bounty.lean").text.includes("Bounty") && sv.job_state === "taken" && sv.preflight === null);
  const pkgDl = await fetch(`${h.base}/api/statements/${h.pk.counter.statementHash}/package`).then((r) => r.arrayBuffer());
  check("the package of a statement is downloadable (for checker/local-check.sh)", Buffer.from(pkgDl).equals(h.pk.counter.gz));
  const bads = [await api(h, "/api/statements", gz(pkgTar({ ...toyStatement(), "Solution.lean": "x" }))), await api(h, "/api/statements", gz(Buffer.from("not gzip at all, really"))),
    await api(h, "/api/statements", { method: "POST", headers: { "Content-Type": "text/plain" }, body: "x" }),
    await api(h, "/api/statements", gz(pkgTar({ ...toyStatement(), "bounty.json": '{"version":1,"env":"nope","cluster":"devnet","program":null,"verify":null,"campaign":null}' })))];
  check("statement refusals: rules (400), not gzip (400), wrong type (415), unknown environment (400)", JSON.stringify(bads.map((r) => r.status)) === "[400,400,415,400]" && /Solution/.test(bads[0].json.error) && /environment/.test(bads[3].json.error));
  check("statement over 5 MB: 413 before reading", (await api(h, "/api/statements", { method: "POST", headers: { "Content-Type": "application/gzip", "Content-Length": String(6 << 20) }, body: Buffer.alloc(6 << 20) })).status === 413);

  // archives
  const s2 = h.subs["counter:2"];
  const wrong = await api(h, `/api/submissions/${s2.bounty}/2/archive`, gz(archiveOf("someone else")));
  check("archive upload: a different archive than committed is refused", wrong.status === 400 && /commitment/.test(wrong.json.error));
  const ok = await api(h, `/api/submissions/${s2.bounty}/2/archive`, gz(s2.archive));
  const rc = ok.json, rcHash = sha256(Buffer.from(JSON.stringify(rc.receipt)));
  check("archive upload: accepted, with a receipt signed by the backend's key", ok.status === 200 && rc.receipt.archive_sha256 === H(s2.archive) && rc.signer === cfg.receipt_key && verify58(rc.signer, signedBytes(rcHash, "receipt"), M.b58decode(rc.signature)));
  const dup = await api(h, `/api/submissions/${s2.bounty}/2/archive`, gz(s2.archive));
  check("archive upload again: the same receipt", dup.status === 200 && dup.json.signature === rc.signature);
  check("archive upload after another: 409", (await api(h, `/api/submissions/${s2.bounty}/2/archive`, gz(archiveOf("x")))).status === 409);
  check("archive for an index not on chain: 404", (await api(h, `/api/submissions/${s2.bounty}/99/archive`, gz(s2.archive))).status === 404);
  const s0 = h.subs["counter:0"];
  check("archive past the reveal window: 410", (await api(h, `/api/submissions/${s0.bounty}/0/archive`, gz(s0.archive))).status === 410);
  check("the revealed submission shows as revealed", (await api(h, `/api/bounties/${s2.bounty}`)).json.submission_list[2].status === "revealed");
  // a Submit sent just now (the indexer has not passed yet): found on upload
  const fresh = archiveOf("fresh"), payee = addr("payee-fresh");
  const commitment = M.hex(M.commitment(h.B.counter, payee, H(fresh)));
  addTx(h.w, { ixs: [M.submit({ market: h.market, prover: addr("prover-f"), bounty: h.B.counter, payee, commitment })], payer: addr("prover-f"), time: Math.floor(Date.now() / 1000), logs: submitLogs(h.market, 3) });
  check("archive for a Submit made a moment ago: found and accepted", (await api(h, `/api/submissions/${h.B.counter}/3/archive`, gz(fresh))).status === 200);
  const badArch = tar([{ path: "Solution.lean", data: "x" }, { path: "evil.sh", data: "rm -rf /" }]);
  addTx(h.w, { ixs: [M.submit({ market: h.market, prover: addr("prover-g"), bounty: h.B.counter, payee, commitment: M.hex(M.commitment(h.B.counter, payee, H(badArch))) })], payer: addr("prover-g"), time: Math.floor(Date.now() / 1000), logs: submitLogs(h.market, 4) });
  const br = await api(h, `/api/submissions/${h.B.counter}/4/archive`, gz(badArch));
  check("archive matching its commitment but breaking the file rules: 400 with the reason", br.status === 400 && /evil\.sh/.test(br.json.error));
  const buildJobs = (await api(h, "/internal/jobs?role=build&limit=20", { headers: auth })).json.jobs;
  const job2 = buildJobs.find((j) => j.archive_sha256 === H(s2.archive));
  check("build job for the upload, with the backend's receipt", job2?.type === "check" && job2.upload_receipt?.receipt.uploaded > 0 && job2.statement_file);

  // upload limits: one upload at a time from an address; attempts counted before the body
  const slow = net.connect(h.port, "127.0.0.1");
  await new Promise((r) => slow.on("connect", r));
  slow.write(`POST /api/submissions/${s2.bounty}/2/archive HTTP/1.1\r\nHost: x\r\nX-Real-IP: 10.0.0.8\r\nContent-Type: application/gzip\r\nContent-Length: 100000\r\n\r\nabc`);
  await sleep(200);
  check("a second upload while one is in progress from the same address: 503", (await api(h, `/api/submissions/${s2.bounty}/2/archive`, { ...gz(s2.archive), headers: { "Content-Type": "application/gzip", "X-Real-IP": "10.0.0.8" } })).status === 503);
  check("an upload from another address meanwhile: served", (await api(h, `/api/submissions/${s2.bounty}/2/archive`, { ...gz(s2.archive), headers: { "Content-Type": "application/gzip", "X-Real-IP": "10.0.0.7" } })).status === 200);
  slow.destroy();
  await sleep(200);
  let last = 0;
  for (let i = 0; i < 40 && last !== 429; i++) last = (await api(h, `/api/submissions/${s2.bounty}/98/archive`, { ...gz(Buffer.from("x")), headers: { "Content-Type": "application/gzip", "X-Real-IP": "10.0.0.9" } })).status;
  check("attempts past the cap from one address: 429", last === 429);

  // the checker's API
  check("internal API without the token, or with a wrong one: 404", (await api(h, "/internal/jobs?role=build")).status === 404 && (await api(h, "/internal/jobs?role=build", { headers: { Authorization: "Bearer nope" } })).status === 404);
  check("internal API: role must be build or sign", (await api(h, "/internal/jobs?role=x", { headers: auth })).status === 400);
  const rec = (await api(h, "/api/verdicts?limit=500")).json;
  check("verdicts: ten records, each signed, chained", rec.records.length === 10 && rec.records.every((r) => r.signed) && rec.records.every((r, i) => i === 0 || JSON.parse(r.record).prev === rec.records[i - 1].hash));
  check("verdicts after a hash, and by bounty", (await api(h, `/api/verdicts?after=${rec.records[7].hash}`)).json.records.length === 2 && (await api(h, `/api/verdicts?bounty=${h.B.amm}`)).json.records.length === 2);
  const one = (await api(h, `/api/verdicts/${rec.records[6].hash}`)).json;
  check("one verdict by its hash; it hashes to that and the checker signed it", checkRecord(one.record, one.signature, h.ck.key.publicKey).signed && checkRecord(one.record, one.signature, h.ck.key.publicKey).hash === one.hash);
  const logHash = JSON.parse(one.record).log_sha256;
  check("its build log is published", (await api(h, `/api/logs/${logHash}`)).text.includes("lake build"));
  check("an archive is published once its bounty closes, not before", (await api(h, `/api/archives/${H(h.subs["deposit:0"].archive)}`)).status === 200 && (await api(h, `/api/archives/${H(h.subs["counter:1"].archive)}`)).status === 403);
  check("a file that is not a log is not served as one", (await api(h, `/api/logs/${H(s2.archive)}`)).status === 404);
  check("internal files by hash", (await api(h, `/internal/files/${H(s2.archive)}`, { headers: auth })).status === 200);
  // the counter:2 job: the build host's export, then the signer's result (forged, out of chain, wrong bounty, then right)
  const exp = await api(h, `/internal/jobs/${job2.id}/export`, { method: "POST", headers: { ...auth, "Content-Type": "application/octet-stream", "X-Exit-Code": "0", "X-Log-Length": "9" }, body: Buffer.from("build ok\nEXPORT-NDJSON") });
  check("export posted as a stream (log, then export): hashes kept", exp.status === 200 && exp.json.export_sha256 === H("EXPORT-NDJSON") && exp.json.log_sha256 === H("build ok\n"));
  check("the job moves to the signer", (await api(h, `/api/bounties/${s2.bounty}`)).json.submission_list[2].status === "built");
  const signJob = (await api(h, "/internal/jobs?role=sign&limit=20", { headers: auth })).json.jobs.find((j) => j.id === job2.id);
  check("the signer gets it with the export, log and exit code", signJob?.export_sha256 === H("EXPORT-NDJSON") && signJob.exit_code === 0);
  const fields = { market: h.market, config: h.config, bounty: s2.bounty, index: 2, commitment: s2.commitment, payee: s2.payee, archive: H(s2.archive), statementHash: h.pk.counter.statementHash,
    envHash: "e".repeat(64), result: "rejected", reason: "compare: wrong type", export: H("EXPORT-NDJSON"), log: H("build ok\n"), t: 1 };
  const post = (body) => api(h, `/internal/jobs/${job2.id}/result`, { method: "POST", headers: { ...auth, "Content-Type": "application/json" }, body: JSON.stringify(body) });
  const forged = checker("not-the-checker");
  const realLast = rec.records.at(-1).hash;
  const f1 = forged.check(fields);
  check("a result signed by another key: 400", (await post({ record: f1.text, signature: f1.signature })).status === 400);
  const outOfChain = checker().check(fields); // prev = 000…0, not the last record
  check("a result that does not chain onto the last record: 409", (await post({ record: outOfChain.text, signature: outOfChain.signature })).status === 409);
  const signAt = (obj) => { const text = JSON.stringify({ ...obj, prev: realLast }); const hh = sha256(Buffer.from(text)); return { text, hash: hh.toString("hex"), signature: h.ck.key.sign(signedBytes(hh)).toString("hex") }; };
  const base = JSON.parse(outOfChain.text); delete base.prev;
  const other = signAt({ ...base, bounty: h.B.amm });
  check("a result about another bounty: 400", (await post({ record: other.text, signature: other.signature })).status === 400);
  const good = signAt(base);
  const gr = await post({ record: JSON.parse(good.text), signature: M.b58encode(Buffer.from(good.signature, "hex")), verdict_hash: good.hash });
  check("the right result (record as an object, base58 signature, as checker/sign.mjs sends it): stored", gr.status === 200 && gr.json.hash === good.hash);
  check("the submission shows the verdict", (await api(h, `/api/bounties/${s2.bounty}`)).json.submission_list[2].status === "rejected");
  check("the job is done: a second result is refused", (await post({ record: good.text, signature: good.signature })).status === 409);
  // a checker change waits out the veto window (config next_checker, next_from): /api/config gives the key in force
  const cfgAcc = h.w.accounts.get(h.config), cfg0 = Buffer.from(cfgAcc.data), cd = M.decodeConfig(cfg0);
  cfgAcc.data = Buffer.from(encodeConfig({ ...cd, nextChecker: forged.key.publicKey, nextFrom: Math.floor(Date.now() / 1000) + 3600 }));
  await sleep(1200);
  const c1 = (await api(h, "/api/config")).json;
  cfgAcc.data = Buffer.from(encodeConfig({ ...cd, nextChecker: forged.key.publicKey, nextFrom: Math.floor(Date.now() / 1000) - 1 }));
  await sleep(1200);
  const c2 = (await api(h, "/api/config")).json;
  check("a pending checker is not in force before next_from, and is after it", c1.checker === h.ck.key.publicKey && c1.next_checker === forged.key.publicKey && c2.checker === forged.key.publicKey);
  cfgAcc.data = cfg0;
  await sleep(1200);

  // the relay
  const rpc = (body) => api(h, "/api/rpc", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body) });
  check("relay: a method not on the list is refused", /not passed on/.test((await rpc({ jsonrpc: "2.0", id: 1, method: "getProgramAccounts", params: [h.market] })).json.error?.message || ""));
  check("relay: more than 100 accounts at once is refused", /at most 100/.test((await rpc({ jsonrpc: "2.0", id: 1, method: "getMultipleAccounts", params: [Array(101).fill(h.config)] })).json.error?.message || ""));
  check("relay: a read is passed on", (await rpc({ jsonrpc: "2.0", id: 1, method: "getAccountInfo", params: [h.config, { encoding: "base64" }] })).json.result?.value?.owner === h.market);
  check("relay: not JSON: 415", (await api(h, "/api/rpc", { method: "POST", headers: { "Content-Type": "text/plain" }, body: "{}" })).status === 415);
  const user = keyOf("user"), bh = addr("blockhash");
  const sendTx = async (ixs, signers = [user]) => {
    const tx = buildTransaction(ixs, user.publicKey, bh, [user, ...signers.filter((x) => x !== user)]);
    return (await rpc({ jsonrpc: "2.0", id: 1, method: "sendTransaction", params: [tx.bytes.toString("base64"), { encoding: "base64" }] })).json;
  };
  const transfer = (to, n) => ({ programId: M.SYSTEM, keys: [{ pubkey: user.publicKey, isSigner: true, isWritable: true }, { pubkey: to, isSigner: false, isWritable: true }], data: Buffer.concat([Buffer.from([2, 0, 0, 0]), Buffer.from(new BigUint64Array([BigInt(n)]).buffer)]) });
  check("relay: a transfer to some address is refused", !!(await sendTx([transfer(addr("anyone"), 5)])).error);
  check("relay: a top-up of an open SOL bounty is sent", !!(await sendTx([transfer(h.B.counter, 5)])).result);
  check("relay: a top-up of a closed bounty is refused", !!(await sendTx([transfer(h.B.deposit, 5)])).error);
  check("relay: a top-up of an awarded bounty is refused", !!(await sendTx([transfer(h.B.amm, 5)])).error);
  const sub = M.submit({ market: h.market, prover: user.publicKey, bounty: h.B.counter, payee: user.publicKey, commitment: "a".repeat(64) });
  check("relay: a Submit is sent", !!(await sendTx([sub])).result);
  check("relay: a Submit next to a transfer elsewhere is refused", !!(await sendTx([sub, transfer(addr("anyone"), 5)])).error);
  check("relay: a Submit next to an unknown program is refused", !!(await sendTx([sub, { programId: addr("evil"), keys: [], data: Buffer.from([1]) }])).error);
  const nb = keyOf("new-bounty"), d52 = Buffer.alloc(52); d52.writeBigUInt64LE(BigInt(M.BOUNTY_RENT), 4); d52.writeBigUInt64LE(448n, 12); d52.set(M.b58decode(h.market), 20);
  const create = { programId: M.SYSTEM, keys: [{ pubkey: user.publicKey, isSigner: true, isWritable: true }, { pubkey: nb.publicKey, isSigner: true, isWritable: true }], data: d52 };
  const postIx = M.post({ market: h.market, kind: 0, sponsor: user.publicKey, bounty: nb.publicKey, config: h.config, expiry: 2e9, statementHash: "b".repeat(64), envHash: "c".repeat(64) });
  check("relay: a Post (create, Post, fund) is sent", !!(await sendTx([create, postIx, transfer(nb.publicKey, 1e8)], [user, nb])).result);
  const d52b = Buffer.from(d52); d52b.set(M.b58decode(addr("evil")), 20);
  check("relay: a Post whose account is created for another owner is refused", !!(await sendTx([{ ...create, data: d52b }, postIx], [user, nb])).error);
  check("relay: what was sent reached the node", h.w.sent.length === 3);

  // requests that must not end the process
  const raw = (text) => new Promise((r) => { const c = net.connect(h.port, "127.0.0.1", () => c.write(text)); let out = ""; c.on("data", (x) => (out += x)); c.on("close", () => r(out)); c.on("error", () => r(out)); setTimeout(() => c.destroy(), 2000); });
  check("GET //[ answers 400", (await raw("GET //[ HTTP/1.1\r\nHost: x\r\n\r\n")).startsWith("HTTP/1.1 400"));
  check("a malformed request line answers 400", (await raw("GARBAGE\r\n\r\n")).startsWith("HTTP/1.1 400"));
  check("GET /?%RAND% is fine", (await api(h, "/?%RAND%")).status === 200);
  check("a body sent half then dropped, a bad gzip, a zip bomb: still serving", await (async () => {
    const c = net.connect(h.port, "127.0.0.1"); await new Promise((r) => c.on("connect", r)); c.write("POST /api/statements HTTP/1.1\r\nHost: x\r\nContent-Type: application/gzip\r\nContent-Length: 4000000\r\n\r\n" + "x".repeat(1000)); await sleep(100); c.destroy();
    await api(h, "/api/statements", gz(Buffer.concat([Buffer.from([0x1f, 0x8b]), Buffer.alloc(100)])));
    const bomb = gzipSync(Buffer.alloc(200 << 20)); const r = await api(h, "/api/statements", { ...gz(bomb), headers: { "Content-Type": "application/gzip", "X-Real-IP": "10.0.0.11" } });
    if (!(r.status === 400 && /unpacked/.test(r.json.error))) console.log("   bomb:", r.status, r.text);
    return r.status === 400 && /unpacked/.test(r.json.error) && (await api(h, "/health")).json.ok;
  })());
  check("no internal error text is shown", !(await api(h, `/api/bounties/${"1".repeat(32)}`)).text.includes("at "));
  check("the RPC URL is not in the logs", !h.out.join("").includes(h.rpc.url));

  // a restart from the volume
  h.child.kill(); await sleep(300);
  const before = rec.records.length + 1;
  const h2 = await boot({ port: 18401, world: h, dataDir: h.data });
  try {
    const rr = (await api(h2, "/api/verdicts?limit=500")).json.records.length;
    const d2 = (await api(h2, `/api/bounties/${h.B.counter}`)).json;
    if (!(rr === before && d2.submission_list[3]?.status === "building")) console.log("   restart:", rr, before, JSON.stringify(d2.submission_list.map((x) => x.status)));
    check("restart: records, uploads and statuses come back from the volume", rr === before && d2.submission_list[2].status === "rejected" && d2.submission_list[1].status === "rejected" && d2.submission_list[3].status === "building");
    check("restart: no lapse job queued twice", (await api(h2, "/internal/jobs?role=sign&limit=20", { headers: auth })).json.jobs.filter((j) => j.lapsed).length === 0);
  } finally { h2.stop(); }
} finally { h.stop(); }

// ------------------------------------------------------------------ the allow-list (§3.11)
{
  // ALLOW_LIST unset: the list is what the checker tells (PUT /internal/allow); until then nobody is on it
  const a = await boot({ port: 18410, env: { ALLOW_LIST: "" } });
  try {
    const listed = keyOf("listed-wallet"), other = keyOf("unlisted-wallet"), later = keyOf("listed-later");
    const signedGz = (bytes, hash, key, by = key) => ({ method: "POST", headers: { "Content-Type": "application/gzip", "X-Wallet": key.publicKey, "X-Signature": M.b58encode(by.sign(M.uploadMessage("devnet", hash))) }, body: bytes });
    const jobs = async (role) => (await api(a, `/internal/jobs?role=${role}&limit=20`, { headers: auth })).json.jobs;
    const put = (wallets, headers = auth) => api(a, "/internal/allow", { method: "PUT", headers: { ...headers, "Content-Type": "application/json" }, body: JSON.stringify({ wallets }) });
    const toy = a.pk.commutes, counter = a.pk.counter;
    const WAIT = "waiting for the checker (devnet beta: checking is by invitation)";
    check("allow-list: /api/config says checking is by allow-list, with the note shown for what waits", (await api(a, "/api/config")).json.checking === "allow-list" && (await api(a, "/api/config")).json.waiting_note === WAIT);
    check("allow-list: only the checker's token sets it", (await put([listed.publicKey], {})).status === 404 && (await put(["not an address"])).status === 400 && (await put([listed.publicKey])).json.wallets === 1);
    check("allow-list: /api/allowed answers for a wallet", (await api(a, `/api/allowed?wallet=${listed.publicKey}`)).json.allowed === true && (await api(a, `/api/allowed?wallet=${other.publicKey}`)).json.allowed === false);
    // statement packages
    const u1 = await api(a, "/api/statements", gz(toy.gz));
    check("an unsigned statement upload is stored and waits: no job", u1.status === 200 && u1.json.job === null && u1.json.waiting === WAIT);
    const u2 = await api(a, "/api/statements", signedGz(toy.gz, toy.statementHash, other));
    check("a statement upload signed by a wallet that is not listed is stored and waits: no job", u2.status === 200 && u2.json.job === null && u2.json.waiting === WAIT);
    const sv = (await api(a, `/api/statements/${toy.statementHash}`)).json;
    check("the waiting statement is shown as waiting, with its files", sv.job_state === "waiting" && sv.waiting === WAIT && sv.files.length > 0 && sv.signed_by.join() === other.publicKey);
    const first = await jobs("sign");
    check("no preflight job exists for it", first.filter((j) => j.type === "preflight").length === 0);
    // a commitment never revealed still lapses for anyone (a lapse job builds nothing)
    check("a lapse job (nothing to build) is made for a wallet that is not listed", first.some((j) => j.lapsed && j.index === 0 && !j.archive_sha256));
    const forged = await api(a, "/api/statements", signedGz(toy.gz, toy.statementHash, listed, other));
    const replay = await api(a, "/api/statements", signedGz(toy.gz, counter.statementHash, listed));
    check("naming a listed wallet with another key's signature, or its signature over another package: 400, still no job", forged.status === 400 && replay.status === 400 && (await jobs("sign")).length === 0);
    const u3 = await api(a, "/api/statements", signedGz(toy.gz, toy.statementHash, listed));
    const pj = (await jobs("sign")).filter((j) => j.type === "preflight");
    check("the same package signed by a listed wallet: a preflight job, carrying that wallet's signature only", u3.status === 200 && !!u3.json.job && u3.json.waiting === null && pj.length === 1 && pj[0].id === u3.json.job
      && pj[0].statement_auth.length === 1 && pj[0].statement_auth[0].wallet === listed.publicKey && verify58(listed.publicKey, M.uploadMessage("devnet", toy.statementHash), M.b58decode(pj[0].statement_auth[0].signature)));
    // submissions: tied to the signer of the Submit transaction
    const T = Math.floor(Date.now() / 1000);
    const commit = (prover, payee, archive, index) => addTx(a.w, { ixs: [M.submit({ market: a.market, prover, bounty: a.B.counter, payee, commitment: M.hex(M.commitment(a.B.counter, payee, H(archive))) })], payer: prover, time: T, logs: submitLogs(a.market, index) });
    const up = (index, archive) => api(a, `/api/submissions/${a.B.counter}/${index}/archive`, gz(archive));
    const sub = async (index) => (await api(a, `/api/bounties/${a.B.counter}`)).json.submission_list[index];
    const arcA = archiveOf("allow-a"), arcB = archiveOf("allow-b"), arcC = archiveOf("allow-c");
    commit(other.publicKey, listed.publicKey, arcA, 3); // a wallet that is not listed names a listed wallet as the payee
    commit(listed.publicKey, addr("payee-l"), arcB, 4);
    commit(later.publicKey, addr("payee-m"), arcC, 5);
    const r3 = await up(3, arcA), r4 = await up(4, arcB), r5 = await up(5, arcC);
    check("an archive whose Submit was signed by a wallet that is not listed (the payee is listed): stored with a receipt, waiting, no job",
      r3.status === 200 && r3.json.receipt.archive_sha256 === H(arcA) && r3.json.waiting === WAIT && (await sub(3)).status === "waiting" && (await sub(3)).waiting === WAIT);
    check("a listed wallet's archive waits too while the bounty's statement is signed by no listed wallet", r4.status === 200 && r4.json.waiting === WAIT && (await sub(4)).status === "waiting");
    check("no build job exists for either", (await jobs("build")).length === 0);
    await api(a, "/api/statements", signedGz(counter.gz, counter.statementHash, other));
    check("the statement signed by a wallet that is not listed changes nothing", (await jobs("build")).length === 0 && (await sub(4)).status === "waiting");
    await api(a, "/api/statements", signedGz(counter.gz, counter.statementHash, listed));
    const bj = await jobs("build");
    check("once a listed wallet signs the statement's upload: a build job for the listed wallet's submission, and only for it", bj.length === 1 && bj[0].index === 4 && bj[0].archive_sha256 === H(arcB)
      && bj[0].statement_auth.every((x) => x.wallet === listed.publicKey) && (await sub(3)).status === "waiting" && (await sub(5)).status === "waiting");
    check("the waiting archive is kept for the checker (stored by hash)", (await api(a, `/internal/files/${H(arcA)}`, { headers: auth })).status === 200);
    // the list changes: a wallet invited later, then taken off before its job is taken
    await put([listed.publicKey, later.publicKey]);
    check("a wallet added to the list: its stored submission gets its job", (await sub(5)).status === "revealed" && (await sub(3)).status === "waiting");
    await put([listed.publicKey]);
    check("taken off the list before the checker took the job: the job is not handed out", (await jobs("build")).length === 0);
    await put([listed.publicKey, later.publicKey]);
    check("on the list again: handed out", (await jobs("build")).map((j) => j.index).join() === "5");
    // a restart keeps the list and what waits
    a.child.kill(); await sleep(300);
    const a2 = await boot({ port: 18411, world: a, dataDir: a.data, env: { ALLOW_LIST: "" } });
    try {
      const d2 = (await api(a2, `/api/bounties/${a.B.counter}`)).json.submission_list;
      check("restart: the list and the waiting uploads come back from the volume", (await api(a2, `/api/allowed?wallet=${later.publicKey}`)).json.allowed === true && (await api(a2, `/api/allowed?wallet=${other.publicKey}`)).json.allowed === false
        && d2[3].status === "waiting" && d2[4].status === "building" && d2[5].status === "building");
    } finally { a2.stop(); }
  } finally { a.stop(); }
  // ALLOW_LIST given: fixed, the checker's PUT does not change it; nothing set and nothing told: nobody
  const f = await boot({ port: 18412, env: { ALLOW_LIST: addr("someone") } });
  try {
    const r = await api(f, "/internal/allow", { method: "PUT", headers: { ...auth, "Content-Type": "application/json" }, body: JSON.stringify({ wallets: [addr("intruder")] }) });
    check("ALLOW_LIST in the environment is fixed: the checker's list does not replace it", r.json.fixed === true && (await api(f, `/api/allowed?wallet=${addr("intruder")}`)).json.allowed === false && (await api(f, `/api/allowed?wallet=${addr("someone")}`)).json.allowed === true);
  } finally { f.stop(); }
}

// ------------------------------------------------------------------ the cranks
{
  const W = await buildWorld();
  const S = { bounties: new Map(), config: M.decodeConfig(W.w.accounts.get(W.config).data), treasury: null };
  for (const [a, x] of W.w.accounts) if (x.owner === W.market && x.data.length === 448) S.bounties.set(a, { address: a, live: true, account: JSON.parse(JSON.stringify(M.decodeBounty(x.data, a), (_, v) => (typeof v === "bigint" ? v.toString() : v))) });
  const amm = S.bounties.get(W.B.amm).account;
  check("release crank: nothing due inside the veto window", (await dueReleases({ S, M, MARKET: W.market })).length === 0);
  amm.awardTime -= amm.delay;
  const due = await dueReleases({ S, M, MARKET: W.market });
  const key = keyOf("cranker"), tx = buildTransaction([due[0].ix], key.publicKey, addr("bh"), [key]);
  check("release crank: the due Release names bounty, winner, fee vault, sponsor; its transaction is signed", due.length === 1 && due[0].ix.keys.map((k) => k.pubkey).join() === [W.B.amm, amm.winner, amm.feeVault, amm.sponsor].join()
    && verify58(key.publicKey, tx.message, tx.bytes.subarray(1, 65)));
  const { startFakeRpc } = await import("./fake-rpc.mjs");
  const rpcS = await startFakeRpc(W.w), { rpcClient } = await import("../chain.mjs");
  const t = M.decodeTreasury(W.w.accounts.get(W.tconfig).data);
  S.treasury = { ...JSON.parse(JSON.stringify(t, (_, v) => (typeof v === "bigint" ? v.toString() : v))), lamports: W.w.accounts.get(W.tconfig).lamports.toString() };
  const plan = await buybackPlan({ S, RPC: rpcClient(rpcS.url), M, TREASURY: W.treasury, TCONFIG: W.tconfig, CLUSTER: "devnet" });
  const net = 9_000_000n * 9900n, expect = ((net * 208_496_888_845n) / (1_822_374_081n * 10000n + net)) * 99n / 100n;
  check("buyback plan: amount = max_in, min_out = 99% of the pool's quote, 15 accounts (the System program last)", plan.amount === 9_000_000n && plan.minOut === expect && plan.ix.keys.length === 15 && plan.ix.keys[14].pubkey === M.SYSTEM && plan.ix.keys[2].isWritable && plan.ix.keys[6].pubkey === t.pool && plan.ix.data.length === 17);
  S.treasury.lastBuyback = Math.floor(Date.now() / 1000);
  check("buyback plan: nothing before the interval", (await buybackPlan({ S, RPC: rpcClient(rpcS.url), M, TREASURY: W.treasury, TCONFIG: W.tconfig, CLUSTER: "devnet" })) === null);
  rpcS.server.close();
}

// ------------------------------------------------------------------ the watchdog
{
  const w = await boot({ port: 18402 });
  try {
    await seed(w);
    // (not spawnSync: the fake RPC node answers from this process)
    const run = () => new Promise((resolve) => {
      const c = spawn(process.execPath, [path.join(here, "../../scripts/watch.mjs"), "--rpc", w.rpc.url, "--api", w.base, "--market", w.market, "--config", w.config, "--once"]);
      let stdout = "", stderr = "";
      c.stdout.on("data", (x) => (stdout += x)); c.stderr.on("data", (x) => (stderr += x));
      c.on("close", (status) => resolve({ status, stdout, stderr }));
    });
    const r1 = await run();
    check("watchdog: two awards, ten records, all match (exit 0)", r1.status === 0 && /2 awards, 10 records .* all match/.test(r1.stdout), r1.stdout + r1.stderr);
    // a stolen checker key awards the counter bounty to someone who committed nothing there
    const s = w.subs["counter:1"];
    addTx(w.w, { ixs: [M.award({ market: w.market, checker: w.ck.key.publicKey, config: w.config, bounty: s.bounty, payee: addr("thief"), index: 1, commitment: s.commitment, verdictHash: "f".repeat(64) })], payer: w.ck.key.publicKey, time: Math.floor(Date.now() / 1000) });
    const acc = w.w.accounts.get(s.bounty); acc.data = Buffer.from(encodeBounty({ ...M.decodeBounty(acc.data), state: M.AWARDED, winner: addr("thief"), commitment: s.commitment, verdictHash: "f".repeat(64), awardTime: Math.floor(Date.now() / 1000), awardIndex: 1 }));
    const r2 = await run();
    check("watchdog: an award to a payee nobody committed, with no published verdict: ALERT, Veto instruction, exit 1", r2.status === 1 && /payee .* is not the Submit's/.test(r2.stdout) && /no published verdict/.test(r2.stdout) && /veto window open/.test(r2.stdout), r2.stdout);
  } finally { w.stop(); }
}

console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
