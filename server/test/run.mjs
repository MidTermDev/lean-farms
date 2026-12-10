// The app/backend tests (DESIGN.md §7.5): market.js and pkg.js against the design's formats, the indexer against
// the fixture chain, uploads and their commitment checks and limits, the checker's API, the relay's whitelist, crash
// requests, a restart from the volume, the cranks, the watchdog, and the directory of programs (the program-data
// parser, the build-match rule, tiers, listing, stale proofs). Everything local: a fake RPC node on loopback,
// the backend as a child process on a port above 18000.   node server/test/run.mjs
import { execFileSync, spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, mkdirSync, writeFileSync, readFileSync } from "node:fs";
import net from "node:net";
import path from "node:path";
import { tmpdir } from "node:os";
import { gunzipSync, gzipSync } from "node:zlib";
import { fileURLToPath } from "node:url";
import * as M from "../../web/src/market.js";
import { encodeBounty, encodeConfig, encodeReceipt, encodeTreasury } from "./encode.mjs";
import { readTar, checkPackage, checkArchive } from "../../web/src/pkg.js";
import { buildTransaction, checkRecord, signedBytes, verify58, sha256 } from "../chain.mjs";
import { dueReleases, dueWork, dueItems, inOrder, crankPass, crankSettings, buybackPlan } from "../crank.mjs";
import { boot, seed, api, gz, auth, TOKEN } from "./harness.mjs";
import { api as checkerApi } from "../../checker/common.mjs";
import { addr, keyOf, addTx, submitLogs, archiveOf, buildWorld, checker, ENV_HASH } from "./world.mjs";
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
  const T5 = { delay: 1, grace: 2, minSol: 3, minLean: 4, term: 5 };
  const lens = [M.initConfig({ market: k("p"), admin: k("a"), config: k("c"), checker: k("k"), feeVault: k("f"), leanMint: k("m"), ...T5 }),
    M.setConfig({ market: k("p"), admin: k("a"), config: k("c"), newAdmin: k("n"), checker: k("k"), feeVault: k("f"), ...T5 }),
    M.post({ market: k("p"), kind: 0, sponsor: k("s"), bounty: k("b"), config: k("c"), expiry: 5, programId: null, buildHash: null, statementHash: h, envHash: h }),
    M.submit({ market: k("p"), prover: k("s"), bounty: k("b"), payee: k("y"), commitment: h }),
    M.award({ market: k("p"), checker: k("k"), config: k("c"), bounty: k("b"), payee: k("y"), index: 7, commitment: h, verdictHash: h }),
    M.veto({ market: k("p"), admin: k("a"), config: k("c"), bounty: k("b") }),
    M.release(k("p"), k("b"), { kind: 0, winner: k("w"), feeVault: k("f"), sponsor: k("s") }),
    M.refund(k("p"), k("b"), { kind: 0, sponsor: k("s") }),
    M.contributeSol({ market: k("p"), contributor: k("u"), bounty: k("b"), receipt: k("r"), config: k("c"), amount: 9 }),
    M.refundContributionSol({ market: k("p"), bounty: k("b"), receipt: k("r"), contributor: k("u") }),
    M.contributeLean({ market: k("p"), contributor: k("u"), bounty: k("b"), receipt: k("r"), config: k("c"), from: k("ut"), vault: k("v"), mint: k("m"), amount: 9 }),
    M.refundContributionLean({ market: k("p"), bounty: k("b"), receipt: k("r"), contributor: k("u"), to: k("ut"), vault: k("v"), vaultAuth: k("va"), mint: k("m") })].map((x) => [x.data[0], x.data.length, x.keys.length]);
  check("instruction tags, data lengths and account counts (§10.3)", JSON.stringify(lens) === JSON.stringify([[0, 42, 7], [1, 41, 5], [2, 139, 5], [3, 33, 3], [4, 69, 4], [5, 1, 3], [6, 1, 4], [7, 1, 2], [8, 9, 5], [9, 1, 3], [8, 9, 8], [9, 1, 8]]), JSON.stringify(lens));
  const ic = M.decodeIx(M.initConfig({ market: k("p"), admin: k("a"), config: k("c"), checker: k("k"), feeVault: k("f"), leanMint: k("m"), ...T5 }).data, []);
  check("InitConfig data: delay, grace, min_sol, min_lean, term, the canonical base's bump; its sixth account is that base", ic.delay === 1 && ic.grace === 2 && ic.minSol === 3n && ic.minLean === 4n && ic.term === 5 && ic.canonBump === M.canonBase(k("c"), k("p"))[1]
    && M.initConfig({ market: k("p"), admin: k("a"), config: k("c"), checker: k("k"), feeVault: k("f"), leanMint: k("m"), ...T5 }).keys[5].pubkey === M.canonBase(k("c"), k("p"))[0]);
  // the superseded programs' instructions are still read: v1 (Post of 139 bytes, 3 or 7 accounts), v2 (Post of 140, 4 or 7)
  {
    const post139 = M.post({ market: k("p"), kind: 0, sponsor: k("s"), bounty: k("b"), config: k("c"), expiry: 5, statementHash: h, envHash: h }).data, post140 = Uint8Array.from([...post139, 254]);
    check("decodeIx: a Post of today (139 bytes, 5 accounts), of v2 (140 bytes, 4 accounts: its bounty bump) and of v1 (139 bytes, 3 accounts) are told apart",
      !M.decodeIx(post139, [k("s"), k("b"), k("c"), M.SYSTEM, k("cb")]).v1 && M.decodeIx(post139, [k("s"), k("b"), k("c"), M.SYSTEM, k("cb")]).accounts.canonBase === k("cb")
      && M.decodeIx(post140, [k("s"), k("b"), k("c"), M.SYSTEM]).v2 === true && M.decodeIx(post140, [k("s"), k("b"), k("c"), M.SYSTEM]).bountyBump === 254 && M.decodeIx(post139, [k("s"), k("b"), k("c")]).v1 === true);
  }
  const lp = M.post({ market: k("p"), kind: 1, sponsor: k("s"), bounty: k("b"), config: k("c"), refundOwner: k("r"), vault: k("v"), vaultAuth: k("va"), bump: 250, expiry: 99, programId: k("prog"), buildHash: h, statementHash: h, envHash: H("e") });
  const d = M.decodeIx(lp.data, lp.keys.map((x) => x.pubkey));
  check("Post ($LEAN) encodes and decodes: 8 accounts, the system program fourth, the canonical base fifth, vault_auth writable, the four hashes", lp.keys.length === 8 && lp.keys[3].pubkey === M.SYSTEM && lp.keys[4].pubkey === M.canonBase(k("c"), k("p"))[0] && lp.keys[7].isWritable && lp.keys[1].isSigner && d.kind === 1 && d.bump === 250 && d.expiry === 99 && d.programId === k("prog") && d.buildHash === h && d.envHash === H("e") && d.accounts.vault === k("v") && d.accounts.refundOwner === k("r"));
  check("Post ($LEAN): the refund owner is the sponsor unless given", M.post({ market: k("p"), kind: 1, sponsor: k("s"), bounty: k("b"), config: k("c"), vault: k("v"), vaultAuth: k("va"), statementHash: h, envHash: h }).keys[5].pubkey === k("s"));
  // the canonical bounty of a statement: its address from the config, the kind and the four hashes; it does not sign
  const st4 = { programId: k("prog"), buildHash: h, statementHash: H("s"), envHash: H("e") };
  const can = M.canonicalBounty({ market: k("p"), config: k("c"), kind: 0, ...st4 });
  const seed = Buffer.from(createHash("sha256").update(Buffer.concat([Buffer.from([0]), Buffer.from(M.b58decode(k("prog"))), Buffer.from(h, "hex"), Buffer.from(H("s"), "hex"), Buffer.from(H("e"), "hex")])).digest().map((x) => x & 0x7f));
  const [cbase, cbump] = M.findProgramAddress([Buffer.from("cbs1"), M.b58decode(k("c"))], k("p"));
  check("canonicalBounty: sha256(base ‖ seed ‖ market), base = [\"cbs1\", config], seed = sha256(kind ‖ four hashes) with each byte's top bit cleared: no bump of its own, one address a statement",
    can.address === M.b58encode(createHash("sha256").update(Buffer.concat([Buffer.from(M.b58decode(cbase)), seed, Buffer.from(M.b58decode(k("p")))])).digest()) && can.base === cbase && can.baseBump === cbump && can.bump === undefined
    && seed.every((x) => x < 128) && M.canonicalBounty({ market: k("p"), config: k("c"), kind: 1, ...st4 }).address !== can.address && M.canonicalBounty({ market: k("p"), config: k("c2"), kind: 0, ...st4 }).address !== can.address
    && M.canonicalBounty({ market: k("p"), config: k("c"), kind: 0, ...st4, envHash: H("e2") }).address !== can.address && M.canonicalBounty({ market: k("p2"), config: k("c"), kind: 0, ...st4 }).address !== can.address);
  const pc = M.postCanonical({ market: k("p"), sponsor: k("s"), config: k("c"), kind: 0, ...st4 }), pcd = M.decodeIx(pc.ixs[1].data, pc.ixs[1].keys.map((x) => x.pubkey));
  check("postCanonical: the rent sent to the address, then a Post it does not sign, expiry 0, the config's canonical base fifth", pc.bounty === can.address && pc.ixs.length === 2 && pc.ixs[0].programId === M.SYSTEM && pc.ixs[0].keys[1].pubkey === can.address
    && Buffer.from(pc.ixs[0].data).readBigUInt64LE(4) === BigInt(M.BOUNTY_RENT) && !pc.ixs[1].keys[1].isSigner && pc.ixs[1].keys[1].isWritable && pcd.expiry === 0 && pc.ixs[1].keys[4].pubkey === cbase && pc.ixs[1].data.length === 139);
  const pcl = M.postCanonical({ market: k("p"), sponsor: k("s"), config: k("c"), kind: 1, ...st4, mint: k("m") });
  check("postCanonical ($LEAN): the vault is the associated token account of the canonical bounty's authority", pcl.ixs.length === 3 && pcl.ixs[1].programId === M.ATA && pcl.vault === M.ataAddress(M.vaultAuth(pcl.bounty, k("p"))[0], k("m")) && pcl.ixs[2].keys[6].pubkey === pcl.vault && pcl.ixs[2].keys[5].pubkey === k("s"));
  const aw = M.decodeIx(M.award({ market: k("p"), checker: k("k"), config: k("c"), bounty: k("b"), payee: k("y"), index: 7, commitment: h, verdictHash: H("v") }).data, [k("k"), k("c"), k("b"), k("y")]);
  check("Award data: index u32 at 1, commitment at 5, verdict hash at 37", aw.index === 7 && aw.commitment === h && aw.verdictHash === H("v"));
  const bytes = encodeBounty({ state: 2, kind: 1, vaultBump: 3, submissions: 9, config: k("c"), sponsor: k("s"), refundOwner: k("r"), vault: k("v"), base: 4_120_320, expiry: 1000, grace: 20, delay: 30,
    programId: k("prog"), buildHash: h, statementHash: H("s"), envHash: H("e"), winner: k("w"), commitment: H("c"), verdictHash: H("v"), awardTime: 77, awardIndex: 4, receipts: 3, contributed: 12345n });
  const b = M.decodeBounty(bytes, k("b"));
  check("bounty layout: 464 bytes, magic \"LPMBNTY2\", fields at the design's offsets, receipts at 448, contributed at 456", bytes.length === 464 && Buffer.from(bytes).subarray(0, 8).toString() === "LPMBNTY2" && Buffer.from(bytes).readBigUInt64LE(0) === 0x3259544e424d504cn && bytes[8] === 2 && Buffer.from(bytes).readUInt32LE(12) === 9
    && H(Buffer.from(bytes.subarray(272, 304))) === H(Buffer.from(H("s"), "hex")) && Buffer.from(bytes).readBigUInt64LE(432) === 77n && Buffer.from(bytes).readUInt32LE(440) === 4 && Buffer.from(bytes).readBigUInt64LE(448) === 3n && Buffer.from(bytes).readBigUInt64LE(456) === 12345n);
  check("bounty decodes back", b.state === 2 && b.kind === 1 && b.vaultBump === 3 && b.vault === k("v") && b.feeVault === null && b.base === 4_120_320n && b.statementHash === H("s") && b.winner === k("w") && b.awardIndex === 4
    && b.refundOwner === k("r") && b.receipts === 3 && b.contributed === 12345n && !b.v1);
  const old = M.decodeBounty(encodeBounty({ v1: true, state: 1, config: k("c"), sponsor: k("s"), expiry: 5, statementHash: H("s"), envHash: H("e") }));
  check("a superseded program's bounty (448 bytes, \"LPMBNTY1\") still decodes, marked v1, with no receipts", old?.v1 === true && old.receipts === 0 && old.contributed === 0n && old.sponsor === k("s"));
  const rc = encodeReceipt({ bounty: k("b"), contributor: k("u"), amount: 777n }), rd = M.decodeReceipt(rc, k("r"));
  check("receipt layout: 80 bytes, magic \"LPMRCPT1\" (u64 0x31545043524d504c), bounty at 8, contributor at 40, amount at 72", rc.length === 80 && Buffer.from(rc).readBigUInt64LE(0) === 0x31545043524d504cn
    && rd.bounty === k("b") && rd.contributor === k("u") && rd.amount === 777n && rd.address === k("r") && M.decodeReceipt(bytes) === null);
  check("receiptFilters: by size, bounty at 8, contributor at 40", JSON.stringify(M.receiptFilters({ bounty: k("b"), contributor: k("u") })) === JSON.stringify([{ dataSize: 80 }, { memcmp: { offset: 8, bytes: k("b") } }, { memcmp: { offset: 40, bytes: k("u") } }]));
  // the fund and refund builders, from a bounty's record
  const ob = { ...b, state: M.OPEN, kind: M.SOL, config: k("c") };
  const f1 = M.contribute({ market: k("p"), bounty: k("b"), b: ob, contributor: k("u"), receipt: k("r"), amount: 5n });
  const f2 = M.contribute({ market: k("p"), bounty: k("b"), b: ob, contributor: k("u"), receipt: k("r"), existing: true, amount: 5n });
  check("contribute(): a first contribution makes the receipt's account (80 bytes, the market's), a later one reuses it", f1.pre.length === 1 && f1.pre[0].programId === M.SYSTEM && Buffer.from(f1.pre[0].data).readBigUInt64LE(12) === 80n
    && Buffer.from(f1.pre[0].data).readBigUInt64LE(4) === BigInt(M.RECEIPT_RENT) && M.b58encode(f1.pre[0].data.subarray(20, 52)) === k("p") && f2.pre.length === 0 && f1.ix.keys[2].pubkey === k("r") && f1.ix.keys[0].isSigner && f1.ix.keys[0].isWritable);
  const fl = M.contribute({ market: k("p"), bounty: k("b"), b: { ...b, state: M.OPEN }, contributor: k("u"), receipt: k("r"), existing: true, amount: 5n, mint: k("m") });
  check("contribute() ($LEAN): from the contributor's associated token account into the recorded vault", fl.ix.keys.length === 8 && fl.ix.keys[4].pubkey === M.ataAddress(k("u"), k("m")) && fl.ix.keys[5].pubkey === k("v") && !fl.ix.keys[0].isWritable);
  const r1 = M.refundContribution({ market: k("p"), bounty: k("b"), b: { ...b, state: M.REFUNDING }, r: rd, mint: k("m"), payer: k("crank") });
  check("refundContribution() ($LEAN): the contributor's associated token account is made first, then eight accounts", r1.pre.length === 1 && r1.pre[0].programId === M.ATA && r1.pre[0].data[0] === 1 && r1.ix.keys.length === 8
    && r1.ix.keys[3].pubkey === M.ataAddress(k("u"), k("m")) && r1.ix.keys[5].pubkey === M.createProgramAddress([Buffer.from("vlt1"), M.key(k("b")), [3]], k("p")));
  const r2 = M.refundContribution({ market: k("p"), bounty: k("b"), b: { ...b, state: M.PAID }, r: rd, mint: k("m"), payer: k("crank") });
  check("refundContribution(): a paid bounty's receipt is closed with three accounts whatever the kind", r2.pre.length === 0 && r2.ix.keys.length === 3 && r2.ix.keys.every((x) => x.isWritable && !x.isSigner));
  check("refund() ($LEAN): into the associated token account of the refund owner", M.refund(k("p"), k("b"), b, k("m")).keys[2].pubkey === M.ataAddress(k("r"), k("m")));
  check("refundDue: REFUNDING and PAID at once, OPEN from expiry + grace, AWARDED never", M.refundDue({ state: 3 }, 0) && M.refundDue({ state: 4 }, 0) && !M.refundDue({ state: 1, expiry: 10, grace: 5 }, 14) && M.refundDue({ state: 1, expiry: 10, grace: 5 }, 15) && !M.refundDue({ state: 2, expiry: 10, grace: 5 }, 99));
  check("vaultParts: the sponsor's part is what the escrow holds above the receipts' total", (({ total, contributed, sponsor }) => total === 100n && contributed === 30n && sponsor === 70n)(M.vaultParts(100n, { contributed: 30n })) && M.vaultParts(10n, { contributed: 30n }).sponsor === 0n);
  const sw = M.sweep({ treasury: k("t"), tconfig: k("tc"), auth: k("au"), from: k("x"), leanAcct: k("la"), leanMint: k("m") });
  check("treasury Sweep: tag 4, six accounts, from and the treasury's $LEAN account writable", sw.data.length === 1 && sw.data[0] === 4 && sw.keys.length === 6 && sw.keys[2].isWritable && sw.keys[3].isWritable && M.decodeTreasuryIx(sw.data, sw.keys.map((x) => x.pubkey)).name === "Sweep");
  const cfg = encodeConfig({ admin: k("a"), checker: k("k"), feeVault: k("f"), leanMint: k("m"), delay: 60, grace: 3600, minSol: 10_000_000, minLean: 5, term: 86400, canonBase: k("cb"), canonBump: 253, nextAdmin: k("a2"), adminFrom: 2000 });
  const dc = M.decodeConfig(cfg), v2c = M.decodeConfig(encodeConfig({ v2: true, admin: k("a"), checker: k("k"), feeVault: k("f"), leanMint: k("m"), delay: 60, grace: 3600, term: 9 }));
  check("config layout: the canonical base's bump at 137, the pending admin at 224 and its time at 256, the canonical base at 264; a v2 config (224 bytes) is read as superseded",
    dc.canonBump === 253 && dc.nextAdmin === k("a2") && dc.adminFrom === 2000 && dc.canonBase === k("cb") && !dc.old && M.adminAt(dc, 1999) === k("a") && M.adminAt(dc, 2000) === k("a2")
    && v2c.v2 === true && v2c.old === true && v2c.term === 9 && v2c.canonBase === undefined);
  check("config layout: 296 bytes, magic \"LPMCONF3\", min_sol at 200, min_lean at 208, term at 216", cfg.length === 296 && Buffer.from(cfg).readBigUInt64LE(0) === 0x33464e4f434d504cn && M.decodeConfig(cfg).checker === k("k") && M.decodeConfig(cfg).grace === 3600
    && M.decodeConfig(cfg).minSol === 10_000_000n && M.decodeConfig(cfg).minLean === 5n && M.decodeConfig(cfg).term === 86400 && M.decodeConfig(encodeConfig({ v1: true, admin: k("a"), checker: k("k"), feeVault: k("f"), leanMint: k("m"), delay: 60, grace: 3600 })).v1 === true);
  check("rent: bounty 4,120,320, receipt 1,447,680, config 2,449,920, treasury 3,229,440", M.BOUNTY_RENT === 4_120_320 && M.rent(464) === 4_120_320n && M.RECEIPT_RENT === 1_447_680 && M.rent(80) === 1_447_680n && M.rent(224) === 2_449_920n && M.rent(336) === 3_229_440n);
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
  check("a pending checker is not in force before next_from, and is after it", c1.checker === h.ck.key.publicKey && c1.next_checker === forged.key.publicKey && c2.checker === forged.key.publicKey && c2.next_checker === null && c2.next_from === null);
  // the same of the admin (the third red team's M3): /api/config's admin is the one in force, with the pending one apart
  const t1 = Math.floor(Date.now() / 1000);
  cfgAcc.data = Buffer.from(encodeConfig({ ...cd, nextAdmin: addr("next-admin"), adminFrom: t1 + 3600 }));
  await sleep(1200);
  const c3 = (await api(h, "/api/config")).json;
  cfgAcc.data = Buffer.from(encodeConfig({ ...cd, nextAdmin: addr("next-admin"), adminFrom: t1 - 1 }));
  await sleep(1200);
  const c4 = (await api(h, "/api/config")).json;
  check("/api/config: the admin in force, a pending admin with its time until then; after it, the new admin in force and nothing pending", c3.admin === cd.admin && c3.next_admin === addr("next-admin") && c3.admin_from === t1 + 3600
    && c4.admin === addr("next-admin") && c4.next_admin === null && c4.admin_from === null, JSON.stringify([c3.admin, c3.next_admin, c4.admin, c4.next_admin]));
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

// ------------------------------------------------------------------ open vaults (§10): the indexer's view, the crank end to end
{
  const { setAccount, addTx } = await import("./world.mjs");
  const W = await buildWorld(), T = W.T, SOLN = 1_000_000_000n, grace = 604800;
  const st = { programId: W.pk.zero.meta.program ?? null, buildHash: W.pk.zero.buildHash ?? null, statementHash: W.pk.zero.statementHash, envHash: "e".repeat(64) };
  // a canonical vault of the "zero" statement, past expiry + grace, with the sponsor's 1 SOL and two receipts (1 and 2 SOL)
  const can = M.canonicalBounty({ market: W.market, config: W.config, kind: 0, ...st }), u1 = addr("contributor-1"), u2 = addr("contributor-2"), r1 = addr("receipt-1"), r2 = addr("receipt-2");
  const tconfig = M.decodeConfig(W.w.accounts.get(W.config).data).feeVault;
  const vaultImage = (f) => encodeBounty({ config: W.config, sponsor: W.sponsor, feeVault: tconfig, expiry: T - grace - 100, grace, delay: 172800, ...st, receipts: 2, contributed: 3n * SOLN, ...f });
  addTx(W.w, { ixs: M.postCanonical({ market: W.market, sponsor: W.sponsor, config: W.config, kind: 0, ...st }).ixs, payer: W.sponsor, time: T - grace - 100 - 86400 });
  for (const [u, r, n] of [[u1, r1, 1n], [u2, r2, 2n]]) {
    addTx(W.w, { ixs: [M.contributeSol({ market: W.market, contributor: u, bounty: can.address, receipt: r, config: W.config, amount: n * SOLN })], payer: u, time: T - grace - 100 - 3600 });
    setAccount(W.w, r, { owner: W.market, lamports: M.RECEIPT_RENT, data: encodeReceipt({ bounty: can.address, contributor: u, amount: n * SOLN }) });
  }
  setAccount(W.w, can.address, { owner: W.market, lamports: BigInt(M.BOUNTY_RENT) + 4n * SOLN, data: vaultImage({}) });
  // an open vault with one receipt, and a paid one whose receipt is still to be closed
  const live = addr("vault-live"), paid = addr("vault-paid"), r3 = addr("receipt-3"), r4 = addr("receipt-4");
  setAccount(W.w, live, { owner: W.market, lamports: BigInt(M.BOUNTY_RENT) + 7n * SOLN, data: vaultImage({ expiry: T + 86400, receipts: 1, contributed: 2n * SOLN, statementHash: H("live") }) });
  setAccount(W.w, r3, { owner: W.market, lamports: M.RECEIPT_RENT, data: encodeReceipt({ bounty: live, contributor: u1, amount: 2n * SOLN }) });
  setAccount(W.w, paid, { owner: W.market, lamports: BigInt(M.BOUNTY_RENT), data: vaultImage({ state: M.PAID, receipts: 1, contributed: 0n, statementHash: H("paid"), winner: addr("w") }) });
  setAccount(W.w, r4, { owner: W.market, lamports: M.RECEIPT_RENT, data: encodeReceipt({ bounty: paid, contributor: u2, amount: 9n * SOLN }) });
  // a superseded market program with one open bounty of its own config
  const oldM = addr("market-v1"), oldC = addr("config-v1"), oldB = addr("bounty-v1");
  setAccount(W.w, oldC, { owner: oldM, lamports: 2_282_880, data: encodeConfig({ v1: true, admin: W.admin, checker: W.ck.key.publicKey, feeVault: tconfig, leanMint: W.leanMint, delay: 60, grace: 900 }) });
  setAccount(W.w, oldB, { owner: oldM, lamports: 4_008_960 + 5e8, data: encodeBounty({ v1: true, config: oldC, sponsor: W.sponsor, feeVault: tconfig, base: 4_008_960, expiry: T + 86400, grace: 900, delay: 60, statementHash: H("old"), envHash: "e".repeat(64) }) });
  const env = { MARKET_SUPERSEDED: `${oldM}:${oldC}` };
  const a = await boot({ port: 18470, world: W, env });
  try {
    const v = (await api(a, `/api/bounties/${can.address}`)).json;
    check("vault: total, the receipts' total and the sponsor's part; canonical; its receipts listed", v.reward === "4000000000" && v.contributed === "3000000000" && v.sponsor_part === "1000000000" && v.receipts === 2 && v.canonical === true
      && v.receipt_list.length === 2 && v.receipt_list.some((r) => r.address === r1 && r.contributor === u1 && r.amount === "1000000000") && v.refund_at === T - 100 && v.chain_state === "open" && v.market === W.market && !v.superseded, JSON.stringify({ ...v, statement: 0, events: 0 }).slice(0, 600));
    check("vault: its Contribute events carry contributor, receipt and amount", v.events.filter((e) => e.name === "Contribute").length === 2 && v.events.some((e) => e.name === "Contribute" && e.contributor === u2 && e.receipt === r2 && e.amount === "2000000000"));
    const lv = (await api(a, `/api/bounties/${live}`)).json, pv = (await api(a, `/api/bounties/${paid}`)).json;
    check("vault: a keypair's bounty is not canonical; a paid one is closed, chain state paid, its receipt still listed", lv.canonical === false && lv.state === "open" && lv.sponsor_part === "5000000000" && pv.state === "closed" && pv.chain_state === "paid" && pv.receipts === 1 && pv.sponsor_part === null);
    const mine = (await api(a, `/api/receipts?wallet=${u1}`)).json.receipts;
    check("receipts of a wallet: each with its bounty, amount and whether it can be refunded now", mine.length === 2 && mine.find((r) => r.address === r1).refundable === true && mine.find((r) => r.address === r3).refundable === false && mine.find((r) => r.address === r3).refund_at === T + 86400 + grace
      && (await api(a, "/api/receipts?wallet=nope")).status === 400);
    const wl = (await api(a, `/api/bounties?wallet=${u2}`)).json.bounties;
    check("bounties of a wallet include those it funded, with its receipts", wl.length === 2 && wl.every((b) => b.mine.receipts.length === 1 && !b.mine.sponsor));
    const cfg = (await api(a, "/api/config")).json;
    check("config: the minimums and the term; the market by cluster (none on mainnet until it is deployed there); the superseded program", cfg.min_sol === "0" && cfg.term === 7776000 && cfg.markets.devnet.market_program === W.market
      && cfg.markets["mainnet-beta"] === null && cfg.superseded.length === 1 && cfg.superseded[0].market_program === oldM);
    const all = (await api(a, "/api/bounties")).json.bounties, ob = all.find((b) => b.address === oldB);
    check("a superseded program's bounty is read, marked, and listed last", ob?.superseded === true && ob.market === oldM && ob.state === "open" && ob.reward === "500000000" && ob.receipts === 0 && all.at(-1).address === oldB);
    const rpc = (body) => api(a, "/api/rpc", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body) });
    const user = keyOf("user"), sendTx = async (ixs) => (await rpc({ jsonrpc: "2.0", id: 1, method: "sendTransaction", params: [buildTransaction(ixs, user.publicKey, addr("blockhash"), [user]).bytes.toString("base64"), { encoding: "base64" }] })).json;
    check("relay: nothing but Release and Refund goes to a superseded program", !!(await sendTx([M.submit({ market: oldM, prover: user.publicKey, bounty: oldB, payee: user.publicKey, commitment: "a".repeat(64) })])).error
      && !!(await sendTx([M.refundSol({ market: oldM, bounty: oldB, sponsor: W.sponsor })])).result);
    const sendTx2 = async (ixs, signers = [user]) => (await rpc({ jsonrpc: "2.0", id: 1, method: "sendTransaction", params: [buildTransaction(ixs, user.publicKey, addr("blockhash"), [user, ...signers.filter((x) => x !== user)]).bytes.toString("base64"), { encoding: "base64" }] })).json;
    const transfer = (to, n) => M.transfer({ from: user.publicKey, to, lamports: n });
  // open vaults (§10): a contribution with its receipt's account, a canonical vault's Post, a receipt's refund
    const rcp = keyOf("new-receipt"), fundIx = M.contribute({ market: W.market, bounty: live, b: { kind: M.SOL, config: W.config }, contributor: user.publicKey, receipt: rcp.publicKey, amount: 5 });
    check("relay: a Contribute with its receipt's account (80 bytes, the market's) is sent", !!(await sendTx2([...fundIx.pre, fundIx.ix], [user, rcp])).result);
    check("relay: an 80-byte account of the market's with no Contribute that fills it is refused", !!(await sendTx2([...fundIx.pre, M.submit({ market: W.market, prover: user.publicKey, bounty: live, payee: user.publicKey, commitment: "a".repeat(64) })], [user, rcp])).error);
    const big = { ...fundIx.pre[0], data: (() => { const d = Buffer.from(fundIx.pre[0].data); d.writeBigUInt64LE(81n, 12); return d; })() };
    check("relay: a receipt's account of another size is refused", !!(await sendTx2([big, fundIx.ix], [user, rcp])).error);
    const pc = M.postCanonical({ market: W.market, sponsor: user.publicKey, config: W.config, kind: 0, statementHash: "d".repeat(64), envHash: "c".repeat(64) });
    check("relay: a canonical vault's Post (rent to its address, Post, the poster's stake) is sent", !!(await sendTx2([...pc.ixs, transfer(pc.bounty, 1e8)])).result);
    check("relay: a RefundContribution is sent", !!(await sendTx2([M.refundContributionSol({ market: W.market, bounty: live, receipt: rcp.publicKey, contributor: user.publicKey })])).result);
    const pd = (await api(a, `/api/programs`)).json;
    check("the directory still answers with the vault fields in its bounties", Array.isArray(pd.programs));
  } finally { a.stop(); }
  // the crank, end to end on the fixture chain: receipts first, the sponsor's part, then the close
  const { writeFileSync, mkdtempSync } = await import("node:fs"), os = await import("node:os"), pathM = await import("node:path");
  const kf = pathM.join(mkdtempSync(pathM.join(process.env.SCRATCH || os.tmpdir(), "lpm-key-")), "crank.json");
  writeFileSync(kf, JSON.stringify([...createHash("sha256").update("crank-seed").digest(), ...Buffer.alloc(32)]), { mode: 0o600 });
  Object.assign(W.w, { apply: true, market: W.market, configAddr: W.config, sent: [] });
  const b = await boot({ port: 18472, world: W, env: { ...env, CRANK_KEY: kf, RELEASE_EVERY: "1", CRANK_FLOOR: "0" } });
  try {
    for (let i = 0; i < 100 && (W.w.accounts.has(can.address) || W.w.accounts.has(paid)); i++) await sleep(200);
    const sentNames = W.w.txs.slice(-W.w.sent.length).flatMap((t) => t.tx.transaction.message.instructions.map((ix) => ({ p: t.keys[ix.programIdIndex], d: M.decodeIx(M.b58decode(ix.data), ix.accounts.map((k) => t.keys[k])) })).filter((x) => x.p === W.market).map((x) => `${x.d.name}:${x.d.accounts.bounty === can.address ? "can" : x.d.accounts.bounty === paid ? "paid" : "other"}`));
    check("crank: the expired vault's two receipts are refunded, then the sponsor's Refund, which closes it with no receipt left: the account is gone", !W.w.accounts.has(can.address) && !W.w.accounts.has(r1) && !W.w.accounts.has(r2)
      && sentNames.filter((n) => n === "RefundContribution:can").length === 2 && sentNames.filter((n) => n === "Refund:can").length >= 1 && sentNames.indexOf("Refund:can") > sentNames.lastIndexOf("RefundContribution:can"), sentNames.join(" "));
    check("crank: the paid vault's receipt is closed and then the vault", !W.w.accounts.has(r4) && !W.w.accounts.has(paid) && sentNames.includes("RefundContribution:paid") && sentNames.indexOf("Refund:paid") > sentNames.indexOf("RefundContribution:paid"), sentNames.join(" "));
    check("crank: the open vault and its receipt are left alone", W.w.accounts.has(live) && W.w.accounts.has(r3) && !sentNames.includes("RefundContribution:other") && !sentNames.includes("Refund:other"));
    await sleep(1500);
    const gone = (await api(b, `/api/bounties/${can.address}`)).json;
    check("indexer: the refunded vault is closed (refunded), no receipts left", gone.state === "closed" && gone.closed?.how === "refunded" && gone.chain_state === null && gone.receipts === 0 && gone.receipt_list.length === 0, JSON.stringify(gone.closed));
  } finally { b.stop(); }
}

// ------------------------------------------------------------------ the cranks
{
  const W = await buildWorld();
  const S = { bounties: new Map(), config: M.decodeConfig(W.w.accounts.get(W.config).data), treasury: null };
  for (const [a, x] of W.w.accounts) if (x.owner === W.market && x.data.length === M.BOUNTY_SIZE) S.bounties.set(a, { address: a, live: true, account: JSON.parse(JSON.stringify(M.decodeBounty(x.data, a), (_, v) => (typeof v === "bigint" ? v.toString() : v))) });
  const amm = S.bounties.get(W.B.amm).account;
  check("release crank: nothing due inside the veto window", (await dueReleases({ S, M, MARKET: W.market })).length === 0);
  amm.awardTime -= amm.delay;
  const due = await dueReleases({ S, M, MARKET: W.market });
  const key = keyOf("cranker"), tx = buildTransaction([due[0].ix], key.publicKey, addr("bh"), [key]);
  check("release crank: the due Release names bounty, winner, fee vault, sponsor; its transaction is signed", due.length === 1 && due[0].ix.keys.map((k) => k.pubkey).join() === [W.B.amm, amm.winner, amm.feeVault, amm.sponsor].join()
    && verify58(key.publicKey, tx.message, tx.bytes.subarray(1, 65)));
  // ---- what anyone may send once a bounty ends (§10): receipts, the sponsor's refund, the close ----
  {
    const T = Math.floor(Date.now() / 1000), mint = S.config.leanMint, plain = (x) => JSON.parse(JSON.stringify(x, (_, v) => (typeof v === "bigint" ? v.toString() : v)));
    const mk = (name, f, receipts = []) => ({ address: addr(name), live: true, market: W.market, receipts: receipts.map(([who, amount]) => ({ address: addr(`${name}-receipt-${who}`), bounty: addr(name), contributor: addr(who), amount: String(amount) })),
      account: plain(M.decodeBounty(encodeBounty({ config: W.config, sponsor: addr("sp"), expiry: T - 1000, grace: 100, delay: 50, statementHash: H("s"), envHash: H("e"), receipts: receipts.length,
        contributed: receipts.reduce((n, r) => n + BigInt(r[1]), 0n), ...f, ...(f.kind === M.LEAN ? { vaultBump: M.vaultAuth(addr(name), f.mkt ?? W.market)[1] } : {}) }), addr(name))) });
    const world = (...bs) => ({ S: { bounties: new Map(bs.map((b) => [b.address, b])), config: S.config }, M, MARKET: W.market });
    const names = (l) => l.map((w) => (w.skip ? `${w.what}:waits` : `${w.what}:${w.ixs.map((i) => (i.programId === M.ATA ? "ata" : i.programId === M.SYSTEM ? "transfer" : i.data[0])).join("+")}:${w.ixs.at(-1).keys.length}`)).join(" ");
    const crank = addr("crank");
    // a fake chain for what the crank reads before it sends: token accounts by address
    const tokenAcct = (owner, amount = 0n, m = mint) => { const d = Buffer.alloc(170); d.set(M.key(m), 0); d.set(M.key(owner), 32); d.writeBigUInt64LE(BigInt(amount), 64); d[108] = 1; return { owner: M.TOKEN_2022, lamports: 2_074_080, data: d }; };
    const chainOf = (m) => (a) => m.get(a) ?? null;
    const open = mk("v-open", { expiry: T + 1000 }, [["u1", 5]]);
    check("crank: an open, unexpired vault with receipts: nothing to send", dueWork(world(open)).length === 0);
    const expired = mk("v-expired", {}, [["u1", 5], ["u2", 7]]), ew = dueWork(world(expired));
    check("crank: past expiry + grace, each receipt's RefundContribution (bounty, receipt, contributor) and the sponsor's Refund", names(ew) === "receipt:9:3 receipt:9:3 refund:7:2"
      && ew[0].ixs[0].keys.map((k) => k.pubkey).join() === [addr("v-expired"), addr("v-expired-receipt-u1"), addr("u1")].join() && ew[2].ixs[0].keys[1].pubkey === addr("sp") && !ew[2].ixs[0].keys[1].isSigner);
    check("crank: inside the grace period nothing is refunded", dueWork(world(mk("v-grace", { expiry: T - 50, grace: 100 }, [["u1", 5]]))).length === 0);
    const refunding = mk("v-refunding", { state: M.REFUNDING }, [["u1", 5]]);
    check("crank: a refunding vault with a receipt left: the receipt, not yet the close", names(dueWork(world(refunding))) === "receipt:9:3");
    check("crank: a refunding vault with no receipt left: the Refund that closes it", names(dueWork(world(mk("v-done", { state: M.REFUNDING })))) === "refund:7:2");
    const paid = mk("v-paid", { state: M.PAID, kind: M.LEAN, vault: addr("vault-x"), vaultBump: 250 }, [["u1", 5]]); paid.account.contributed = "0";
    check("crank: a paid $LEAN vault's receipt is closed with three accounts (its rent back), no token account needed", names(dueWork(world(paid))) === "receipt:9:3");
    // $LEAN: the crank pays only into accounts that are there, and makes none (the red team's M3)
    const lean = mk("v-lean", { kind: M.LEAN, vault: addr("vault-y"), vaultBump: 251, refundOwner: addr("ro") }, [["u1", 5]]);
    const vaultY = [addr("vault-y"), tokenAcct(addr("some-authority"), 105n)];
    const none = dueWork(world(lean), { get: chainOf(new Map([vaultY])), payer: crank });
    check("crank: an expired $LEAN vault whose contributor and refund owner have no $LEAN account: both items wait; the crank makes no account for anyone", names(none) === "receipt:waits refund:waits"
      && none[0].owner === addr("u1") && none[1].owner === addr("ro") && /makes none/.test(none[0].skip));
    const both = dueWork(world(lean), { get: chainOf(new Map([vaultY, [M.ataAddress(addr("u1"), mint), tokenAcct(addr("u1"))], [M.ataAddress(addr("ro"), mint), tokenAcct(addr("ro"))]])), payer: crank });
    check("crank: …with their associated accounts there: RefundContribution and Refund into them, one instruction each, no account made", names(both) === "receipt:9:8 refund:7:7"
      && both[0].ixs[0].keys[3].pubkey === M.ataAddress(addr("u1"), mint) && both[1].ixs[0].keys[2].pubkey === M.ataAddress(addr("ro"), mint) && both[1].ixs[0].keys[3].pubkey === addr("vault-y")
      && both.every((w) => w.ixs.every((i) => i.programId === W.market)));
    const wrong = dueWork(world(lean), { get: chainOf(new Map([vaultY, [M.ataAddress(addr("u1"), mint), tokenAcct(addr("someone-else"))], [M.ataAddress(addr("ro"), mint), tokenAcct(addr("ro"), 0n, addr("other-mint"))]])), payer: crank });
    check("crank: an account at the associated address that is another owner's, or of another mint, is not paid into", names(wrong) === "receipt:waits refund:waits");
    // (L6) a $LEAN bounty that owes its sponsor nothing is closed with no token account of the refund owner's
    const owesNothing = mk("v-lean-done", { kind: M.LEAN, state: M.REFUNDING, vault: addr("vault-z"), vaultBump: 252, refundOwner: addr("ro2") });
    const cl = dueWork(world(owesNothing), { get: chainOf(new Map([[addr("vault-z"), tokenAcct(addr("some-authority"), 0n)]])), payer: crank });
    check("crank: a $LEAN bounty whose vault owes nothing is closed though its refund owner has no $LEAN account (the destination is not looked at)", names(cl) === "refund:7:7" && cl[0].ixs.length === 1);
    const owes = dueWork(world(owesNothing), { get: chainOf(new Map([[addr("vault-z"), tokenAcct(addr("some-authority"), 9n)]])), payer: crank });
    check("crank: …and waits when a stray amount is owed and there is no account to take it", names(owes) === "refund:waits");
    const awarded = mk("v-awarded", { state: M.AWARDED, winner: addr("w"), feeVault: addr("fv"), awardTime: T - 10, delay: 50 }, [["u1", 5]]);
    check("crank: an awarded vault inside its veto window: nothing, whatever its expiry; after it: the Release, never a refund", dueWork(world(awarded)).length === 0
      && names(dueWork(world(awarded), { t: T + 41 })) === "release:6:4");
    const leanWon = mk("v-lean-won", { kind: M.LEAN, state: M.AWARDED, winner: addr("winner-wallet"), vault: addr("vault-w"), vaultBump: 249, awardTime: T - 100, delay: 50 });
    const vaultW = [addr("vault-w"), tokenAcct(addr("some-authority"), 50n)];
    check("crank: a $LEAN Release waits while the winner has no $LEAN account, and goes into its associated account once it is there", names(dueWork(world(leanWon), { get: chainOf(new Map([vaultW])), payer: crank })) === "release:waits"
      && names(dueWork(world(leanWon), { get: chainOf(new Map([vaultW, [M.ataAddress(addr("winner-wallet"), mint), tokenAcct(addr("winner-wallet"))]])), payer: crank })) === "release:6:7");
    // (L8/L9) a SOL payout below the rent of an empty account, to an empty winner or fee vault: topped up in the same transaction
    const dust = mk("v-dust", { state: M.AWARDED, winner: addr("w-empty"), feeVault: addr("fv-empty"), awardTime: T - 100, delay: 50, base: 4_120_320 });
    dust.lamports = String(4_120_320 + 100_000);
    const min0 = 890_880n, du = dueWork(world(dust), { payer: crank, min0 });
    check("crank: a SOL Release that would leave an empty winner and an empty fee vault below the rent of an empty account: two transfers of what is missing, then the Release, in one transaction",
      names(du) === "release:transfer+transfer+6:4" && du[0].ixs[0].keys[0].pubkey === crank && du[0].ixs[0].keys[1].pubkey === addr("w-empty") && Buffer.from(du[0].ixs[0].data).readBigUInt64LE(4) === min0 - 95_000n
      && du[0].ixs[1].keys[1].pubkey === addr("fv-empty") && Buffer.from(du[0].ixs[1].data).readBigUInt64LE(4) === min0 - 5_000n && du[0].topUp === 2n * min0 - 100_000n && du[0].topUp <= 2n * min0);
    const funded = new Map([[addr("w-empty"), { owner: M.SYSTEM, lamports: 1, data: Buffer.alloc(0) }], [addr("fv-empty"), { owner: M.SYSTEM, lamports: 5, data: Buffer.alloc(0) }]]);
    check("crank: no top-up when the accounts hold something, when the payout is above that rent, or for a tool that names no payer", names(dueWork(world(dust), { payer: crank, min0, get: chainOf(funded) })) === "release:6:4"
      && names(dueWork(world({ ...dust, lamports: String(4_120_320 + 40_000_000) }), { payer: crank, min0 })) === "release:6:4" && names(dueWork(world(dust), { min0 })) === "release:6:4");
    // order and waiting (the red team's M4)
    const fail = new Map([[addr("v-expired-receipt-u1"), { n: 1, until: Date.now() + 60000 }]]);
    check("crank: an item that failed is left out until its time; at most `most` a pass", names(dueWork(world(expired), { fail })) === "receipt:9:3 refund:7:2" && dueWork(world(expired), { most: 1 }).length === 1);
    const v1 = mk("v-old", { v1: true, mkt: addr("old-market"), kind: M.LEAN, vault: addr("vault-o"), refundOwner: addr("the-refund-account") }); v1.market = addr("old-market");
    const oldChain = chainOf(new Map([[addr("vault-o"), tokenAcct(addr("x"), 3n)], [addr("the-refund-account"), tokenAcct(addr("its-owner"))]]));
    const ow = dueWork({ ...world(v1), MARKET: W.market }, { get: oldChain, payer: crank });
    check("crank: a superseded program's expired bounty is refunded by its own program, into its recorded refund account", ow.length === 1 && ow[0].ixs.length === 1 && ow[0].ixs[0].programId === addr("old-market") && ow[0].ixs[0].keys[2].pubkey === addr("the-refund-account"));

    // ---- the crank's passes against a chain in memory (the red team's M3, M4, L8/L9) ----
    const ckey = keyOf("cranker");
    /** A node in memory: `accounts` (address → account), `failing(ixs)` says which sends are refused. */
    const node = (accounts, { balance = 10n ** 9n, failing = () => false } = {}) => {
      const n = { sent: [], refused: 0, calls: [], call: async (method, params) => {
        n.calls.push(method);
        if (method === "getBalance") return { value: Number(balance) };
        if (method === "getMultipleAccounts") return { value: params[0].map((k) => { const x = accounts.get(k); return x ? { owner: x.owner, lamports: Number(x.lamports), data: [Buffer.from(x.data).toString("base64"), "base64"] } : null; }) };
        if (method === "getMinimumBalanceForRentExemption") return 890_880;
        if (method === "getLatestBlockhash") return { value: { blockhash: addr("bh") } };
        if (method === "sendTransaction") { const ixs = n.pending; if (failing(ixs)) { n.refused++; throw new Error("custom program error: 0x7"); } n.sent.push(ixs); return `sig${n.sent.length}`; }
        throw new Error(`no ${method}`);
      } };
      return n;
    };
    // M3: a bounty with 100 receipts of 100 owners that have no $LEAN account, and a refund owner without one
    {
      const hundred = mk("v-burn", { kind: M.LEAN, state: M.REFUNDING, vault: addr("vault-burn"), vaultBump: M.vaultAuth(addr("v-burn"), W.market)[1], refundOwner: addr("burn-ro") }, Array.from({ length: 100 }, (_, i) => [`burner-${i}`, 1_000_000]));
      const n = node(new Map([[addr("vault-burn"), tokenAcct(addr("auth"), 100_000_000n)]])), state = {}, logs = [];
      let nowMs = Date.now();
      const waited = new Map();
      for (let p = 0; p < 8; p++) { await crankPass({ ...world(hundred), RPC: n, crank: crankSettings({}) }, ckey, state, (m) => logs.push(m), { t: T, nowMs }); for (const [k, v] of state.waits) waited.set(k, v); nowMs += 60000; }
      check("crank (the rent attack): 100 receipts whose owners have no $LEAN account: over eight passes it sends nothing, makes no account, spends nothing; the items wait for their recipients",
        n.calls.filter((m) => m === "sendTransaction").length === 0 && state.spent === 0n && waited.size === 100 && [...waited.values()].every((w) => /makes none/.test(w.why)), `${n.calls.filter((m) => m === "sendTransaction").length} sends, spent ${state.spent}, ${waited.size} waited`);
    }
    // M4: 96 receipts that always fail, of a bounty the backend met first; an honest Release and an honest bounty's refunds behind them
    {
      const N = 96, evil = mk("v-evil", { kind: M.LEAN, state: M.REFUNDING, vault: addr("vault-evil"), vaultBump: M.vaultAuth(addr("v-evil"), W.market)[1], refundOwner: addr("evil-ro") }, Array.from({ length: N }, (_, i) => [`memo-wallet-${i}`, 1_000_000]));
      const good = mk("v-good", { state: M.AWARDED, winner: addr("gw"), feeVault: addr("gf"), awardTime: T - 1000, delay: 50 }); good.lamports = String(4_120_320 + 5_000_000_000);
      const honest = mk("v-honest", { state: M.REFUNDING }, [["h1", 5], ["h2", 6], ["h3", 7]]);
      const accounts = new Map([[addr("vault-evil"), tokenAcct(addr("auth"), BigInt(N) * 1_000_000n)], [addr("gw"), { owner: M.SYSTEM, lamports: 1n, data: Buffer.alloc(0) }], [addr("gf"), { owner: M.SYSTEM, lamports: 1n, data: Buffer.alloc(0) }]]);
      for (let i = 0; i < N; i++) accounts.set(M.ataAddress(addr(`memo-wallet-${i}`), mint), tokenAcct(addr(`memo-wallet-${i}`)));
      const sends = [], state = {}, ctx = world(evil, good, honest);
      const RPC = node(accounts);
      const origCall = RPC.call;
      let landed = [];
      // every send is decoded from its transaction: the evil bounty's fail, the others land
      RPC.call = async (m, p) => {
        if (m !== "sendTransaction") return origCall(m, p);
        const tx = Buffer.from(p[0], "base64"), evilKey = Buffer.from(M.b58decode(addr("v-evil")));
        const isEvil = tx.includes(evilKey);
        sends.push(isEvil);
        if (isEvil) throw new Error("custom program error: 0x7 (the destination needs a memo)");
        landed.push(tx);
        return `sig${sends.length}`;
      };
      let nowMs = Date.now(), firstPass = null, releasedIn = null, honestIn = null;
      for (let pass = 1; pass <= 120; pass++) {
        const before = landed.length;
        const out = await crankPass({ ...ctx, RPC, crank: crankSettings({}) }, ckey, state, () => {}, { t: T, nowMs });
        if (pass === 1) firstPass = out.map((w) => `${w.what}:${w.address === addr("v-good") ? "good" : w.address === addr("v-honest") ? "honest" : "evil"}`);
        if (releasedIn === null && out.some((w) => w.address === addr("v-good"))) { releasedIn = pass; ctx.S.bounties.delete(addr("v-good")); }
        const hs = out.filter((w) => w.address === addr("v-honest") && w.what === "receipt");
        if (hs.length) { honestIn ??= pass; const h = ctx.S.bounties.get(addr("v-honest")); h.receipts = h.receipts.filter((r) => !hs.some((w) => w.id === r.address)); }
        void before; nowMs += 60000;
      }
      const failingSends = sends.filter(Boolean).length;
      check("crank (starvation): 96 always-failing receipts of a bounty met first: the honest Release and the honest bounty's refunds go out in the first pass, ahead of them",
        releasedIn === 1 && honestIn === 1 && firstPass[0] === "release:good" && firstPass.filter((x) => x === "receipt:honest").length === 3, `released in pass ${releasedIn}, honest receipts in pass ${honestIn}; first pass ${firstPass.join(" ")}`);
      check("crank (starvation): a failing item waits 2, 4, 8 … minutes between tries: over two hours each is tried at most 7 times (2,880 failing sends before; now a quarter of that or less)",
        failingSends <= N * 7 && failingSends >= N && [...state.fail.values()].some((f) => f.n >= 5), `${failingSends} failing sends of ${sends.length}; waits ${state.waits.size}: ${[...state.waits.values()][0]?.why}`);
      const order = inOrder(dueItems(world(evil, good, mk("v-honest2", { state: M.REFUNDING }, [["h1", 5], ["h2", 6]])), T), new Map([[addr("v-evil-receipt-memo-wallet-0"), { n: 3, until: 0 }]]));
      check("crank (order): Releases first, then items that never failed before those that did, the bounties taking turns", order[0].what === "release" && order[1].address !== order[2].address
        && order.findIndex((w) => w.id === addr("v-evil-receipt-memo-wallet-0")) === order.length - 1, order.slice(0, 4).map((w) => `${w.what}:${w.id.slice(0, 4)}`).join(" ") + ` last at ${order.findIndex((w) => w.id === addr("v-evil-receipt-memo-wallet-0"))} of ${order.length}`);
    }
    // the balance floor and the day's budget
    {
      const many = mk("v-many", { state: M.REFUNDING }, Array.from({ length: 10 }, (_, i) => [`m${i}`, 5]));
      const low = node(new Map(), { balance: 49_999_999n }), logs = [], st = {};
      await crankPass({ ...world(many), RPC: low, crank: crankSettings({}) }, ckey, st, (m) => logs.push(m), { t: T });
      await crankPass({ ...world(many), RPC: low, crank: crankSettings({}) }, ckey, st, (m) => logs.push(m), { t: T });
      check("crank (floor): below its balance floor (0.05 SOL by default) it sends nothing, and says so once a day", !low.calls.includes("sendTransaction") && logs.length === 1 && /below its floor/.test(logs[0]), logs.join(" | "));
      const n2 = node(new Map()), logs2 = [], st2 = {};
      const out = await crankPass({ ...world(many), RPC: n2, crank: crankSettings({ CRANK_DAILY_BUDGET: "15000" }) }, ckey, st2, (m) => logs2.push(m), { t: T });
      const again = await crankPass({ ...world(many), RPC: n2, crank: crankSettings({ CRANK_DAILY_BUDGET: "15000" }) }, ckey, st2, (m) => logs2.push(m), { t: T, nowMs: Date.now() + 300000 });
      const tomorrow = await crankPass({ ...world(many), RPC: n2, crank: crankSettings({ CRANK_DAILY_BUDGET: "15000" }) }, ckey, st2, () => {}, { t: T, nowMs: Date.now() + 86400000 + 300000 });
      check("crank (budget): a day's budget of three fees: three transactions, then nothing more that day (said once), and again the next day", out.length === 3 && again.length === 0 && st2.spent === 15000n - 0n && logs2.filter((m) => /budget/.test(m)).length === 1 && tomorrow.length === 3, `${out.length} ${again.length} ${tomorrow.length}`);
      const s = crankSettings({ CRANK_FLOOR: "7", CRANK_DAILY_BUDGET: "8", CRANK_MOST: "9", CRANK_TOPUP: "0" });
      check("crank: its limits come from CRANK_FLOOR, CRANK_DAILY_BUDGET, CRANK_MOST, CRANK_TOPUP", s.floor === 7n && s.budget === 8n && s.most === 9 && s.topup === false && crankSettings({}).topup === true && crankSettings({}).budget === 200_000_000n);
    }
    // L8/L9 through a pass, with the third red team's M4: a top-up only for a payout of at least CRANK_TOPUP_MIN (half
    // the rent of an empty account by default), within its own day's cap; below them the item waits and blocks nothing
    {
      const dustOf = (name, pay, winner) => { const d = mk(name, { state: M.AWARDED, winner: addr(winner), feeVault: addr("fv-full"), awardTime: T - 100, delay: 50, base: 4_120_320 }); d.lamports = String(4_120_320 + Math.ceil(pay * 20 / 19)); return d; };
      const full = () => new Map([[addr("fv-full"), { owner: M.SYSTEM, lamports: 5_000_000n, data: Buffer.alloc(0) }]]);
      const mid = dustOf("v-mid", 500_000, "w-empty-mid");
      const n = node(full()), st = {}, txs = [];
      const orig = n.call; n.call = async (m, p) => { if (m === "sendTransaction") txs.push(Buffer.from(p[0], "base64")); return orig(m, p); };
      const out = await crankPass({ ...world(mid), RPC: n, crank: crankSettings({}) }, ckey, st, () => {}, { t: T });
      const got = BigInt(mid.lamports) - 4_120_320n, paid = got - got / 20n;
      check("crank (a payout below an empty account's rent, above half of it): one transaction with a transfer of what is missing to the empty winner and the Release; the fee vault, which holds lamports, gets none; the top-up counts apart from the fees",
        out.length === 1 && txs.length === 1 && out[0].ixs.length === 2 && out[0].ixs[0].programId === M.SYSTEM && out[0].ixs[0].keys[1].pubkey === addr("w-empty-mid") && out[0].topUp === 890_880n - paid && st.spent === 5000n && st.topped === out[0].topUp, `${out[0]?.topUp} ${st.spent} ${st.topped}`);
      const off = await crankPass({ ...world(mid), RPC: node(full()), crank: crankSettings({ CRANK_TOPUP: "0" }) }, ckey, {}, () => {}, { t: T });
      check("crank: with CRANK_TOPUP=0 the Release is sent alone", off.length === 1 && off[0].ixs.length === 1);
      // M4: 300 bounties of 1 lamport won to 300 fresh wallets, and one honest bounty's receipt behind them
      const dust = Array.from({ length: 300 }, (_, i) => dustOf(`v-dust-${i}`, 1, `fresh-${i}`)), honest = mk("v-after-dust", { state: M.REFUNDING }, [["h9", 5]]);
      const n3 = node(full()), st3 = {}, logs3 = [];
      const first = await crankPass({ ...world(...dust, honest), RPC: n3, crank: crankSettings({}) }, ckey, st3, (m) => logs3.push(m), { t: T });
      check("M4 crank (top-up farming): 300 SOL bounties of 1 lamport won to empty wallets: no top-up, no fee spent on them; the honest receipt behind them goes out in the first pass",
        st3.topped === 0n && first.length === 1 && first[0].address === addr("v-after-dust") && st3.spent === 5000n, `${first.length} sent, topped ${st3.topped}, spent ${st3.spent}`);
      const waits = (await (async () => { const s = {}; await crankPass({ ...world(dust[0]), RPC: node(full()), crank: crankSettings({}) }, ckey, s, () => {}, { t: T }); return [...s.waits.values()]; })());
      check("M4 crank: such an item waits, with the reason the page shows (anyone sends that Release with the top-up)", waits.length === 1 && /below the rent of an empty account .*too small for a top-up: anyone sends this Release with the top-up from the page/.test(waits[0].why), JSON.stringify(waits));
      // the day's cap of top-ups: payouts of 500,000 each (top-ups of 390,880): two fit in 1,000,000, the third waits
      const mids = Array.from({ length: 3 }, (_, i) => dustOf(`v-mid-${i}`, 500_000, `w-mid-${i}`)), st4 = {};
      const out4 = await crankPass({ ...world(...mids), RPC: node(full()), crank: crankSettings({ CRANK_TOPUP_DAILY: "1000000" }) }, ckey, st4, () => {}, { t: T });
      check("M4 crank: CRANK_TOPUP_DAILY bounds a day's top-ups: two fit, the third waits ('today's top-ups are spent'); the fees are counted apart", out4.length === 2 && st4.topped <= 1_000_000n && st4.spent === 10_000n
        && [...st4.waits.values()].some((w) => /today's top-ups are spent/.test(w.why)), `${out4.length} ${st4.topped} ${st4.spent}`);
      const s = crankSettings({ CRANK_TOPUP_MIN: "123", CRANK_TOPUP_DAILY: "456" });
      check("crank: CRANK_TOPUP_MIN and CRANK_TOPUP_DAILY are read; by default no minimum is set (half an empty account's rent) and the cap is 0.01 SOL", s.topupMin === 123n && s.topupBudget === 456n && crankSettings({}).topupMin === null && crankSettings({}).topupBudget === 10_000_000n);
    }
    // L3: a send the node refuses costs nothing and is not counted; a send that goes through clears the item's count
    {
      const many = mk("v-l3", { state: M.REFUNDING }, Array.from({ length: 4 }, (_, i) => [`l3-${i}`, 5]));
      const refusing = node(new Map(), { failing: () => true }), st = {};
      refusing.call = ((orig) => async (m, p) => { if (m === "sendTransaction") throw new Error("Transaction simulation failed"); return orig(m, p); })(refusing.call);
      await crankPass({ ...world(many), RPC: refusing, crank: crankSettings({ CRANK_DAILY_BUDGET: "10000" }) }, ckey, st, () => {}, { t: T });
      check("L3 crank: sends the node refused are not counted against the day's budget (four refused under a budget of two fees: all four tried, spent 0)", st.spent === 0n && st.fail.size === 4 && [...st.fail.values()].every((f) => f.n === 1), `${st.spent} ${st.fail.size}`);
      const id = addr("v-l3-receipt-l3-0"), st2 = { fail: new Map([[id, { n: 9, until: 0 }]]) };
      await crankPass({ ...world(many), RPC: node(new Map()), crank: crankSettings({}) }, ckey, st2, () => {}, { t: T });
      check("L3 crank: an item that failed nine times and then goes through has its count cleared (a later failure waits 2 minutes, not 6 hours)", st2.fail.get(id)?.n === 0, JSON.stringify(st2.fail.get(id)));
    }
  }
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

// ------------------------------------------------------------------ the directory of programs (§9)
{
  const PD = await import("../programdata.mjs"), PG = await import("../programs.mjs");
  const { setProgram, setAccount, programData, newWorld, UPGRADEABLE, LOADER_V2, FARM_SO, PACKAGES, mintData, TOKEN, FARM_ADAPTER } = await import("./world.mjs");
  const { startFakeRpc } = await import("./fake-rpc.mjs");
  const A = addr("an-authority"), so = Buffer.from("\x7fELF a build ".repeat(30));
  // ---- the program-data parser and the facts ----
  const pd = (o) => programData({ so, ...o });
  check("programdata: no authority is frozen, with the last-deploy slot", JSON.stringify(PD.parseProgramData(pd({ slot: 123456789 }))) === JSON.stringify({ slot: 123456789, authority: null }));
  check("programdata: an authority is read from bytes 13..45", PD.parseProgramData(pd({ authority: A, slot: 7 })).authority === A);
  check("programdata: a wrong tag, a short account, an option byte that is neither 0 nor 1: not program data", PD.parseProgramData(Buffer.alloc(45)) === null && PD.parseProgramData(pd({}).subarray(0, 44)) === null
    && PD.parseProgramData((() => { const b = pd({}); b[12] = 2; return b; })()) === null && PD.parseProgramData(null) === null);
  const progAcct = (pdAddr) => { const d = Buffer.alloc(36); d.writeUInt32LE(2, 0); d.set(M.b58decode(pdAddr), 4); return { owner: UPGRADEABLE, executable: true, data: d }; };
  const pdAcct = (o) => ({ owner: UPGRADEABLE, executable: false, data: pd(o) });
  const f1 = PD.factsOf(progAcct(addr("pd")), pdAcct({ slot: 9 })), f2 = PD.factsOf(progAcct(addr("pd")), pdAcct({ authority: A, slot: 10 }));
  check("facts: upgradeable loader, frozen without an authority, upgradeable with one", f1.loader === "upgradeable" && f1.frozen === "frozen" && f1.authority === null && f1.last_deploy_slot === 9 && f1.programdata === addr("pd")
    && f2.frozen === "upgradeable" && f2.authority === A && f2.last_deploy_slot === 10);
  check("facts: a closed program (no program-data account, or one of another owner, or emptied)", PD.factsOf(progAcct(addr("pd")), null).frozen === "closed" && PD.factsOf(progAcct(addr("pd")), { owner: M.SYSTEM, executable: false, data: pd({}) }).frozen === "closed"
    && PD.factsOf(progAcct(addr("pd")), { owner: UPGRADEABLE, executable: false, data: Buffer.alloc(45) }).frozen === "closed" && PD.factsOf(progAcct(addr("pd")), null).program === true);
  check("facts: loader v2 and v1 programs are frozen (no upgrade instruction); a buffer never finalized is not a program", PD.factsOf({ owner: LOADER_V2, executable: true, data: so }).frozen === "frozen"
    && PD.factsOf({ owner: "BPFLoader1111111111111111111111111111111111", executable: true, data: so }).frozen === "frozen" && PD.factsOf({ owner: LOADER_V2, executable: false, data: so }).program === false);
  const v4 = (status, slot = 55) => { const d = Buffer.alloc(48 + 40); d.writeBigUInt64LE(BigInt(slot), 0); d.set(M.b58decode(A), 8); d.writeBigUInt64LE(BigInt(status), 40); return { owner: "LoaderV411111111111111111111111111111111111", executable: true, data: d }; };
  check("facts: loader v4: finalized is frozen, deployed is upgradeable by its authority, retracted is unknown; garbage is unknown, never frozen",
    PD.factsOf(v4(2)).frozen === "frozen" && PD.factsOf(v4(1)).frozen === "upgradeable" && PD.factsOf(v4(1)).authority === A && PD.factsOf(v4(1)).last_deploy_slot === 55 && PD.factsOf(v4(0)).frozen === "unknown"
    && PD.factsOf(v4(9)).frozen === "unknown" && PD.factsOf({ ...v4(2), data: Buffer.alloc(10) }).frozen === "unknown");
  check("facts: a built-in program is unknown; a wallet, a token account, a buffer of the upgradeable loader, a missing account: not programs",
    PD.factsOf({ owner: "NativeLoader1111111111111111111111111111111", executable: true, data: Buffer.from("system_program") }).frozen === "unknown" && PD.factsOf({ owner: "NativeLoader1111111111111111111111111111111", executable: true, data: Buffer.alloc(0) }).program === true
    && PD.factsOf({ owner: M.SYSTEM, executable: false, data: Buffer.alloc(0) }).program === false && PD.factsOf({ owner: M.TOKEN_2022, executable: false, data: Buffer.alloc(165) }).program === false
    && PD.factsOf({ owner: UPGRADEABLE, executable: false, data: (() => { const b = Buffer.alloc(37); b.writeUInt32LE(1, 0); return b; })() }).program === false && PD.factsOf(null).program === false
    && PD.factsOf({ ...progAcct(addr("pd")), executable: false }, pdAcct({})).program === false);
  // ---- the build-match rule (§3.3) ----
  const z = (n) => Buffer.alloc(n);
  check("build match: the build followed by zeros matches; one byte changed, a byte after the build, a truncated account do not", PD.bytesMatch(Buffer.concat([so, z(500)]), so) && PD.bytesMatch(so, so)
    && !PD.bytesMatch(Buffer.concat([so.subarray(0, 5), Buffer.from([0]), so.subarray(6), z(9)]), so) && !PD.bytesMatch(Buffer.concat([so, z(3), Buffer.from([1])]), so) && !PD.bytesMatch(so.subarray(0, so.length - 1), so));
  const soZ = Buffer.concat([so, z(16)]); // a build that itself ends in zeros (an ELF's last section header can)
  check("build match: a build that ends in zeros matches an account at least its size, not a shorter one", PD.bytesMatch(Buffer.concat([soZ, z(100)]), soZ) && PD.bytesMatch(soZ, soZ) && !PD.bytesMatch(soZ.subarray(0, soZ.length - 4), soZ)
    && PD.digest(soZ).sha256 === PD.digest(so).sha256 && PD.digest(soZ).size === so.length + 16);
  check("build match: stated over digests, the same answers", PD.digestsMatch(PD.digest(Buffer.concat([so, z(50)])), PD.digest(so)) && !PD.digestsMatch(PD.digest(so), PD.digest(soZ)) && !PD.digestsMatch(null, PD.digest(so)));
  {
    const w = newWorld(), rpc = await startFakeRpc(w), call = async (m, p) => (await (await fetch(rpc.url, { method: "POST", body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: m, params: p }) })).json()).result;
    setProgram(w, addr("p-up"), { so, authority: A, slot: 5 }); setProgram(w, addr("p-v2"), { so, loader: LOADER_V2 }); setProgram(w, addr("p-closed"), { so, closed: true });
    const up = await PD.readProgram(call, addr("p-up")), n0 = w.calls, again = await PD.readProgram(call, addr("p-up"), { known: up }), n1 = w.calls - n0;
    check("reader: an upgradeable program's facts and the digest of its code; an unchanged slot saves the large read", up.frozen === "upgradeable" && up.code.sha256 === PD.digest(so).sha256 && up.code.size === so.length + 300 && n1 === 2 && again.code.sha256 === up.code.sha256);
    setProgram(w, addr("p-up"), { so: Buffer.concat([so, Buffer.from("v2")]), authority: A, slot: 6 });
    const after = await PD.readProgram(call, addr("p-up"), { known: up });
    check("reader: after an upgrade (a new slot) the code is read again", after.last_deploy_slot === 6 && after.code.sha256 !== up.code.sha256);
    const v2 = await PD.readProgram(call, addr("p-v2")), cl = await PD.readProgram(call, addr("p-closed")), none = await PD.readProgram(call, addr("nothing-here"));
    check("reader: loader v2 (the code is the account), a closed program (no code), no account", v2.frozen === "frozen" && v2.code.sha256 === PD.digest(so).sha256 && cl.frozen === "closed" && cl.code === null && none.program === false);
    check("checker's chain comparison (the same rule): match, differs after an upgrade, differs when closed or absent, not_checked when the node fails",
      (await PD.chainMatch(call, addr("p-v2"), so)) === "match" && (await PD.chainMatch(call, addr("p-up"), so)) === "differs" && (await PD.chainMatch(call, addr("p-up"), Buffer.concat([so, Buffer.from("v2")]))) === "match"
      && (await PD.chainMatch(call, addr("p-closed"), so)) === "differs" && (await PD.chainMatch(call, addr("nothing-here"), so)) === "differs" && (await PD.chainMatch(async () => { throw new Error("down"); }, addr("p-up"), so)) === "not_checked");
    rpc.server.close();
  }
  // ---- tiers ----
  const SL = ["P1", "P2", "P3", "P4", "P5"], SL7 = [...SL, "P6", "P7"];
  const pr = (slot, o = {}) => ({ slot, subject: "bytecode", flags: [], build: "match", adapter: slot ? "a".repeat(64) : null, ...o });
  const all5 = SL.map((s) => pr(s)), tier = (frozen, properties) => PG.tierOf({ frozen, properties }, SL);
  check("tier: frozen with all five slots proven of the bytecode on chain is pure", tier("frozen", all5).tier === "pure" && tier("frozen", all5).rank === 1 && tier("frozen", [...all5, pr(null)]).tier === "pure");
  check("tier: the same proofs of an upgradeable program are \"proven but upgradeable\"; of one whose loader is not understood too; of a closed one nothing", tier("upgradeable", all5).tier === "proven_upgradeable" && tier("unknown", all5).tier === "proven_upgradeable" && tier("closed", all5).tier === "listed");
  check("tier: four slots, or five with one only at model level, or one from a flagged statement, or one stale: frozen, partly proven", tier("frozen", all5.slice(1)).tier === "frozen_partly"
    && tier("frozen", [...all5.slice(1), pr("P1", { subject: "model", build: null })]).tier === "frozen_partly" && tier("frozen", [...all5.slice(1), pr("P1", { flags: ["TRIVIAL"] })]).tier === "frozen_partly"
    && tier("frozen", [...all5.slice(1), pr("P1", { flags: ["REFUTED"] })]).tier === "frozen_partly" && tier("frozen", [...all5.slice(1), pr("P1", { build: "stale" })]).tier === "frozen_partly");
  check("tier: only custom or model-level properties: partly proven when frozen, proven but upgradeable otherwise", tier("frozen", [pr(null)]).tier === "frozen_partly" && tier("upgradeable", [pr(null, { subject: "model", build: null })]).tier === "proven_upgradeable");
  check("tier: nothing proven, or only stale or flagged proofs: listed, unproven, frozen or not", tier("frozen", []).tier === "listed" && tier("upgradeable", []).tier === "listed" && tier("upgradeable", all5.map((p) => ({ ...p, build: "stale" }))).tier === "listed"
    && tier("frozen", [pr("P1", { flags: ["TRIVIAL"] })]).tier === "listed" && tier("frozen", []).rank === 4);
  check("tier: a slot name outside the standard is a custom property, and no standard means no pure tier", tier("frozen", SL.map((s) => pr(s + "x"))).tier === "frozen_partly" && PG.tierOf({ frozen: "frozen", properties: all5 }, []).tier === "frozen_partly");
  // a project that wants the top row (§9.9)
  const other = "b".repeat(64);
  check("hostile: five slots proven with two adapters (custody of one vault, solvency of another) is not pure, and says so", tier("frozen", [...all5.slice(0, 4), pr("P5", { adapter: other })]).tier === "frozen_partly"
    && tier("frozen", [...all5.slice(0, 4), pr("P5", { adapter: other })]).adapters_differ === true && tier("frozen", all5).adapter === "a".repeat(64) && tier("frozen", all5).adapters_differ === false);
  check("hostile: slots whose records carry no adapter hash are not pure; a second set under another adapter does not spoil a complete one", tier("frozen", all5.map((p) => ({ ...p, adapter: null }))).tier === "frozen_partly"
    && tier("frozen", [...all5, pr("P3", { adapter: other })]).tier === "pure" && tier("frozen", [...all5.map((p) => ({ ...p, adapter: other })), ...all5.slice(0, 2)]).adapter === other);
  check("hostile: all five at source level with the pinned build on chain: never pure, the slots read \"source\"; a source-level property whose pinned build is not on chain does not count", tier("frozen", all5.map((p) => ({ ...p, subject: "source" }))).tier === "frozen_partly"
    && Object.values(tier("frozen", all5.map((p) => ({ ...p, subject: "source" }))).slots).every((l) => l === "source") && tier("frozen", all5.map((p) => ({ ...p, subject: "source" }))).counts.slots_bytecode === 0
    && tier("frozen", [...all5.slice(1), pr("P1", { subject: "source" })]).tier === "frozen_partly" && tier("frozen", [pr("P1", { subject: "source", build: "stale" })]).tier === "listed"
    && tier("frozen", [pr("P1", { subject: "source", build: null })]).tier === "frozen_partly" && tier("frozen", [pr("P1", { subject: "source" }), pr("P1")]).slots.P1 === "bytecode");
  {
    // the standard in force has seven slots (the production file): Pure needs all seven of the bytecode
    const real = JSON.parse(readFileSync(new URL("../../checker/standards.json", import.meta.url), "utf8")), [id7, s7] = Object.entries(real)[0], S7 = Object.keys(s7.slots);
    const t7 = (props) => PG.tierOf({ frozen: "frozen", properties: props }, S7), all7 = S7.map((x) => pr(x));
    check("standard in force: farm-safety-v1.4, seven slots P1..P7, pinned; v1.1 and v1 are kept as superseded", id7 === "farm-safety-v1.4" && S7.join() === "P1,P2,P3,P4,P5,P6,P7" && Object.keys(s7.files).length === 3
      && real["farm-safety-v1.3"]?.superseded_by === "farm-safety-v1.4" && real["farm-safety-v1.1"]?.superseded_by === "farm-safety-v1.3" && real["farm-safety-v1"]?.superseded_by === "farm-safety-v1.1" && Object.keys(real["farm-safety-v1"].files).length === 3);
    check("tier (seven slots): all seven of the bytecode under one adapter is pure; six of the bytecode and P4 of the source is not; the five slots of v1 alone are not; all seven at source level are not",
      t7(all7).tier === "pure" && t7(all7.map((p) => (p.slot === "P4" ? { ...p, subject: "source" } : p))).tier === "frozen_partly" && t7(all7.map((p) => (p.slot === "P4" ? { ...p, subject: "source" } : p))).counts.slots_bytecode === 6
      && t7(all7.slice(0, 5)).tier === "frozen_partly" && t7(all7.map((p) => ({ ...p, subject: "source" }))).tier === "frozen_partly" && t7(all7.map((p) => (p.slot === "P7" ? { ...p, adapter: other } : p))).tier === "frozen_partly");
  }
  check("hostile: all five at model level, or all five flagged, or all five stale, on a frozen program: never pure", tier("frozen", all5.map((p) => ({ ...p, subject: "model", build: null }))).tier === "frozen_partly"
    && tier("frozen", all5.map((p) => ({ ...p, flags: ["TRIVIAL"] }))).tier === "listed" && tier("frozen", all5.map((p) => ({ ...p, build: "stale" }))).tier === "listed");
  check("hostile: nothing but the frozen fact and the properties is an input of the tier (a name, a description, a claimed tier are not)", PG.tierOf({ frozen: "upgradeable", properties: [], name: "Pure farm", tier: "pure", slots: { P1: "bytecode" }, description: "all five slots proven" }, SL).tier === "listed");
  // what a frozen program still depends on
  const tokenId = Buffer.from(M.b58decode(TOKEN)), t22 = Buffer.from(M.b58decode(M.TOKEN_2022));
  check("scan: a build that names the token programs and makes cross-program calls (by symbol, or by the call's number); one that does neither", (() => {
    const a = PD.scanBuild(Buffer.concat([Buffer.from("code"), tokenId, Buffer.from("sol_invoke_signed_c"), t22])), call = Buffer.alloc(16); call[8] = 0x85; call.writeUInt32LE(0xa22b9c85, 12);
    const b = PD.scanBuild(call), c = PD.scanBuild(Buffer.concat([Buffer.from("plain code"), Buffer.alloc(64)]));
    return a.cpi && a.names.join() === `${TOKEN},${M.TOKEN_2022}` && b.cpi && b.names.length === 0 && !c.cpi && c.names.length === 0 && PD.scanBuild(Buffer.concat([so, Buffer.from(M.b58decode(addr("x")))]), [addr("x"), M.SYSTEM]).names.join() === addr("x");
  })());
  const mint = (o, owner = TOKEN) => PD.parseMint({ owner, data: mintData(o) });
  check("mint: authorities read (none, a mint authority, a freeze authority), supply and decimals", mint({}).mint_authority === null && mint({}).freeze_authority === null && mint({ mintAuthority: A }).mint_authority === A && mint({ freezeAuthority: A }).freeze_authority === A
    && mint({ supply: 77n, decimals: 9 }).supply === "77" && mint({ decimals: 9 }).decimals === 9 && mint({}).program === "token");
  check("mint: Token-2022 extensions by name (a permanent delegate, a transfer hook); a token account, a wallet, an uninitialised mint are not mints", (() => {
    const m = mint({ extensions: [[12, 32], [14, 64], [18, 64]] }, M.TOKEN_2022), un = mintData({}); un[45] = 0;
    return m.program === "token-2022" && m.extensions.join() === "permanent delegate,transfer hook,metadata pointer" && PD.parseMint({ owner: TOKEN, data: Buffer.alloc(165) }) === null && PD.parseMint({ owner: M.SYSTEM, data: mintData({}) }) === null
      && PD.parseMint({ owner: TOKEN, data: un }) === null && PD.parseMint(null) === null;
  })());
  check("tier: slot levels and counts", JSON.stringify(tier("frozen", [pr("P1"), pr("P2", { subject: "model", build: null }), pr("P2", { build: "stale" }), pr(null)]).slots) === '{"P1":"bytecode","P2":"model","P3":null,"P4":null,"P5":null}'
    && JSON.stringify(tier("frozen", [pr("P1"), pr("P2", { subject: "model", build: null }), pr("P2", { build: "stale" }), pr(null, { flags: ["TRIVIAL"] })]).counts) === '{"slots_bytecode":1,"slots_source":0,"slots":2,"bytecode":1,"source":0,"model":1,"flagged":1,"stale":1}');
  const row = (address, frozen, props, extra = {}) => { const t = PG.tierOf({ frozen, properties: props }, SL); return { address, tier_rank: t.rank, counts: t.counts, escrow: { sol: "0", lean: "0" }, listed_at: 1, ...extra }; };
  const order = (rows) => rows.slice().sort(PG.compareRows).map((r) => r.address).join();
  check("order: by tier first; a pure program with no bounty is above an upgradeable one with a large escrow", order([row("u", "upgradeable", all5, { escrow: { sol: "900000000000", lean: "0" } }), row("l", "frozen", [], { escrow: { sol: "999999999999999", lean: "0" } }), row("f", "frozen", all5.slice(2)), row("p", "frozen", all5)]) === "p,f,u,l");
  check("order: within a tier, more slots of the bytecode, then more slots, then bytecode over model, then fewer flagged; escrow only breaks a tie",
    order([row("a", "frozen", [pr("P1")]), row("b", "frozen", [pr("P1"), pr("P2")])]) === "b,a"
    && order([row("a", "frozen", [pr("P1")]), row("b", "frozen", [pr("P1"), pr("P2", { subject: "model", build: null })])]) === "b,a"
    && order([row("a", "frozen", [pr(null, { subject: "model", build: null })]), row("b", "frozen", [pr(null)])]) === "b,a"
    && order([row("a", "frozen", [pr("P1"), pr(null, { flags: ["TRIVIAL"] })]), row("b", "frozen", [pr("P1")])]) === "b,a"
    && order([row("a", "frozen", [pr("P1")], { escrow: { sol: "5", lean: "0" } }), row("b", "frozen", [pr("P1")], { escrow: { sol: "7", lean: "0" } })]) === "b,a"
    && order([row("a", "frozen", [pr("P1")], { escrow: { sol: "999", lean: "0" } }), row("b", "frozen", [pr("P1"), pr("P2")])]) === "b,a"
    && order([row("b", "frozen", [], { listed_at: 5 }), row("a", "frozen", [], { listed_at: 9 })]) === "b,a");
  // ---- a lister's texts ----
  check("listing texts: control, bidirectional and zero-width characters go, whitespace collapses, length is cut", PG.sanitise("  Lean‮ AMM​\n\tpool \u0007 ", 48) === "Lean AMM pool" && PG.sanitise("x".repeat(100), 48).length === 48 && PG.sanitise("   ", 48) === null && PG.sanitise(null, 48) === null
    && PG.sanitise("<img src=x onerror=alert(1)>", 48) === "<img src=x onerror=alert(1)>");
  const texts = (o) => throws(() => PG.listingTexts(o));
  check("listing texts: claims are refused in a name or a description (audited, safe, guaranteed, risk free, verified, official)", ["Audited farm", "100% SAFE", "guaranteed yield", "risk-free", "Risk free", "the official pool", "verified", "Certified"].every((t) => !!texts({ name: t }) && !!texts({ description: t }))
    && texts({ name: "Lean AMM", description: "A constant-product pool written in Lean." }) === null && texts({ name: "Safeguard vault" }) === null);
  check("listing texts: a name with look-alike letters (Cyrillic, full-width) is refused; plain ASCII passes", !!texts({ name: "Jup\u0456ter" }) && !!texts({ name: "\uff2a\uff55\uff50iter" }) && texts({ name: "Jupiter (v6)" }) === null);
  check("listing texts: a link must be https, with a host and no credentials; texts must be strings and not huge", !!texts({ url: "javascript:alert(1)" }) && !!texts({ url: "http://example.org" }) && !!texts({ url: "https://user:pw@example.org" }) && !!texts({ url: "https://localhost" })
    && !!texts({ url: "not a link" }) && texts({ url: "https://amm.leanclient.app/x" }) === null && !!texts({ name: { a: 1 } }) && !!texts({ description: "d".repeat(2001) }) && PG.listingTexts({ url: "" }).url === null);

  // ---- the backend: listing, facts, properties, tiers, stale ----
  const main = newWorld(), mrpc = await startFakeRpc(main);
  setProgram(main, addr("amm-program"), { so: Buffer.from("the mainnet AMM"), authority: addr("mainnet-authority"), slot: 380_000_000 }); // the same address as on devnet
  setProgram(main, addr("old-program"), { so, loader: LOADER_V2 });
  setProgram(main, addr("closed-program"), { so, closed: true });
  setAccount(main, addr("a-wallet"), { owner: M.SYSTEM, lamports: 5 });
  const data = mkdtempSync(path.join(scratch, "dir-"));
  const denv = { MAINNET_RPC_URL: mrpc.url, PROGRAMS_REFRESH: "1", PROGRAMS_TICK: "150" };
  let h = await boot({ port: 18410, farm: true, env: denv, dataDir: data });
  let ipn = 0; // (a fresh address for each call unless one is given: listings are limited per address)
  const post = (b, ip = `198.51.${100 + (++ipn >> 8)}.${ipn & 255}`) => api(h, "/api/programs", { method: "POST", headers: { "Content-Type": "application/json", "X-Real-IP": ip }, body: typeof b === "string" ? b : JSON.stringify(b) });
  const rows = async () => (await api(h, "/api/programs")).json.programs, one = async (a, c = "") => (await api(h, `/api/programs/${a}${c ? `?cluster=${c}` : ""}`)).json;
  const until = async (f, ms = 8000) => { for (const t0 = Date.now(); Date.now() - t0 < ms;) { const v = await f(); if (v) return v; await sleep(150); } return null; };
  try {
    await seed(h);
    const farm = h.farmProgram, amm = addr("amm-program"), counter = addr("counter-program");
    check("directory: empty at first, with the standard's seven slots named", (await rows()).length === 0 && Object.keys((await api(h, "/api/programs")).json.standard.slots).join() === "P1,P2,P3,P4,P5,P6,P7" && (await api(h, `/api/programs/${farm}`)).status === 404);
    // validation
    check("listing: not JSON, no address, a bad address, an unknown cluster are refused (400), another content type 415", (await post("{")).status === 400 && (await post({ cluster: "devnet" })).status === 400 && (await post({ address: "xyz", cluster: "devnet" })).status === 400
      && (await post({ address: farm, cluster: "testnet" })).status === 400 && (await post([farm])).status === 400 && (await api(h, "/api/programs", { method: "POST", headers: { "Content-Type": "text/plain" }, body: "{}" })).status === 415);
    check("listing: a wallet, a bounty account, a token account, an address with nothing are not programs (400, nothing kept)", (await post({ address: addr("a-wallet"), cluster: "mainnet-beta" })).status === 400 && (await post({ address: h.B.counter, cluster: "devnet" })).status === 400
      && (await post({ address: h.leanAcct, cluster: "devnet" })).status === 400 && /not an executable program/.test((await post({ address: addr("nothing"), cluster: "devnet" })).json.error) && (await rows()).length === 0);
    check("listing: a program of the other cluster is not found on this one", (await post({ address: farm, cluster: "mainnet-beta" })).status === 400 && (await post({ address: addr("old-program"), cluster: "devnet" })).status === 400);
    check("listing: a claim in the name, a link that is not https, a body over 4 KB are refused", (await post({ address: farm, cluster: "devnet", name: "Audited farm" })).status === 400 && (await post({ address: farm, cluster: "devnet", url: "http://x.org" })).status === 400
      && (await post({ address: farm, cluster: "devnet", description: "d".repeat(5000) })).status === 413 && (await rows()).length === 0);
    const l1 = await post({ address: farm, cluster: "devnet", name: "  Reference‮ farm\n", url: "https://farms.leanclient.app/", description: "<b>Stake</b> one token, earn another." });
    check("listing: an executable program is listed, its texts cleaned and kept as text", l1.status === 200 && l1.json.already === false && l1.json.program.name === "Reference farm" && l1.json.program.description === "<b>Stake</b> one token, earn another." && l1.json.program.url === "https://farms.leanclient.app/");
    const l2 = await post({ address: farm, cluster: "devnet", name: "Another name" });
    check("listing: listing it again changes nothing", l2.status === 200 && l2.json.already === true && l2.json.program.name === "Reference farm" && (await rows()).length === 1);
    for (const b of [{ address: amm, cluster: "devnet", name: "Lean AMM (devnet)" }, { address: counter, cluster: "devnet" }, { address: amm, cluster: "mainnet-beta", name: "Lean AMM" }, { address: addr("old-program"), cluster: "mainnet-beta" }, { address: addr("closed-program"), cluster: "mainnet-beta" }]) {
      const r = await post(b, "198.51.100.2"); if (r.status !== 200) check(`listing ${JSON.stringify(b)}`, false, r.text);
    }
    const list = await rows(), by = (a, c) => list.find((r) => r.address === a && r.cluster === c);
    // the three facts
    const F = by(farm, "devnet"), Ad = by(amm, "devnet"), Am = by(amm, "mainnet-beta"), Cn = by(counter, "devnet"), Old = by(addr("old-program"), "mainnet-beta"), Cl = by(addr("closed-program"), "mainnet-beta");
    check("facts: frozen (no authority) with the last-deploy slot and when it was read", F.facts.frozen === "frozen" && F.facts.authority === null && F.facts.last_deploy_slot === 299_000_000 && F.facts.loader === "upgradeable" && Math.abs(F.facts.read_at - Date.now() / 1000) < 60 && F.facts.read_slot > 0
      && F.facts.code_sha256 === PD.digest(FARM_SO).sha256);
    check("facts: upgradeable, with the authority's address", Ad.facts.frozen === "upgradeable" && Ad.facts.authority === addr("amm-upgrade-authority") && Am.facts.frozen === "upgradeable" && Am.facts.authority === addr("mainnet-authority") && Am.facts.last_deploy_slot === 380_000_000);
    check("facts: loader v2 is frozen; a closed program is closed", Old.facts.frozen === "frozen" && Old.facts.loader === "v2" && Cl.facts.frozen === "closed" && Cl.facts.code_sha256 === null);
    // properties and tiers
    check("tier: the frozen farm with P1..P7 proven of its bytecode is pure, first in the list", list[0].address === farm && F.tier === "pure" && F.build_match === "match" && SL7.every((s) => F.slots[s]?.level === "bytecode") && F.counts.properties === 7);
    check("tier: the devnet AMM (one custom bytecode property, upgradeable) is proven but upgradeable; the counter (frozen, nothing proven, its pinned build on chain) is listed, unproven",
      Ad.tier === "proven_upgradeable" && Ad.build_match === "match" && Ad.counts.bytecode === 1 && Ad.counts.slots === 0 && Cn.tier === "listed" && Cn.build_match === "match" && Cn.facts.frozen === "frozen" && Cn.counts.properties === 0);
    check("tier: the mainnet program at the devnet AMM's address has none of its proofs or bounties (records are the market's cluster's)", Am.tier === "listed" && Am.counts.properties === 0 && Am.open_bounties === 0 && Am.build_match === "none" && Am.records_here === false);
    // the hostile lister: a well-known name on its own program moves nothing
    const hl = await post({ address: addr("closed-program"), cluster: "mainnet-beta", name: "Jupiter", description: "The leading aggregator. All five slots proven." });
    check("hostile: a famous name and a description that claims proofs change no tier and no fact (the row is its address; its texts are returned apart)", hl.status === 200 && hl.json.already === true && Cl.tier === "listed" && Am.name === "Lean AMM" && Am.tier === "listed" && Am.counts.properties === 0
      && (await post({ address: addr("old-program"), cluster: "mainnet-beta", name: "Jupiter", tier: "pure", slots: { P1: "bytecode" }, facts: { frozen: "frozen" } })).json.program.tier === "listed");
    check("order: pure, then proven but upgradeable, then the unproven ones", list.map((r) => r.tier).join() === "pure,proven_upgradeable,listed,listed,listed,listed");
    check("bounties: open bounties and their escrow by program (the farm's seven, 0.5 SOL each; the counter's one)", F.open_bounties === 7 && F.escrow.sol === "3500000000" && Cn.open_bounties === 1 && Cn.escrow.sol === "3000000000" && Ad.open_bounties === 0);
    const fd = await one(farm);
    const p3 = fd.program.properties.find((p) => p.slot === "P3");
    const rec = (await api(h, `/api/verdicts/${p3.record}`)).json, pfr = (await api(h, `/api/verdicts/${p3.preflight}`)).json;
    check("program page: each property with its slot, level, the standard's title and its signed records (the accepted check and the preflight)", fd.program.properties.length === 7 && p3.standard === "farm-safety-v1" && p3.title === "Solvency" && p3.subject === "bytecode" && p3.build === "match" && p3.counts === true
      && rec.signed === true && rec.result === "accepted" && rec.bounty === h.B.farmP3 && pfr.kind === "preflight" && JSON.parse(pfr.record).slot === "P3" && fd.program.bounties.length === 7 && p3.sponsor_title === "Reference farm: P3");
    check("adapter: the pure row names its one adapter, and each property carries the adapter's hash and the sponsor's files in full (not the standard's own)", F.adapter === FARM_ADAPTER && fd.program.adapter === FARM_ADAPTER && p3.adapter === FARM_ADAPTER
      && p3.files.map((x) => x.path).join() === "Bounty.lean,Bounty/Adapter.lean" && /stakeVault := 3/.test(p3.files[1].text) && p3.files[1].sha256.length === 64);
    // what the frozen farm depends on, read from the chain
    const dep = await until(async () => { const d = (await one(farm)).program.depends; return d.calls.length === 2 && d.calls.every((c) => c.frozen) ? d : null; });
    check("depends: the farm's build makes cross-program calls and names SPL Token (frozen) and Token-2022 (upgradeable, with its authority); the row carries that as a warning and stays pure", !!dep && dep.cpi === true
      && dep.calls.find((c) => c.address === TOKEN).frozen === "frozen" && dep.calls.find((c) => c.address === M.TOKEN_2022).frozen === "upgradeable" && dep.calls.find((c) => c.address === M.TOKEN_2022).authority === addr("token-2022-authority")
      && dep.calls[0].known_as === "SPL Token" && (await one(farm)).program.warnings.join() === "names_upgradeable_program" && (await one(farm)).program.tier === "pure" && !!(await until(async () => (await rows())[0].warnings.join() === "names_upgradeable_program")));
    const addMint = (a, b) => api(h, `/api/programs/${a}/mints`, { method: "POST", headers: { "Content-Type": "application/json", "X-Real-IP": `198.51.99.${++ipn & 255}` }, body: JSON.stringify(b) });
    const m1 = await addMint(farm, { cluster: "devnet", mint: addr("stake-mint") }), m2 = await addMint(farm, { cluster: "devnet", mint: addr("reward-mint") });
    check("mints: a mint named for a program is read: its freeze authority, its mint authority, the token program; twice is once", m1.status === 200 && m2.status === 200 && m2.json.program.depends.mints.length === 2
      && m2.json.program.depends.mints[0].freeze_authority === addr("a-freezer") && m2.json.program.depends.mints[0].mint_authority === null && m2.json.program.depends.mints[1].freeze_authority === null && m2.json.program.depends.mints[0].program === "token"
      && (await addMint(farm, { cluster: "devnet", mint: addr("stake-mint") })).json.already === true && (await one(farm)).program.depends.mints.length === 2);
    check("mints: a wallet, a program, a token account are not mints (400); a program that is not listed has none (404)", (await addMint(farm, { cluster: "devnet", mint: addr("sponsor-1") })).status === 400 && (await addMint(farm, { cluster: "devnet", mint: farm })).status === 400
      && (await addMint(farm, { cluster: "devnet", mint: h.leanAcct })).status === 400 && (await addMint(addr("nobody"), { cluster: "devnet", mint: addr("stake-mint") })).status === 404 && (await addMint(farm, { cluster: "devnet", mint: "x" })).status === 400);
    check("mints: naming a mint moves no tier and puts no warning on the row (that the program uses it is the namer's word)", (await one(farm)).program.tier === "pure" && (await one(farm)).program.warnings.join() === "names_upgradeable_program");
    const ad = await one(amm);
    check("program page: an address listed on both clusters: mainnet by default, the other named; ?cluster= picks", ad.program.cluster === "mainnet-beta" && ad.also.join() === "devnet" && (await one(amm, "devnet")).program.cluster === "devnet" && (await one(amm, "devnet")).program.properties[0].title === "A swap never lowers k"
      && (await one(amm, "devnet")).program.properties[0].slot === null && (await one(amm, "devnet")).program.properties[0].flags.join() === "UNMODELLED_SYSCALL:0x9377323c,NO_SANITY");
    // a package that names the standard without the checker's tag gets no slot
    {
      const w2 = await buildWorld(undefined, { farm: true }); void w2;
      const prop = (await one(counter)).program;
      check("standard: a program with no accepted record has no slot", SL7.every((s) => prop.slots[s] === null));
    }
    // stale: the AMM is upgraded on devnet
    const before = (await one(amm, "devnet")).program.facts;
    setProgram(h.w, amm, { so: Buffer.concat([PACKAGES.amm["program.so"], Buffer.from(" upgraded")]), authority: addr("amm-upgrade-authority"), slot: 300_500_000 });
    const st = await until(async () => { const p = (await one(amm, "devnet")).program; return p.facts.last_deploy_slot === 300_500_000 ? p : null; });
    check("stale: after an upgrade the next reading has the new slot and code, the property is stale and no longer counts, and the row falls to listed, unproven", !!st && st.facts.code_sha256 !== before.code_sha256 && st.properties[0].build === "stale" && st.properties[0].counts === false
      && st.build_match === "stale" && st.tier === "listed" && st.counts.stale === 1 && st.facts.code_changed_at >= before.read_at);
    check("stale: the mainnet row of that address is untouched, and the farm is still pure", (await one(amm, "mainnet-beta")).program.facts.last_deploy_slot === 380_000_000 && (await one(farm)).program.tier === "pure");
    // the authority is given up: frozen, though its proofs are still stale
    setProgram(h.w, amm, { so: Buffer.concat([PACKAGES.amm["program.so"], Buffer.from(" upgraded")]), authority: null, slot: 300_500_000 });
    check("facts: when the authority is given up the next reading says frozen", !!(await until(async () => (await one(amm, "devnet")).program.facts.frozen === "frozen")));
    // a frozen program's code that was never the pinned build
    setProgram(h.w, farm, { so: Buffer.concat([FARM_SO, Buffer.from("!")]), authority: null, slot: 299_000_001 });
    const fs = await until(async () => { const p = (await one(farm)).program; return p.tier !== "pure" ? p : null; });
    check("hostile: a frozen program with other code than the proofs' build (clean proofs, a drain on chain) is not pure: every slot stale, the row listed, unproven", !!fs && fs.tier === "listed" && fs.properties.every((p) => p.build === "stale") && fs.facts.frozen === "frozen");
    setProgram(h.w, farm, { so: FARM_SO, authority: null, slot: 299_000_002 });
    check("stale: and pure again once the chain runs that build", !!(await until(async () => (await one(farm)).program.tier === "pure")));
    // a closed program
    setProgram(h.w, counter, { so, closed: true });
    check("facts: a program closed after listing reads closed", !!(await until(async () => (await one(counter)).program.facts.frozen === "closed")));
    // limits, the owner's hand, CORS
    let last = 200; for (let i = 0; i < 9; i++) last = (await post({ address: addr(`nothing-${i}`), cluster: "devnet" }, "198.51.100.77")).status;
    check("listing: the ninth attempt in ten minutes from one address is refused (429)", last === 429 && (await post({ address: farm, cluster: "devnet" }, "198.51.100.78")).status === 200);
    setAccount(h.w, addr("stake-mint"), { owner: TOKEN, lamports: 1_461_600, data: mintData({ freezeAuthority: null }) });
    check("mints: read again on the timer (the freeze authority given up shows at the next reading)", !!(await until(async () => (await one(farm)).program.depends.mints[0].freeze_authority === null)));
    const set = (b, hd = auth) => api(h, "/internal/programs", { method: "PUT", headers: { ...hd, "Content-Type": "application/json" }, body: JSON.stringify(b) });
    check("owner: hiding a row needs the bearer token; hidden, it is off the list and cannot be listed again; shown again, it is back", (await set({ address: amm, cluster: "mainnet-beta", hidden: true }, {})).status === 404
      && (await set({ address: amm, cluster: "mainnet-beta", hidden: true })).status === 200 && !(await rows()).some((r) => r.address === amm && r.cluster === "mainnet-beta") && (await one(amm)).program.cluster === "devnet"
      && (await post({ address: amm, cluster: "mainnet-beta" }, "198.51.100.79")).status === 403 && (await set({ address: amm, cluster: "mainnet-beta", hidden: false, name: "Lean AMM (mainnet)" })).status === 200
      && (await one(amm, "mainnet-beta")).program.name === "Lean AMM (mainnet)");
    const cors = async (o) => (await fetch(h.base + "/api/programs", { headers: { Origin: o } })).headers.get("access-control-allow-origin");
    check("CORS: farms.leanclient.app, proofs.leanclient.app and the vercel.app name are allowed, another site is not", (await cors("https://farms.leanclient.app")) === "https://farms.leanclient.app" && (await cors("https://proofs.leanclient.app")) === "https://proofs.leanclient.app"
      && (await cors("https://lean-proof-market.vercel.app")) === "https://lean-proof-market.vercel.app" && (await cors("https://evil.example")) === null);
    const n = (await rows()).length;
    // a restart from the volume
    h.child.kill(); await sleep(300);
    h = { ...h, ...(await boot({ port: 18411, env: denv, dataDir: data, world: h })), rpc: h.rpc };
    const back = await rows();
    check("restart: the named mints come back too", (await one(farm)).program.depends.mints.map((x) => x.address).join() === `${addr("stake-mint")},${addr("reward-mint")}`);
    check("restart: the listings, the owner's changes and the last facts read come back from the volume", back.length === n && back[0].address === farm && back[0].tier === "pure" && back.find((r) => r.address === amm && r.cluster === "mainnet-beta").name === "Lean AMM (mainnet)"
      && back.find((r) => r.address === counter).facts.frozen === "closed");
  } finally { h.child.kill(); h.rpc.server.close(); mrpc.server.close(); }

  // ---- a hostile project's records, one at a time: none makes a frozen program pure ----
  let port = 18420;
  for (const [hostile, want, why] of [["adapter", "frozen_partly", "P5 proven with another adapter than P1..P4"], ["trivial", "frozen_partly", "P4's statement flagged TRIVIAL by the preflight"],
    ["standard", "frozen_partly", "P3's record tagged with another standard"], ["model", "frozen_partly", "P2 proven at model level only"],
    ["source", "frozen_partly", "all seven slots proven of the Lean source, the pinned build on chain"], ["nolevel", "frozen_partly", "P1's tag carries no level"],
    ["superseded", "listed", "all seven are source-level statements of a superseded standard: kept on the page, no evidence for the row"]]) {
    const x = await boot({ port: port++, farm: true, hostile, env: denv });
    try {
      await seed(x);
      const r = await api(x, "/api/programs", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ address: x.farmProgram, cluster: "devnet", name: "Reference farm" }) });
      const p = r.json?.program;
      check(`hostile: ${why}: the frozen farm is not pure (${want})`, r.status === 200 && p.tier === want && p.adapter === null && p.facts.frozen === "frozen" && p.build_match === "match"
        && (hostile !== "adapter" || (p.adapters_differ === true && p.warnings.includes("slots_with_different_adapters") && p.counts.slots_bytecode === 7))
        && (hostile !== "trivial" || (p.slots.P4 === null && p.properties.find((q) => q.slot === "P4").counts === false))
        && (hostile !== "standard" || (p.slots.P3 === null && p.properties.some((q) => q.slot === null && q.sponsor_title === "Reference farm: P3")))
        && (hostile !== "model" || (p.slots.P2.level === "model" && p.counts.slots_bytecode === 6))
        && (hostile !== "source" || (Object.values(p.slots).every((v) => v.level === "source") && p.counts.slots_bytecode === 0 && p.counts.slots_source === 7 && p.counts.slots === 7 && p.counts.bytecode === 0
          && p.properties.every((q) => q.subject === "source" && q.build === "match" && q.counts === true)))
        && (hostile !== "superseded" || (Object.values(p.slots).every((v) => v === null) && p.counts.slots === 0 && p.counts.bytecode === 0 && p.counts.source === 0 && p.counts.properties === 0 && p.counts.superseded === 7
          && p.properties.length === 7 && p.properties.every((q) => q.slot === null && q.counts === false && q.subject === "source" && q.superseded?.standard === "farm-safety-v0" && /superseded/.test(q.title))))
        && (hostile !== "nolevel" || (p.slots.P1 === null && p.counts.slots_bytecode === 6 && p.properties.some((q) => q.slot === null && q.sponsor_title === "Reference farm: P1"))), JSON.stringify([p?.tier, p?.slots, p?.warnings]));
    } finally { x.child.kill(); x.rpc.server.close(); }
  }
  {
    // statements for a program on the other cluster (bounty.json: mainnet-beta): the bounties and the records are
    // the market's (devnet), the properties are the mainnet program's, and its build is compared with mainnet's chain
    const { FARM_SO } = await import("./world.mjs");
    const { startFakeRpc } = await import("./fake-rpc.mjs");
    const main = newWorld(), mrpc2 = await startFakeRpc(main);
    const x = await boot({ port: port++, farm: true, hostile: "mainnet", env: { ...denv, MAINNET_RPC_URL: mrpc2.url } });
    try {
      await seed(x);
      setProgram(main, x.farmProgram, { so: FARM_SO, authority: null, slot: 381_000_000 });
      const list = (cluster) => api(x, "/api/programs", { method: "POST", headers: { "Content-Type": "application/json", "X-Real-IP": "203.0.113.77" }, body: JSON.stringify({ address: x.farmProgram, cluster }) });
      const mr = await list("mainnet-beta"); if (!mr.json?.program) console.log("mainnet listing:", mr.status, mr.text?.slice(0, 300)); const m = mr.json?.program, d = (await list("devnet")).json?.program;
      check("mainnet statements: the mainnet program has the seven properties, its build matched against mainnet's chain (pure, on the fixture); the same address on devnet, running the same build, has none of them",
        m?.tier === "pure" && m.build_match === "match" && m.counts.slots_bytecode === 7 && m.open_bounties === 7 && m.records_here === true && m.properties.every((q) => q.build === "match")
        && d?.tier === "listed" && d.counts.properties === 0 && d.open_bounties === 0 && d.facts.frozen === "frozen", JSON.stringify([m?.tier, m?.build_match, m?.counts, d?.tier, d?.counts]));
      setProgram(main, x.farmProgram, { so: Buffer.from("another build on mainnet ".repeat(60)), authority: null, slot: 381_000_500 });
      let stale = null; for (let i = 0; i < 60 && stale?.build_match !== "stale"; i++) { await new Promise((r) => setTimeout(r, 250)); stale = (await api(x, `/api/programs/${x.farmProgram}?cluster=mainnet-beta`)).json?.program; }
      check("mainnet statements: when the code on mainnet is another build, the proofs are stale and the row unproven", stale?.build_match === "stale" && stale.tier === "listed", JSON.stringify([stale?.tier, stale?.build_match]));
    } finally { x.child.kill(); x.rpc.server.close(); mrpc2.server.close(); }
  }
}

// ------------------------------------------------------------------ the stalling fix: refused records
{
  // a revealed submission from a wallet that is not listed is refused REFUSE_AFTER after its Submit (a signed record
  // that resolves its index), so the accepted one after it can be awarded; the watchdog tells of it
  const a = await boot({ port: 18420, reveal: 2, env: { ALLOW_LIST: "", REFUSE_AFTER: "2", REFUSE_MARGIN: "0" } });
  try {
    const listed = keyOf("listed-wallet"), other = keyOf("unlisted-wallet"), ck = checker(), A = checkerApi(a.base, TOKEN), counter = a.pk.counter, bounty = a.B.counter;
    const hdr = { ...auth, "Content-Type": "application/json" };
    await api(a, "/internal/allow", { method: "PUT", headers: hdr, body: JSON.stringify({ wallets: [listed.publicKey] }) });
    await api(a, "/api/statements", { method: "POST", headers: { "Content-Type": "application/gzip", "X-Wallet": listed.publicKey, "X-Signature": M.b58encode(listed.sign(M.uploadMessage("devnet", counter.statementHash))) }, body: counter.gz });
    const T = Math.floor(Date.now() / 1000);
    const subsOf = { 0: a.subs["counter:0"], 1: a.subs["counter:1"], 2: a.subs["counter:2"] };
    const commit = (prover, payee, archive, index) => { subsOf[index] = { payee, commitment: M.hex(M.commitment(bounty, payee, H(archive))), archive };
      addTx(a.w, { ixs: [M.submit({ market: a.market, prover, bounty, payee, commitment: subsOf[index].commitment })], payer: prover, time: T, logs: submitLogs(a.market, index) }); };
    const arcA = archiveOf("refuse-a"), arcB = archiveOf("refuse-b");
    commit(other.publicKey, addr("payee-o"), arcA, 3);
    commit(listed.publicKey, addr("payee-l"), arcB, 4);
    const up3 = await api(a, `/api/submissions/${bounty}/3/archive`, gz(arcA)), up4 = await api(a, `/api/submissions/${bounty}/4/archive`, gz(arcB));
    const sub = async (index) => (await api(a, `/api/bounties/${bounty}`)).json.submission_list[index];
    const s3 = await sub(3);
    check("refusals: /api/config publishes refuse_after; the waiting submission says when it will be refused", (await api(a, "/api/config")).json.refuse_after === 2 && up3.status === 200 && up4.status === 200
      && s3.status === "waiting" && s3.refuse_at === T + 2 && (await sub(4)).refuse_at === null, JSON.stringify(s3));
    // the checker's side: every job the backend hands out, kept by (kind, index)
    const held = new Map();
    const take = async () => { for (const role of ["sign", "build"]) for (const j of await A.jobs(role, 20)) if (j.type === "check" && j.bounty === bounty) held.set(`${role}:${j.index}`, j); };
    await take();
    check("refusals: before refuse_after the backend asks for none", ![...held.values()].some((j) => j.refuse));
    const rec = (index, result, reason, t, archive = "") => ck.signRec({ v: 1, kind: "check", cluster: "devnet", market: a.market, config: a.config, bounty, index, commitment: subsOf[index].commitment, payee: subsOf[index].payee,
      archive_sha256: archive, statement_hash: counter.statementHash, env_hash: ENV_HASH, build_hash: counter.buildHash ?? "", result, reason, tools: {}, export_sha256: "", log_sha256: "", started: t, finished: t + 4, checker_commit: "c0ffee1" });
    const post = (job, r) => A.postResult(job.id, { record: JSON.parse(r.text), verdict_hash: r.hash, signature: r.signature, checker: ck.key.publicKey });
    for (let i = 0; i < 40 && !(held.has("sign:3") && [0, 1, 2].every((k) => held.has(`sign:${k}`))); i++) { await sleep(250); await take(); }
    const j3 = held.get("sign:3");
    check("refusals: after refuse_after a job asks the signer for the refusal of the unlisted wallet's submission (its archive and receipt with it), and of no other", !!j3 && j3.refuse === true && j3.archive_sha256 === H(arcA) && !!j3.upload_receipt
      && [...held.values()].filter((j) => j.refuse).length === 1, JSON.stringify(j3));
    for (const k of [0, 1, 2]) await post(held.get(`sign:${k}`), rec(k, "lapsed", "not uploaded within R", T));
    await A.postExport(held.get("build:4").id, { exitCode: 0, log: Buffer.from("built"), exp: Buffer.from("export refuse-b") });
    for (let i = 0; i < 20 && !held.has("sign:4"); i++) { await sleep(200); await take(); }
    const acc = rec(4, "accepted", "", T + 1, H(arcB));
    await post(held.get("sign:4"), acc);
    check("refusals: the listed wallet's submission is accepted; the one before it still waits", (await sub(4)).status === "accepted" && (await sub(3)).status === "waiting");
    const watch = (...more) => new Promise((resolve) => {
      const c = spawn(process.execPath, [path.join(here, "../../scripts/watch.mjs"), "--rpc", a.rpc.url, "--api", a.base, "--market", a.market, "--config", a.config, "--once", "--from", String(T), "--skew", "0", ...more]); // (the fixture's earlier awards have no records in this backend)
      let stdout = ""; c.stdout.on("data", (x) => (stdout += x)); c.stderr.on("data", (x) => (stdout += x));
      c.on("close", (status) => resolve({ status, stdout }));
    });
    const awardAt = (time) => {
      addTx(a.w, { ixs: [M.award({ market: a.market, checker: ck.key.publicKey, config: a.config, bounty, payee: subsOf[4].payee, index: 4, commitment: subsOf[4].commitment, verdictHash: acc.hash })], payer: ck.key.publicKey, time });
      const x = a.w.accounts.get(bounty); x.data = Buffer.from(encodeBounty({ ...M.decodeBounty(x.data), state: M.AWARDED, winner: subsOf[4].payee, commitment: subsOf[4].commitment, verdictHash: acc.hash, awardTime: Math.floor(Date.now() / 1000), awardIndex: 4 }));
    };
    // an Award made while the lower index is unresolved (what the signer never does)
    awardAt(T + 3);
    const w1 = await watch();
    check("watchdog: an Award over an unresolved lower index: ALERT, Veto instruction, exit 1", w1.status === 1 && /ALERT .*index 4 .*lower index 3 is unresolved/.test(w1.stdout) && /veto window open/.test(w1.stdout), w1.stdout);
    const refused = rec(3, "refused", "not-invited", T + 4, H(arcA));
    await post(j3, refused);
    const v3 = await sub(3);
    check("refusals: the refused submission shows as refused, with its reason and its record, from the moment the record is in", v3.status === "refused" && v3.verdict.reason === "not-invited" && v3.verdict.hash === refused.hash && v3.waiting === null && v3.refuse_at === null
      && (await api(a, `/api/verdicts/${refused.hash}`)).json.record === refused.text, JSON.stringify(v3));
    const w2 = await watch();
    check("watchdog: a refusal signed only after the Award does not mend it: ALERT, exit 1", w2.status === 1 && /lower index 3 was refused only after the Award/.test(w2.stdout), w2.stdout);
    // vetoed, and awarded again now that the refusal is published
    addTx(a.w, { ixs: [M.veto({ market: a.market, admin: M.decodeConfig(a.w.accounts.get(a.config).data).admin, config: a.config, bounty })], payer: addr("admin"), time: T + 10 });
    awardAt(T + 20);
    const w3 = await watch();
    check("watchdog: an Award over a refused lower index: WARNING with the reason and the record, the Veto instruction while the window is open, exit 3; the vetoed one a NOTICE",
      w3.status === 3 && new RegExp(`WARNING +Award of bounty ${bounty} index 4 .*lower index 3 was refused \\(not-invited; record ${refused.hash}\\): review`).test(w3.stdout) && /veto window open/.test(w3.stdout)
      && /NOTICE .*vetoed since/.test(w3.stdout) && !/ALERT /.test(w3.stdout), w3.stdout);
    const w4 = await watch("--refuse-after", "100000");
    check("watchdog: a refused record signed before a refusal may be: ALERT, exit 1", w4.status === 1 && new RegExp(`ALERT +refused record ${refused.hash} .*before the 100000 s a refusal must wait`).test(w4.stdout), w4.stdout);
    // a restart keeps the refusal's job from being made twice; a wallet invited meanwhile gets no refusal
    a.child.kill(); await sleep(300);
    const a2 = await boot({ port: 18421, world: a, dataDir: a.data, reveal: 2, env: { ALLOW_LIST: "", REFUSE_AFTER: "2", REFUSE_MARGIN: "0" } });
    try {
      const again = (await api(a2, "/internal/jobs?role=sign&limit=50", { headers: auth })).json.jobs;
      check("refusals: after a restart no second refusal job, and the status stays", !again.some((j) => j.refuse) && (await api(a2, `/api/bounties/${bounty}`)).json.submission_list[3].status === "refused");
    } finally { a2.stop(); }
  } finally { a.stop(); }
  // a wallet invited before the signer took the refusal job: the job is not handed out, its check job is made
  const b = await boot({ port: 18422, reveal: 2, env: { ALLOW_LIST: "", REFUSE_AFTER: "2", REFUSE_MARGIN: "0" } });
  try {
    const listed = keyOf("listed-wallet"), late = keyOf("listed-later"), counter = b.pk.counter, bounty = b.B.counter, hdr = { ...auth, "Content-Type": "application/json" };
    const put = (wallets) => api(b, "/internal/allow", { method: "PUT", headers: hdr, body: JSON.stringify({ wallets }) });
    await put([listed.publicKey]);
    await api(b, "/api/statements", { method: "POST", headers: { "Content-Type": "application/gzip", "X-Wallet": listed.publicKey, "X-Signature": M.b58encode(listed.sign(M.uploadMessage("devnet", counter.statementHash))) }, body: counter.gz });
    const arc = archiveOf("refuse-c"), payee = addr("payee-n");
    addTx(b.w, { ixs: [M.submit({ market: b.market, prover: late.publicKey, bounty, payee, commitment: M.hex(M.commitment(bounty, payee, H(arc))) })], payer: late.publicKey, time: Math.floor(Date.now() / 1000), logs: submitLogs(b.market, 3) });
    await api(b, `/api/submissions/${bounty}/3/archive`, gz(arc));
    await sleep(3200);
    await put([listed.publicKey, late.publicKey]);
    const sign = (await api(b, "/internal/jobs?role=sign&limit=50", { headers: auth })).json.jobs, build = (await api(b, "/internal/jobs?role=build&limit=50", { headers: auth })).json.jobs;
    check("refusals: a wallet listed before the signer took its refusal job is checked instead", !sign.some((j) => j.refuse) && build.some((j) => j.index === 3 && j.bounty === bounty), JSON.stringify([sign.length, build.map((j) => j.index)]));
  } finally { b.stop(); }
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
    // the third red team's M3: a SetConfig naming another admin or checker is an ALERT (exit 1) with what cancels it;
    // one that keeps the keys is a NOTICE; the Veto instruction names the admin in force now (a handover that came due)
    const cfgAcct = w.w.accounts.get(w.config), cf = M.decodeConfig(cfgAcct.data), t0 = Math.floor(Date.now() / 1000);
    const setCfg = (newAdmin, checker, time) => addTx(w.w, { ixs: [M.setConfig({ market: w.market, admin: cf.admin, config: w.config, newAdmin, checker, feeVault: cf.feeVault, delay: cf.delay, grace: cf.grace, minSol: 0, minLean: 0, term: 7776000 })], payer: cf.admin, time });
    setCfg(cf.admin, cf.checker, t0 - 20);
    const r3 = await run();
    check("watchdog: a SetConfig that keeps the admin and the checker: a NOTICE, not an alert", /NOTICE +SetConfig .*the keys in force kept/.test(r3.stdout) && !/ALERT +SetConfig/.test(r3.stdout), r3.stdout);
    setCfg(addr("thief-admin"), addr("thief-checker"), t0 - 10);
    cfgAcct.data = Buffer.from(encodeConfig({ ...cf, nextAdmin: addr("handed-over-admin"), adminFrom: t0 - 5 }));
    const r4 = await run();
    check("watchdog: a SetConfig naming another admin and checker: ALERT, exit 1, with the admin in force that signed it and what cancels it; the Veto instruction names the admin in force now (the handover come due)",
      r4.status === 1 && new RegExp(`ALERT +SetConfig .* names a new admin ${addr("thief-admin")} \\(the admin in force, ${cf.admin}, signed it\\) and a new checker ${addr("thief-checker")} \\(in force then: ${cf.checker}[,)]`).test(r4.stdout)
      && /cancels both/.test(r4.stdout) && new RegExp(`the admin in force \\(${addr("handed-over-admin")}\\) can sign`).test(r4.stdout) && new RegExp(`"pubkey":"${addr("handed-over-admin")}","isSigner":true`).test(r4.stdout), r4.stdout);
  } finally { w.stop(); }
}

console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
