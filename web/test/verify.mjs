// node web/test/verify.mjs: what the page checks for itself and every transaction it builds (web/src/verify.js,
// DESIGN.md §10.11), against a backend that lies and nodes that lie or are silent. The chain is a map of account
// images made with the tests' encoders; the "API" is whatever the attacker likes. The second red team's findings
// (/home/ubuntu/vaults-redteam2/web/lying-backend.mjs: A1 to A5, B1, B2, C1, D1) are here with the opposite outcome.
import { readFileSync } from "node:fs";
import { createPrivateKey, sign } from "node:crypto";
import * as M from "../src/market.js";
import * as V from "../src/verify.js";
import { descriptorHash } from "../src/standard.js";
import { encodeBounty, encodeConfig, encodeReceipt } from "../../server/test/encode.mjs";

let passed = 0, failed = 0;
const check = (what, ok, detail = "") => { ok ? passed++ : failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${!ok && detail ? ` (${detail})` : ""}`); };
const addr = (n) => M.b58encode(M.sha256(new TextEncoder().encode(`verify-test:${n}`)));
const H = (s) => M.hex(M.sha256(new TextEncoder().encode(s)));
const NOW = 1_900_000_000;
const market = addr("market"), config = addr("config"), mint = addr("lean-mint"), evil = addr("evil-program"), evilConfig = addr("evil-config");
const pins = { devnet: { program: market, config, mint }, "mainnet-beta": null };
const pin = { market, config, mint };
const chain = new Map();
const read = async (list) => list.map((a) => chain.get(a) ?? null);
// the checker: a real ed25519 key, so that its records' signatures can be checked as the page checks them
const seed = M.sha256(new TextEncoder().encode("checker-seed")), ckKey = createPrivateKey({ key: Buffer.concat([Buffer.from("302e020100300506032b657004220420", "hex"), Buffer.from(seed)]), format: "der", type: "pkcs8" });
const checker = M.b58encode((await import("node:crypto")).createPublicKey(ckKey).export({ format: "der", type: "spki" }).subarray(12));
const signRecord = (text, key = ckKey) => M.b58encode(sign(null, Buffer.concat([Buffer.from([0xff]), Buffer.from("lean-proof-market verdict v1\n"), Buffer.from(M.sha256(new TextEncoder().encode(text)))]), key));
const feeVault = addr("fee-vault"), [canonBase, canonBump] = M.canonBase(config, market);
const configImage = (f = {}) => encodeConfig({ admin: addr("admin"), checker, feeVault, leanMint: mint, delay: 172800, grace: 604800, minSol: 10_000_000, minLean: 1_000_000, term: 7776000, canonBase, canonBump, ...f });
chain.set(config, { owner: market, lamports: 2_951_040n, data: configImage() });
const put = (address, fields, owner = market, lamports = 4_120_320n + 5_000_000_000n) => chain.set(address, { owner, lamports, data: encodeBounty({ expiry: NOW + 86400, grace: 900, delay: 60, config, feeVault: fields.kind === M.LEAN ? null : feeVault, ...fields }) });
const tokenAcct = (owner, amount = 0n, m = mint) => { const d = new Uint8Array(170); d.set(M.key(m), 0); d.set(M.key(owner), 32); new DataView(d.buffer).setBigUint64(64, BigInt(amount), true); d[108] = 1; return { owner: M.TOKEN_2022, lamports: 2_074_080n, data: d }; };
const wallet = (lamports = 10n ** 9n) => ({ owner: M.SYSTEM, lamports, data: new Uint8Array(0) });
const keysOf = (ix) => ix.keys.map((k) => k.pubkey);
const refused = async (what, p, want) => { try { const r = await p; check(what, false, `it was built: ${JSON.stringify(r.ixs?.map((i) => i.programId))}`); } catch (e) { check(what, want.test(e.message), e.message); } };
/** Nothing in these instructions is one of the attacker's values. */
const clean = (ixs, bad) => ixs.every((i) => !bad.includes(i.programId) && i.keys.every((k) => !bad.includes(k.pubkey)));

// the hard statement X (a package of three files and a pinned build) and its canonical vault; a trivial statement T
const files = [{ path: "Bounty.lean", text: "def Bounty.Target : Prop := Hard", sha256: null }, { path: "bounty.json", text: JSON.stringify({ version: 1, title: "X: no user can lose principal", campaign: "farm-safety" }), sha256: null }, { path: "program.so", sha256: H("the program's bytes"), size: 16000 }];
for (const f of files) if (f.text != null) f.sha256 = H(f.text);
const X = { programId: addr("program"), buildHash: files[2].sha256, statementHash: H(files.map((f) => `${f.sha256}  ${f.path}\n`).join("")), envHash: H("env") };
const T = { programId: null, buildHash: null, statementHash: H("theorem trivial : True"), envHash: H("env") };
const sponsor = addr("sponsor"), attacker = addr("attacker"), me = addr("me"), receipt = addr("receipt");
const canonX = M.canonicalBounty({ market, config, kind: M.SOL, ...X }).address;
put(canonX, { sponsor, ...X });
const apiView = (address, s, more = {}) => ({ address, kind: "sol", sponsor, program_id: s.programId, build_hash: s.buildHash, statement_hash: s.statementHash, env_hash: s.envHash, expiry: NOW + 86400, grace: 900, delay: 60, ...more });
const fund = (address, claim, over = {}) => V.fundTx({ read, pin, address, claim, contributor: me, receipt, amount: 1_000_000_000n, now: NOW, ...over });
const one = async (address, claim) => (await V.verifyBounties({ read, market, config, items: [{ address, claim }] })).get(address);

// ---------------------------------------------------------------- the honest case
{
  const v = await one(canonX, apiView(canonX, X, { canonical: true }));
  check("an honest backend: the account is the market's bounty, every field shown is the chain's, and the address is the statement's canonical one", v.ok && v.canonical && v.onchain.statementHash === X.statementHash && v.onchain.programId === X.programId, v.problems.join("; "));
  const f = await fund(canonX, apiView(canonX, X, { canonical: true }));
  check("an honest backend: Contribute is built to the pinned market, the bounty read from the chain and the pinned config, with the receipt's account made first", f.ixs.length === 2 && f.ixs[1].programId === market && keysOf(f.ixs[1])[1] === canonX && keysOf(f.ixs[1])[3] === config && f.newReceipt && f.canonical
    && f.ixs[0].programId === M.SYSTEM && M.b58encode(f.ixs[0].data.slice(20, 52)) === market);
  const sf = V.checkStatementFiles(files, v.onchain);
  check("the files shown hash to the statement on chain and pin its build; the title is the package's own (bounty.json, which the hash covers)", sf.ok && sf.meta.title === "X: no user can lose principal");
  check("canonicalBounty has no bump: one address a statement (the same from the config's recorded base)", M.canonicalBounty({ market, config, kind: M.SOL, ...X }).bump === undefined && M.decodeConfig(chain.get(config).data).canonBase === canonBase);
}
// ---------------------------------------------------------------- 1. the look-alike page (first red team's F5)
const fake = addr("attacker-bounty");
put(fake, { sponsor: attacker, ...T });
{
  const claim = apiView(fake, X, { canonical: true });
  const v = await one(fake, claim);
  check("a look-alike page (X's statement shown over a bounty whose statement on chain is trivial): refused, with the chain's own hashes to show", !v.ok && !v.canonical && v.onchain.statementHash === T.statementHash
    && v.problems.some((p) => /statement hash/.test(p)) && v.problems.some((p) => /sponsor/.test(p)) && v.problems.some((p) => /canonical/.test(p)), v.problems.join("; "));
  await refused("a look-alike page: no Contribute is built", fund(fake, claim), /not what the page showed.*statement hash/);
  const half = apiView(fake, T, { sponsor: attacker, canonical: true });
  const v2 = await one(fake, half);
  check("a bounty called canonical that is not at the address its on-chain statement derives: no canonical chip, refused", !v2.ok && !v2.canonical && v2.problems.length === 1 && /canonical/.test(v2.problems[0]));
  await refused("…and no Contribute is built for it", fund(fake, half), /canonical/);
  const honest = await one(fake, apiView(fake, T, { sponsor: attacker, canonical: false }));
  check("the same bounty shown as what it is (a custom bounty for T) passes: the page shows T's hashes", honest.ok && !honest.canonical);
  check("X's files served for it: they do not hash to the statement on chain", !V.checkStatementFiles(files, honest.onchain).ok && V.checkStatementFiles(files, honest.onchain).meta === null);
  const edited = files.map((f) => (f.path === "Bounty.lean" ? { ...f, text: "def Bounty.Target : Prop := True" } : f));
  const vx = await one(canonX, apiView(canonX, X));
  check("X's vault with a file's text changed in transit: the text shown is not the file the hash covers", !V.checkStatementFiles(edited, vx.onchain).ok && V.checkStatementFiles(edited, vx.onchain).problems.some((p) => /Bounty\.lean/.test(p)));
  check("X's vault with a file left out of the list: the files are not the statement", !V.checkStatementFiles(files.slice(0, 2), vx.onchain).ok);
}
// ---------------------------------------------------------------- 2. the attacker's own program, config, mint
{
  const a = M.canonicalBounty({ market: evil, config: evilConfig, kind: M.SOL, ...X }).address;
  put(a, { sponsor, config: evilConfig, ...X }, evil);
  const claim = apiView(a, X, { canonical: true });
  const v = await one(a, claim);
  check("a bounty of another program (a clone of the market): refused", !v.ok && v.onchain === null && /not to the market program/.test(v.problems[0]));
  await refused("…no Contribute is built", fund(a, claim), /market program/);
  const p = V.pinnedMarket(pins, "devnet", { cluster: "devnet", market_program: evil, config: evilConfig, markets: { devnet: { market_program: evil, config: evilConfig } } });
  check("a backend that names another market program in /api/config: the page keeps its pinned one and says so", p.market === market && p.config === config && p.mint === mint && /pinned/.test(p.problem));
  check("a backend that names another $LEAN mint: the page keeps its pinned one and says so", /mint/.test(V.pinnedMarket(pins, "devnet", { cluster: "devnet", market_program: market, config, lean_mint: addr("attacker-mint") }).problem));
  const ok = V.pinnedMarket(pins, "devnet", { cluster: "devnet", market_program: market, config, lean_mint: mint });
  check("a backend that names the pinned market: no problem; a cluster with no pin has no market, whatever the backend says; a pin without a mint is no pin", ok.problem === null
    && V.pinnedMarket(pins, "mainnet-beta", { markets: { "mainnet-beta": { market_program: evil, config: evilConfig } } }).market === null && V.pinnedMarket({ devnet: { program: market, config } }, "devnet", {}).market === null);
  const b2 = addr("other-config-bounty");
  put(b2, { sponsor, config: evilConfig, ...X });
  check("a bounty of the real program under another config (another checker): refused", !(await one(b2, apiView(b2, X))).ok);
  // the pinned config account itself must be what the pins say
  const good = chain.get(config);
  chain.set(config, { ...good, data: configImage({ leanMint: addr("attacker-mint") }) });
  await refused("the config on chain names another mint than the pin: nothing is built", fund(canonX, apiView(canonX, X)), /pinned to/);
  chain.set(config, { ...good, owner: evil });
  await refused("the config account belongs to another program: nothing is built", fund(canonX, apiView(canonX, X)), /pinned market program/);
  chain.set(config, { ...good, data: encodeConfig({ v2: true, admin: addr("admin"), checker, feeVault, leanMint: mint, delay: 60, grace: 900 }) });
  await refused("the config account is a superseded program's layout: nothing is built", fund(canonX, apiView(canonX, X)), /not a config/);
  chain.set(config, good);
  await refused("no pin for the cluster: nothing is built, whatever is on chain", V.fundTx({ read, pin: { market: null, config: null, mint: null }, address: canonX, claim: {}, contributor: me, receipt, amount: 1n, now: NOW }), /no market is pinned/);
}
// ---------------------------------------------------------------- 3. the terms (red team 2: B1, B2)
{
  const a = addr("long-bounty");
  put(a, { sponsor, ...X, expiry: NOW + 63_158_400 - 10, grace: 7_776_000, delay: 0 });
  const view = apiView(a, X, { expiry: NOW + 7 * 86400, grace: 7 * 86400, delay: 2 * 86400 });
  const v = await one(a, view);
  check("B2 the backend shows expiry +7 d, grace 7 d, veto window 2 d; the chain has +2 y, 90 d, 0: the page's check reports all three", !v.ok && v.problems.filter((p) => /expiry|grace|veto window/.test(p)).length === 3, v.problems.join("; "));
  await refused("B1 …and no Contribute is built", fund(a, view), /expiry.*grace.*veto window/);
  const f = await fund(a, apiView(a, X, { expiry: NOW + 63_158_400 - 10, grace: 7_776_000, delay: 0 }));
  check("the same vault shown with its own terms can be funded; the terms returned are the account's", f.onchain.expiry === NOW + 63_158_400 - 10 && f.onchain.grace === 7_776_000 && f.onchain.delay === 0);
  await refused("a contribution below the config's minimum on chain is not built", fund(canonX, apiView(canonX, X), { amount: 9_999_999n }), /at least 10000000/);
}
// ---------------------------------------------------------------- 4. what the page shows first (red team 2: C1)
{
  // T at its own canonical address: everything on chain is true; the backend lies only in the title, the chips and the kernel's print
  const tFiles = [{ path: "Bounty.lean", text: "def Bounty.Target : Prop := True", sha256: null }, { path: "bounty.json", text: JSON.stringify({ title: "a trivial statement" }), sha256: null }];
  for (const f of tFiles) f.sha256 = H(f.text);
  const TT = { programId: null, buildHash: null, statementHash: H(tFiles.map((f) => `${f.sha256}  ${f.path}\n`).join("")), envHash: H("env") };
  const a = M.canonicalBounty({ market, config, kind: M.SOL, ...TT }).address;
  put(a, { sponsor: attacker, ...TT });
  const v = await one(a, apiView(a, TT, { sponsor: attacker, canonical: true }));
  const sf = V.checkStatementFiles(tFiles, v.onchain);
  check("C1 a trivial statement shown with a hard statement's title: the title the page prints is the package's own, from the files that hash to the statement on chain", v.ok && sf.ok && sf.meta.title === "a trivial statement");
  const cfg = V.checkConfig(pin, chain.get(config));
  // the hard statement's kernel print, as the backend passes it: either unsigned, or a real record of the checker's about X
  const forged = JSON.stringify({ v: 1, kind: "preflight", statement_hash: TT.statementHash, kernel_print: "theorem Bounty.Target : ∀ s u, principal_safe s u", flags: [], sanity: { satisfiable: true, discriminates: true }, result: "ok" });
  const otherKey = createPrivateKey({ key: Buffer.concat([Buffer.from("302e020100300506032b657004220420", "hex"), Buffer.from(M.sha256(new TextEncoder().encode("attacker-key")))]), format: "der", type: "pkcs8" });
  check("C1 a kernel print the backend made up (signed by a key of its own, or not at all): not the checker's word; the page labels it unchecked", !V.checkRecord({ text: forged, signature: signRecord(forged, otherKey), config: cfg, statementHash: TT.statementHash }).ok
    && !V.checkRecord({ text: forged, signature: "", config: cfg, statementHash: TT.statementHash }).ok && !V.checkRecord({ text: forged, signature: null, config: cfg, statementHash: TT.statementHash }).ok);
  const aboutX = JSON.stringify({ v: 1, kind: "preflight", statement_hash: X.statementHash, kernel_print: "theorem Bounty.Target : ∀ s u, principal_safe s u", flags: [], result: "ok" });
  check("C1 the checker's real record about X, served for T: it is about another statement", /another statement/.test(V.checkRecord({ text: aboutX, signature: signRecord(aboutX), config: cfg, statementHash: TT.statementHash }).why));
  const real = JSON.stringify({ v: 1, kind: "preflight", statement_hash: TT.statementHash, kernel_print: "def Bounty.Target : Prop := True", flags: ["TRIVIAL"], result: "ok" });
  const r = V.checkRecord({ text: real, signature: signRecord(real), config: cfg, statementHash: TT.statementHash });
  check("the checker's record about this statement, signed by the checker key of the config on chain: accepted, and its fields are the record's (a changed byte is not)", r.ok && r.record.flags[0] === "TRIVIAL"
    && !V.checkRecord({ text: real.replace("TRIVIAL", "NOTHING"), signature: signRecord(real), config: cfg, statementHash: TT.statementHash }).ok);
  const rotated = V.checkConfig(pin, { ...chain.get(config), data: configImage({ checker: addr("new-checker"), nextChecker: checker, nextFrom: NOW }) });
  // the third red team's M5: only the checker in force, only a preflight, only of this bounty's environment, build and cluster
  check("M5 a record signed by the config's PENDING checker is not the checker's word before the key is in force; from its time on it is", !V.checkRecord({ text: real, signature: signRecord(real), config: rotated, statementHash: TT.statementHash, now: NOW - 1 }).ok
    && V.checkRecord({ text: real, signature: signRecord(real), config: rotated, statementHash: TT.statementHash, now: NOW }).ok);
  const pf = (f) => JSON.stringify({ v: 1, kind: "preflight", cluster: "devnet", statement_hash: TT.statementHash, env_hash: TT.envHash, build_hash: "", kernel_print: "def Bounty.Target : Prop := True", flags: ["TRIVIAL"], result: "ok", ...f });
  const rc = (text) => V.checkRecord({ text, signature: signRecord(text), config: cfg, statementHash: TT.statementHash, kind: "preflight", onchain: v.onchain, cluster: "devnet" });
  check("M5 the real preflight of this bounty (its statement, environment, build and cluster): the checker's word", rc(pf({})).ok, rc(pf({})).why);
  const verdict = JSON.stringify({ v: 1, kind: "check", cluster: "devnet", statement_hash: TT.statementHash, env_hash: TT.envHash, build_hash: "", result: "rejected" });
  check("M5 a genuine signed CHECK verdict served as the preflight (it carries no flags): refused, so a TRIVIAL flag cannot be hidden by it", /not a preflight/.test(rc(verdict).why));
  check("M5 a genuine preflight of the same statement in another environment, of another build, or of another cluster: refused", /environment/.test(rc(pf({ env_hash: H("other env") })).why)
    && /build/.test(rc(pf({ build_hash: H("a build") })).why) && /mainnet-beta, not devnet/.test(rc(pf({ cluster: "mainnet-beta" })).why));
  // the statement's files: Bounty.lean withheld, or one entry standing for several manifest lines
  const withheld = tFiles.map((f) => (f.path === "Bounty.lean" ? { ...f, text: null } : f));
  check("M5 the backend withholds the text of Bounty.lean: the files are not the statement shown (funding is refused)", !V.checkStatementFiles(withheld, v.onchain).ok && /Bounty\.lean\) is not shown/.test(V.checkStatementFiles(withheld, v.onchain).problems.join()));
  const packed = [tFiles[0], { path: `bounty.json\n${H("x")}  README.md`, sha256: tFiles[1].sha256, text: null }];
  check("M5 a file entry whose path holds a line break (it would stand for several manifest lines): refused", !V.checkStatementFiles(packed, v.onchain).ok && /not one file/.test(V.checkStatementFiles(packed, v.onchain).problems.join()));
  // the page itself: the files tab first, the unverified fields labelled (read from the page's source)
  const app = readFileSync(new URL("../src/app.js", import.meta.url), "utf8");
  check("the bounty page puts the statement's files first and the kernel's print last, labelled by whether its signature was checked", /const tabs = \[\.\.\.files\.filter[\s\S]{0,400}\["kernel", signed \? "Kernel's view \(checker's record\)" : "Kernel's view \(not checked\)"\]\];/.test(app)
    && /meta\?\.title \|\| titleOf\(b\)/.test(app) && /could not check the checker's signature on them/.test(app) && /The title is as the backend gives it/.test(app));
}
// ---------------------------------------------------------------- 5. every other transaction the page builds (red team 2: A1 to A5)
{
  // A1/A2: Cancel "on a superseded bounty" of a program the backend names: the builder knows no program but the pinned one
  const mine = addr("my-bounty");
  put(mine, { sponsor: me, ...X });
  const c = await V.refundTx({ read, pin, address: mine, me, cancel: true, now: NOW });
  check("Cancel: one instruction of the pinned market, the sponsor (the chain's) signing; no program, config or account of the backend's can enter (the builder takes none)", c.ixs.length === 1 && c.ixs[0].programId === market && keysOf(c.ixs[0]).join() === [mine, me].join() && c.ixs[0].keys[1].isSigner);
  put(addr("evil-bounty"), { sponsor: me, ...X }, evil);
  await refused("A1/A2 Cancel of an account another program owns (the backend's 'superseded' bounty): nothing is built", V.refundTx({ read, pin, address: addr("evil-bounty"), me, cancel: true, now: NOW }), /not to the market program/);
  await refused("A1 Cancel of the System program's address 'as a bounty': nothing is built", V.refundTx({ read, pin, address: M.SYSTEM, me, cancel: true, now: NOW }), /no account|not to the market|not a bounty/);
  await refused("Cancel by a wallet that is not the sponsor on chain: nothing is built", V.refundTx({ read, pin, address: canonX, me, cancel: true, now: NOW }), /Only the sponsor/);
  put(addr("has-sub"), { sponsor: me, ...X, submissions: 1 });
  await refused("Cancel of a bounty that has a submission on chain, though the backend shows none: nothing is built", V.refundTx({ read, pin, address: addr("has-sub"), me, cancel: true, now: NOW }), /cannot be cancelled/);
  await refused("Refund of a bounty that is open and not ended on chain: nothing is built", V.refundTx({ read, pin, address: canonX, me, now: NOW }), /cannot be refunded yet/);

  // A3: a $LEAN refund: mint and vault are the pins' and the chain's
  const lb = addr("lean-bounty"), vault = addr("lean-vault"), ro = addr("refund-owner");
  put(lb, { kind: M.LEAN, sponsor, refundOwner: ro, vault, vaultBump: M.vaultAuth(lb, market)[1], ...X, expiry: NOW - 5000, grace: 900 });
  chain.set(vault, tokenAcct(M.vaultAuth(lb, market)[0], 7_000_000n));
  chain.set(M.ataAddress(ro, mint), tokenAcct(ro));
  const r = await V.refundTx({ read, pin, address: lb, me, now: NOW });
  check("A3 a $LEAN Refund: the pinned market, the vault of the account, the pinned mint, the refund owner's associated account (which is there); no account is made", r.ixs.length === 1 && r.ixs[0].programId === market
    && keysOf(r.ixs[0]).join() === [lb, sponsor, M.ataAddress(ro, mint), vault, M.vaultAuth(lb, market)[0], mint, M.TOKEN_2022].join());
  chain.delete(M.ataAddress(ro, mint));
  await refused("L10 a $LEAN Refund owed to a refund owner that has no $LEAN account: the page does not pay for another wallet's account", V.refundTx({ read, pin, address: lb, me, now: NOW }), /Only that wallet makes one/);
  const own = await V.refundTx({ read, pin, address: lb, me: ro, now: NOW });
  check("…the refund owner itself, connected, makes its own associated account (payer and owner are that wallet, the mint the pinned one) and is refunded", own.ixs.length === 2 && own.ixs[0].programId === M.ATA && keysOf(own.ixs[0])[0] === ro && keysOf(own.ixs[0])[2] === ro && keysOf(own.ixs[0])[3] === mint);
  chain.set(M.ataAddress(ro, mint), tokenAcct(addr("someone-else")));
  await refused("an account at the associated address that is another owner's: not paid into", V.refundTx({ read, pin, address: lb, me, now: NOW }), /not a \$LEAN account of/);
  chain.delete(M.ataAddress(ro, mint));
  // (L6) nothing owed: the close needs no token account of the refund owner's
  const done = addr("lean-done"), dv = addr("lean-done-vault");
  put(done, { kind: M.LEAN, state: M.REFUNDING, sponsor, refundOwner: ro, vault: dv, vaultBump: M.vaultAuth(done, market)[1], ...X });
  chain.set(dv, tokenAcct(M.vaultAuth(done, market)[0], 0n));
  const cl = await V.refundTx({ read, pin, address: done, me, now: NOW });
  check("L6 closing a $LEAN bounty that owes nothing: one instruction, no token account made or needed", cl.ixs.length === 1 && cl.ixs[0].programId === market && keysOf(cl.ixs[0])[2] === M.ataAddress(ro, mint));

  // A4: RefundContribution
  const exp = addr("expired"), rc = addr("receipt-of-u"), u = addr("contributor-u");
  put(exp, { sponsor, ...X, expiry: NOW - 5000, grace: 900, receipts: 1, contributed: 5_000_000_000n });
  chain.set(rc, { owner: market, lamports: 1_447_680n, data: encodeReceipt({ bounty: exp, contributor: u, amount: 5_000_000_000n }) });
  const rr = await V.receiptTx({ read, pin, address: exp, receipt: rc, me, now: NOW });
  check("A4 RefundContribution: the pinned market, the receipt and its contributor as on chain", rr.ixs.length === 1 && rr.ixs[0].programId === market && keysOf(rr.ixs[0]).join() === [exp, rc, u].join() && !rr.paid);
  chain.set(addr("evil-receipt"), { owner: evil, lamports: 1n, data: encodeReceipt({ bounty: exp, contributor: attacker, amount: 5_000_000_000n }) });
  await refused("A4 a 'receipt' another program owns, naming the attacker as contributor: nothing is built", V.receiptTx({ read, pin, address: exp, receipt: addr("evil-receipt"), me, now: NOW }), /not a receipt of this bounty/);
  chain.set(addr("other-receipt"), { owner: market, lamports: 1n, data: encodeReceipt({ bounty: canonX, contributor: u, amount: 1n }) });
  await refused("a receipt of another bounty: nothing is built", V.receiptTx({ read, pin, address: exp, receipt: addr("other-receipt"), me, now: NOW }), /not a receipt of this bounty/);
  await refused("RefundContribution on a program the backend names: there is no way to name one; an account it owns is refused", V.receiptTx({ read, pin, address: addr("evil-bounty"), receipt: rc, me, now: NOW }), /not to the market program/);
  const lexp = addr("lean-expired"), lv = addr("lean-expired-vault"), lr = addr("lean-receipt");
  put(lexp, { kind: M.LEAN, sponsor, refundOwner: sponsor, vault: lv, vaultBump: M.vaultAuth(lexp, market)[1], ...X, expiry: NOW - 5000, grace: 900, receipts: 1, contributed: 3_000_000n });
  chain.set(lv, tokenAcct(M.vaultAuth(lexp, market)[0], 3_000_000n));
  chain.set(lr, { owner: market, lamports: 1_447_680n, data: encodeReceipt({ bounty: lexp, contributor: u, amount: 3_000_000n }) });
  await refused("L10 a $LEAN receipt of a contributor with no $LEAN account, sent by someone else: the page pays for nobody else's account", V.receiptTx({ read, pin, address: lexp, receipt: lr, me, now: NOW }), /Only that wallet makes one/);
  const self = await V.receiptTx({ read, pin, address: lexp, receipt: lr, me: u, now: NOW });
  check("…the contributor itself makes its own account and takes its refund: two instructions, the first the associated-account program's for itself and the pinned mint", self.ixs.length === 2 && self.ixs[0].programId === M.ATA && keysOf(self.ixs[0])[0] === u && keysOf(self.ixs[0])[2] === u && keysOf(self.ixs[0])[3] === mint
    && keysOf(self.ixs[1])[3] === M.ataAddress(u, mint) && keysOf(self.ixs[1])[6] === mint);

  // A5: Release with a lying winner and mint
  const won = addr("lean-won"), wv = addr("lean-won-vault"), winner = addr("real-winner");
  put(won, { kind: M.LEAN, state: M.AWARDED, sponsor, refundOwner: sponsor, vault: wv, vaultBump: M.vaultAuth(won, market)[1], winner, awardTime: NOW - 1000, delay: 60, ...X });
  chain.set(wv, tokenAcct(M.vaultAuth(won, market)[0], 9_000_000n));
  await refused("A5 Release of a $LEAN bounty whose winner has no $LEAN account, pressed by someone else: no account-creation for an owner or a mint anyone names; nothing is built", V.releaseTx({ read, pin, address: won, me, now: NOW }), /Only that wallet makes one/);
  const w = await V.releaseTx({ read, pin, address: won, me: winner, now: NOW });
  check("A5 …the winner itself: its own associated account of the pinned mint, then the Release into it; the winner and the mint are the chain's and the pin's", w.ixs.length === 2 && keysOf(w.ixs[0])[0] === winner && keysOf(w.ixs[0])[2] === winner && keysOf(w.ixs[0])[3] === mint
    && w.ixs[1].programId === market && keysOf(w.ixs[1])[1] === M.ataAddress(winner, mint) && keysOf(w.ixs[1])[5] === mint && clean(w.ixs, [evil, attacker, addr("attacker-mint")]));
  chain.set(M.ataAddress(winner, mint), tokenAcct(winner));
  const w2 = await V.releaseTx({ read, pin, address: won, me, now: NOW });
  check("…and once the winner has its account, anyone's Release is the one instruction", w2.ixs.length === 1 && keysOf(w2.ixs[0])[1] === M.ataAddress(winner, mint));
  await refused("Release inside the veto window (the chain's award time and delay): nothing is built", V.releaseTx({ read, pin, address: won, me, now: NOW - 990 }), /veto window/);
  await refused("Release of a bounty that is not awarded on chain: nothing is built", V.releaseTx({ read, pin, address: canonX, me, now: NOW }), /not awarded/);
  const sw = addr("sol-won");
  put(sw, { state: M.AWARDED, sponsor, winner, awardTime: NOW - 1000, delay: 60, ...X });
  const s = await V.releaseTx({ read, pin, address: sw, me, now: NOW });
  check("a SOL Release: bounty, winner, fee vault, sponsor, all from the account", s.ixs.length === 1 && s.ixs[0].programId === market && keysOf(s.ixs[0]).join() === [sw, winner, feeVault, sponsor].join());
  // M4: a payout below the rent of an empty account, to a winner that holds nothing: the sender's wallet adds what is missing
  const dw = addr("dust-won"), dwin = addr("dust-winner");
  chain.set(feeVault, wallet(2_000_000n));
  put(dw, { state: M.AWARDED, sponsor, winner: dwin, awardTime: NOW - 1000, delay: 60, base: 4_120_320, ...X }, market, 4_120_320n + 100_000n);
  const d = await V.releaseTx({ read, pin, address: dw, me, now: NOW });
  check("M4 a SOL payout of 95,000 lamports to an empty winner: the sender's wallet adds 890,880 − 95,000 in the same transaction (the fee vault, which holds lamports, nothing); the crank does not", d.ixs.length === 2 && d.ixs[0].programId === M.SYSTEM
    && keysOf(d.ixs[0]).join() === [me, dwin].join() && d.topUp === M.rent(0) - 95_000n && d.ixs[1].programId === market, `${d.ixs.length} ${d.topUp}`);
  chain.delete(feeVault);
}
// ---------------------------------------------------------------- 6. Contribute's own inputs
{
  // $LEAN: `from` and `mint` are the pin's (red team 2's "attack failed (safe)" case, now refused at the page too)
  const lb = addr("lean-open"), vault = addr("lean-open-vault");
  put(lb, { kind: M.LEAN, sponsor, refundOwner: sponsor, vault, vaultBump: M.vaultAuth(lb, market)[1], ...X });
  chain.set(vault, tokenAcct(M.vaultAuth(lb, market)[0], 1n));
  const view = apiView(lb, X, { kind: "lean" });
  await refused("a $LEAN Contribute from a wallet whose $LEAN account does not hold the amount (read from the chain): not built", fund(lb, view, { amount: 2_000_000n }), /does not hold that much/);
  chain.set(M.ataAddress(me, mint), tokenAcct(me, 5_000_000n));
  const f = await fund(lb, view, { amount: 2_000_000n });
  const k = keysOf(f.ixs.at(-1));
  check("a $LEAN Contribute: the pinned market and mint, the vault of the account, the wallet's own associated account; nothing of the backend's", f.ixs.at(-1).programId === market && k[1] === lb && k[3] === config && k[4] === M.ataAddress(me, mint) && k[5] === vault && k[6] === mint);
  // the earlier receipt the backend names
  chain.set(addr("my-receipt"), { owner: market, lamports: 1_447_680n, data: encodeReceipt({ bounty: canonX, contributor: me, amount: 5n }) });
  const top = await fund(canonX, apiView(canonX, X), { existing: addr("my-receipt") });
  check("a second contribution tops up the wallet's own receipt, checked on chain: one instruction, no account made", top.ixs.length === 1 && keysOf(top.ixs[0])[2] === addr("my-receipt") && !top.newReceipt);
  chain.set(addr("not-my-receipt"), { owner: market, lamports: 1_447_680n, data: encodeReceipt({ bounty: canonX, contributor: attacker, amount: 5n }) });
  await refused("a 'receipt of yours' the backend names that is another wallet's on chain: nothing is built", fund(canonX, apiView(canonX, X), { existing: addr("not-my-receipt") }), /not this wallet's receipt/);
  await refused("…or an account of another program", fund(canonX, apiView(canonX, X), { existing: addr("evil-receipt") }), /not this wallet's receipt/);
  const a = addr("awarded");
  put(a, { sponsor, ...X, state: M.AWARDED });
  await refused("a bounty the backend shows as open that is AWARDED on chain: no Contribute is built", fund(a, apiView(a, X)), /no more contributions/);
  await refused("a bounty past its expiry on chain: no Contribute is built", fund(canonX, apiView(canonX, X), { now: NOW + 86400 }), /no more contributions/);
}
// ---------------------------------------------------------------- 7. Submit (L4) and Post
{
  const sub = (address, payee, over = {}) => V.submitTx({ read, pin, address, prover: me, payee, archiveSha256: H("archive"), now: NOW, ...over });
  const s = await sub(canonX, me);
  check("Submit: the pinned market, the bounty, the payee writable; the commitment binds bounty, payee and archive", s.ixs.length === 1 && s.ixs[0].programId === market && keysOf(s.ixs[0]).join() === [me, canonX, me].join() && s.ixs[0].keys[2].isWritable
    && s.commitment === M.hex(M.commitment(canonX, me, H("archive"))));
  await refused("Submit to a SOL bounty naming its sponsor (the chain's) as payee: refused as the program refuses it", sub(canonX, sponsor), /cannot be paid/);
  await refused("…its fee vault", sub(canonX, feeVault), /cannot be paid/);
  await refused("…the bounty itself", sub(canonX, canonX), /cannot be paid/);
  await refused("Submit to an account another program owns: nothing is built", sub(addr("evil-bounty"), me), /not to the market program/);
  const lb = addr("lean-open");
  chain.set(addr("a-wallet"), wallet());
  check("L4 Submit to a $LEAN bounty: a wallet (an account the System program owns) or an address with no account yet is a payee", (await sub(lb, addr("a-wallet"))).ixs.length === 1 && (await sub(lb, addr("no-account-yet"))).ixs.length === 1);
  await refused("L4 …a token account as the winner of a $LEAN bounty (it would own a $LEAN account nobody can sign for): refused", sub(lb, M.ataAddress(me, mint)), /is a wallet/);
  await refused("L4 …a program-owned account", sub(lb, canonX), /is a wallet/);
  await refused("Submit to a bounty that is past expiry on chain: nothing is built", sub(canonX, me, { now: NOW + 86400 }), /no more submissions/);

  // Post: canonical and of one's own
  const st = { programId: addr("p2"), buildHash: H("b2"), statementHash: H("s2"), envHash: H("e2") };
  const can = M.canonicalBounty({ market, config, kind: M.SOL, ...st }).address;
  const p = await V.postTx({ read, pin, sponsor: me, kind: M.SOL, statement: st, canonical: true, stake: 5_000_000_000n, now: NOW });
  check("Post (canonical, SOL): the rent to the statement's own address, the Post (the bounty does not sign, expiry 0, the config's canonical base), the stake by a plain transfer", p.bounty === can && p.ixs.length === 3
    && p.ixs[0].programId === M.SYSTEM && keysOf(p.ixs[0])[1] === can && p.ixs[1].programId === market && !p.ixs[1].keys[1].isSigner && keysOf(p.ixs[1])[2] === config && keysOf(p.ixs[1])[4] === canonBase
    && M.decodeIx(p.ixs[1].data, keysOf(p.ixs[1])).expiry === 0 && keysOf(p.ixs[2])[1] === can);
  await refused("Post (canonical) of a statement whose vault is open on chain: refused (fund it instead)", V.postTx({ read, pin, sponsor: me, kind: M.SOL, statement: X, canonical: true, now: NOW }), /open already/);
  chain.set(can, { owner: M.SYSTEM, lamports: 1n, data: new Uint8Array(0) });
  check("…lamports sent to the address beforehand do not matter", (await V.postTx({ read, pin, sponsor: me, kind: M.SOL, statement: st, canonical: true, now: NOW })).ixs.length === 2);
  chain.set(can, { owner: market, lamports: 4_120_320n, data: new Uint8Array(464) });
  check("…nor does the emptied account of a closed canonical bounty", (await V.postTx({ read, pin, sponsor: me, kind: M.SOL, statement: st, canonical: true, now: NOW })).ixs.length === 2);
  chain.delete(can);
  const nb = addr("new-bounty");
  const q = await V.postTx({ read, pin, sponsor: me, kind: M.LEAN, statement: st, canonical: false, bounty: nb, expiry: NOW + 86400, stake: 1_000_000n, now: NOW });
  const [auth] = M.vaultAuth(nb, market);
  check("Post (one's own, $LEAN): the bounty's account for the pinned market, its vault (the associated account of its authority, made by the sponsor, for the pinned mint), the Post, the stake from the sponsor's own account with the config's decimals",
    q.ixs.length === 4 && M.b58encode(q.ixs[0].data.slice(20, 52)) === market && q.ixs[1].programId === M.ATA && keysOf(q.ixs[1])[2] === auth && keysOf(q.ixs[1])[3] === mint && q.ixs[2].programId === market && q.ixs[2].keys[1].isSigner
    && keysOf(q.ixs[2])[6] === M.ataAddress(auth, mint) && q.ixs[3].programId === M.TOKEN_2022 && keysOf(q.ixs[3]).join() === [M.ataAddress(me, mint), mint, M.ataAddress(auth, mint), me].join() && q.ixs[3].data[9] === 6);
  await refused("Post with an expiry beyond two years: not built", V.postTx({ read, pin, sponsor: me, kind: M.SOL, statement: st, canonical: false, bounty: nb, expiry: NOW + 63_158_401, now: NOW }), /two years/);
  await refused("Post with a $LEAN stake the sponsor's account does not hold: not built", V.postTx({ read, pin, sponsor: me, kind: M.LEAN, statement: st, canonical: false, bounty: nb, expiry: NOW + 86400, stake: 9_000_000_000n, now: NOW }), /does not hold/);
}
// ---------------------------------------------------------------- 8. the nodes (red team 2: D1; L5)
{
  const image = (a) => ({ owner: chain.get(a).owner, lamports: Number(chain.get(a).lamports), data: [Buffer.from(chain.get(a).data).toString("base64"), "base64"] });
  const X2 = { programId: addr("program"), buildHash: H("so"), statementHash: H("hard"), envHash: H("env") };
  const a = addr("fake-on-lying-node");
  const fakeImage = { owner: market, lamports: 1, data: [Buffer.from(encodeBounty({ config, sponsor, ...X2, expiry: NOW + 86400 })).toString("base64"), "base64"] };
  const asked = [];
  const answer = (value) => ({ json: async () => ({ result: { value } }) });
  const nodes = (behave) => async (url, opt) => { asked.push(url); const ks = JSON.parse(opt.body).params[0]; return behave(url, ks); };
  const honestNode = (ks) => answer(ks.map((k) => (chain.has(k) ? image(k) : null)));
  const lyingNode = (ks) => answer(ks.map((k) => (k === a ? fakeImage : chain.has(k) ? image(k) : null)));
  const two = V.rpcReader(["lying", "honest"], nodes((u, ks) => (u === "lying" ? lyingNode(ks) : honestNode(ks))), { retryMs: 1 });
  await refused("D1 one node shows a bounty that the other does not have: both are asked, they differ, nothing is built", V.fundTx({ read: two, pin, address: a, claim: { kind: "sol", statement_hash: X2.statementHash }, contributor: me, receipt: addr("r3"), amount: 10n ** 9n, now: NOW }), /different answers/);
  check("D1 …every configured node was asked (four times: again after growing waits in case the account changed or a node limited the burst)", asked.filter((u) => u === "lying").length === 4 && asked.filter((u) => u === "honest").length === 4);
  const agree = V.rpcReader(["n1", "n2"], nodes((u, ks) => honestNode(ks)));
  const f = await V.fundTx({ read: agree, pin, address: canonX, claim: apiView(canonX, X), contributor: me, receipt, amount: 10n ** 9n, now: NOW });
  check("two nodes that agree: built; the reader says who answered", f.ixs.length === 2 && agree.last.asked === 2 && agree.last.answered.length === 2);
  { // a node that refuses more than ~15 accounts a request (publicnode): 26 accounts go as 10, 10 and 6 to each node
    const sizes = [], strict = V.rpcReader(["n1", "n2"], async (u, opt) => { const ks = JSON.parse(opt.body).params[0]; sizes.push(ks.length); return ks.length > 15 ? { status: 403, json: async () => ({}) } : answer(ks.map(() => null)); }, { retryMs: 1 });
    const keys = Array.from({ length: 26 }, (_, i) => addr(`k${i}`)), got = await strict(keys);
    check("a read of 26 accounts goes to each node ten at a time (publicnode refuses more than about 15), and is whole", got.length === 26 && sizes.length === 6 && sizes.every((n) => n <= 10)); }
  { // the Clock sysvar read from two nodes a slot apart agrees; far apart, or any other account differing, does not
    const CK = "SysvarC1ock11111111111111111111111111111111", ck = (slot, t) => { const d = Buffer.alloc(40); d.writeBigUInt64LE(BigInt(slot), 0); d.writeBigInt64LE(BigInt(t), 32); return { owner: "Sysvar1111111111111111111111111111111111111", lamports: 1169280, executable: false, data: [d.toString("base64"), "base64"] }; };
    const clk = (dSlot, dT) => V.rpcReader(["n1", "n2"], async (u) => answer([ck(1000 + (u === "n2" ? dSlot : 0), 5000 + (u === "n2" ? dT : 0))]), { retryMs: 1 });
    const near = await clk(-1, 0)([CK]);
    check("two nodes a slot apart: their Clock reads agree (the first node's is used)", near[0].data.length === 40 && new DataView(near[0].data.buffer, near[0].data.byteOffset).getBigUint64(0, true) === 1000n);
    let far = null; try { await clk(-500, 0)([CK]); } catch (e) { far = e.message; }
    check("…but 500 slots apart they do not", /could not be read for certain/.test(far || ""));
    let late = null; try { await clk(-1, -120)([CK]); } catch (e) { late = e.message; }
    check("…nor two minutes apart", /could not be read for certain/.test(late || ""));
    let other = null; try { await V.rpcReader(["n1", "n2"], async (u) => answer([ck(1000 + (u === "n2" ? -1 : 0), 5000)]), { retryMs: 1 })(["11111111111111111111111111111111"]); } catch (e) { other = e.message; }
    check("…and the same bytes under any other address must match exactly", /could not be read for certain/.test(other || ""));
  }
  const oneDown = V.rpcReader(["n1", "down"], nodes((u, ks) => { if (u === "down") throw new Error("offline"); return honestNode(ks); }), { retryMs: 1 });
  await refused("L5 only one of two nodes answers (the least is two, as on mainnet): nothing is built, and the page says why", V.fundTx({ read: oneDown, pin, address: canonX, claim: apiView(canonX, X), contributor: me, receipt, amount: 10n ** 9n, now: NOW }), /only 1 of the 2 nodes.*answered/);
  const devnet = V.rpcReader(["n1", "down"], nodes((u, ks) => { if (u === "down") throw new Error("offline"); return honestNode(ks); }), { min: 1 });
  const g = await V.fundTx({ read: devnet, pin, address: canonX, claim: apiView(canonX, X), contributor: me, receipt, amount: 10n ** 9n, now: NOW });
  check("L5 where the site's config allows one (devnet): built on the one answer, and the reader reports that only one answered", g.ixs.length === 2 && devnet.last.answered.length === 1 && devnet.last.asked === 2);
  const still = V.rpcReader(["lying", "honest"], nodes((u, ks) => (u === "lying" ? lyingNode(ks) : honestNode(ks))), { min: 1, retryMs: 1 });
  await refused("…but two answers that differ are never believed, whatever the least is", V.fundTx({ read: still, pin, address: a, claim: {}, contributor: me, receipt: addr("r3"), amount: 10n ** 9n, now: NOW }), /different answers/);
  const none = V.rpcReader(["x", "y"], async () => { throw new Error("offline"); }, { retryMs: 1 });
  await refused("no node answers: nothing is built (the check fails closed)", fund(canonX, apiView(canonX, X), { read: none }), /none of the nodes/);
  await refused("no node is configured: nothing is built", fund(canonX, apiView(canonX, X), { read: V.rpcReader([]) }), /no node is configured/);
  const short = V.rpcReader(["n1", "n2"], async () => answer([]), { retryMs: 1 });
  await refused("a node that answers with fewer accounts than asked is not an answer", fund(canonX, apiView(canonX, X), { read: short }), /none of the nodes/);
  // the third red team's Q4: two nodes that differ only in an account's lamports do not agree; a least that is not a count is two
  const richer = V.rpcReader(["n1", "n2"], nodes((u, ks) => answer(ks.map((k) => (chain.has(k) ? { ...image(k), lamports: image(k).lamports + (u === "n2" ? 1 : 0) } : null)))), { retryMs: 1 });
  await refused("two nodes that differ only in the lamports of an account: they differ, nothing is built", fund(canonX, apiView(canonX, X), { read: richer }), /different answers/);
  const nan = V.rpcReader(["n1", "down"], nodes((u, ks) => { if (u === "down") throw new Error("offline"); return honestNode(ks); }), { min: Number("x"), retryMs: 1 });
  await refused("a least that is not a number (a config.js typo) counts as two, not as none", fund(canonX, apiView(canonX, X), { read: nan }), /only 1 of the 2 nodes/);
  const cfgJs = readFileSync(new URL("../config.js", import.meta.url), "utf8"), app = readFileSync(new URL("../src/app.js", import.meta.url), "utf8");
  const lists = [...cfgJs.matchAll(/(devnet|"mainnet-beta"): \[([^\]]*)\]/g)].map((m) => m[2].split(",").filter((x) => /https:|__MAINNET_RPC__/.test(x)).length);
  check("config.js names two nodes for each cluster and pins a program, a config and a mint for devnet; the page never lets mainnet build on one answer", lists.length === 2 && lists.every((n) => n >= 2) && /devnet: \{ program: "[1-9A-HJ-NP-Za-km-z]{32,44}", config: "[1-9A-HJ-NP-Za-km-z]{32,44}", mint: "[1-9A-HJ-NP-Za-km-z]{32,44}" \}/.test(cfgJs)
    && /C\.cluster === "mainnet-beta" \? 2 :/.test(app));
}
// ---------------------------------------------------------------- 9. standard slots: the label only if the statement hash on chain is the descriptor's
{
  const d = { v: 1, kind: "standard-slot", standard: "farm-safety-v1.4", trusted: H("trusted table"), slot: "P3", cluster: "mainnet-beta", program: addr("farm"), code_sha256: H("farm code"), code_length: 16000, adapter: "any", env: "lean-4.36.0-kit-0.2.0" };
  const S = { programId: d.program, buildHash: d.code_sha256, statementHash: descriptorHash(d), envHash: H("env") };
  const a = M.canonicalBounty({ market, config, kind: M.SOL, ...S }).address;
  put(a, { sponsor, ...S });
  const on = await one(a, apiView(a, S, { canonical: true }));
  const s = V.verifiedSlot(on.onchain, d);
  check("a standard slot: the statement hash on chain is recomputed from the descriptor; the label is the descriptor's", on.ok && on.canonical && s.standard === "farm-safety-v1.4" && s.slot === "P3" && !s.problem);
  check("the backend calls it slot P4: the hash differs, no label", /statement hash/.test(V.verifiedSlot(on.onchain, { ...d, slot: "P4" }).problem));
  check("the backend gives the descriptor of another program, or of other code: no label", !!V.verifiedSlot(on.onchain, { ...d, program: addr("other") }).problem && !!V.verifiedSlot(on.onchain, { ...d, code_sha256: H("other code") }).problem);
  check("something that is not a descriptor: no label", /not a standard statement/.test(V.verifiedSlot(on.onchain, { slot: "P3" }).problem));
}
// ---------------------------------------------------------------- 10. the page's code names no backend value where it signs
{
  const app = readFileSync(new URL("../src/app.js", import.meta.url), "utf8");
  const signing = ["releaseOrRefund", "fundVault", "refundReceipt"].map((n) => { const i = app.indexOf(`async function ${n}(`); return app.slice(i, app.indexOf("\n}\n", i)); }).join("\n")
    + app.slice(app.indexOf('$("subGo").onclick'), app.indexOf("\n});", app.indexOf('$("subGo").onclick'))) + app.slice(app.indexOf('$("postGo").onclick'), app.indexOf("\n});", app.indexOf('$("postGo").onclick')));
  check("the page's signing paths build with verify.js alone: no instruction builder of market.js, no program id, config or mint from the backend's objects (b.market, fresh.market, C.market_program, C.config, C.lean_mint, b.winner, b.vault, b.sponsor)",
    signing.length > 2000 && !/\bM\.(release|refund|contribute|refundContribution|submit|post|postCanonical|createAta|createAccount|transfer|transferChecked)\b\(/.test(signing)
    && !/(\bb|fresh)\.(market|winner|vault|sponsor|refund_owner|fee_vault)\b|C\.(market_program|config|lean_mint)\b/.test(signing) && (signing.match(/V\.(releaseTx|refundTx|fundTx|receiptTx|submitTx|postTx)\(/g) || []).length === 6);
  check("…and the page has no builder left that takes a bounty's record from the backend's view", !/recordOf\(/.test(app) && !/createAtaIx|transferCheckedIx/.test(app));
}
console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
