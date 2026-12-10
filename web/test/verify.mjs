// node web/test/verify.mjs: what the page checks for itself before it funds a vault or says "canonical"
// (web/src/verify.js, DESIGN.md §10.11), against a backend that lies. The chain is a map of account images made with
// the tests' encoders; the "API" is whatever the attacker likes.
import * as M from "../src/market.js";
import * as V from "../src/verify.js";
import { descriptorHash } from "../src/standard.js";
import { encodeBounty } from "../../server/test/encode.mjs";

let passed = 0, failed = 0;
const check = (what, ok, detail = "") => { ok ? passed++ : failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${!ok && detail ? ` (${detail})` : ""}`); };
const addr = (n) => M.b58encode(M.sha256(new TextEncoder().encode(`verify-test:${n}`)));
const H = (s) => M.hex(M.sha256(new TextEncoder().encode(s)));
const market = addr("market"), config = addr("config"), evil = addr("evil-program"), evilConfig = addr("evil-config");
const pins = { devnet: { program: market, config }, "mainnet-beta": null };
const chain = new Map();
const read = async (list) => list.map((a) => chain.get(a) ?? null);
const put = (address, fields, owner = market) => chain.set(address, { owner, lamports: 4_120_320n + 5_000_000_000n, data: encodeBounty({ expiry: 2_000_000_000, grace: 900, delay: 60, config, ...fields }) });

// the hard statement X (a package of two files and a pinned build) and its canonical vault; a trivial statement T
const files = [{ path: "Bounty.lean", text: "def Bounty.Target : Prop := Hard", sha256: null }, { path: "bounty.json", text: "{}", sha256: null }, { path: "program.so", sha256: H("the program's bytes"), size: 16000 }];
for (const f of files) if (f.text != null) f.sha256 = H(f.text);
const X = { programId: addr("program"), buildHash: files[2].sha256, statementHash: H(files.map((f) => `${f.sha256}  ${f.path}\n`).join("")), envHash: H("env") };
const T = { programId: null, buildHash: null, statementHash: H("theorem trivial : True"), envHash: H("env") };
const sponsor = addr("sponsor"), attacker = addr("attacker"), me = addr("me"), receipt = addr("receipt");
const canonX = M.canonicalBounty({ market, config, kind: M.SOL, ...X }).address;
put(canonX, { sponsor, ...X });
const apiView = (address, s, more = {}) => ({ address, kind: "sol", sponsor, program_id: s.programId, build_hash: s.buildHash, statement_hash: s.statementHash, env_hash: s.envHash, ...more });
const fund = (address, claim, over = {}) => V.fundInstruction({ read, market, config, address, claim, contributor: me, receipt, amount: 1_000_000_000n, now: 1_900_000_000, ...over });
const refused = async (what, p, want) => { try { await p; check(what, false, "it was built"); } catch (e) { check(what, want.test(e.message), e.message); } };

// the honest case
{
  const [v] = [...(await V.verifyBounties({ read, market, config, items: [{ address: canonX, claim: apiView(canonX, X, { canonical: true }) }] })).values()];
  check("an honest backend: the account is the market's bounty, every field shown is the chain's, and the address is the statement's canonical one", v.ok && v.canonical && v.onchain.statementHash === X.statementHash && v.onchain.programId === X.programId, v.problems.join("; "));
  const f = await fund(canonX, apiView(canonX, X, { canonical: true }));
  check("an honest backend: Contribute is built to the pinned market, the bounty read from the chain and the pinned config", f.ix.programId === market && f.ix.keys[1].pubkey === canonX && f.ix.keys[3].pubkey === config && f.pre.length === 1 && f.canonical);
  check("the files shown hash to the statement on chain and pin its build", V.checkStatementFiles(files, v.onchain).ok);
}
// 1. the look-alike: the attacker's own bounty of the real market, statement T, shown with X's page and "canonical"
const fake = addr("attacker-bounty");
put(fake, { sponsor: attacker, ...T });
{
  const claim = apiView(fake, X, { canonical: true });
  const v = (await V.verifyBounties({ read, market, config, items: [{ address: fake, claim }] })).get(fake);
  check("a look-alike page (X's statement shown over a bounty whose statement on chain is trivial): refused, with the chain's own hashes to show", !v.ok && !v.canonical && v.onchain.statementHash === T.statementHash
    && v.problems.some((p) => /statement hash/.test(p)) && v.problems.some((p) => /sponsor/.test(p)) && v.problems.some((p) => /canonical/.test(p)), v.problems.join("; "));
  await refused("a look-alike page: no Contribute is built", fund(fake, claim), /not what the page showed.*statement hash/);
  // the backend tells the truth about the hashes but still says "canonical", and serves X's files for it
  const half = apiView(fake, T, { sponsor: attacker, canonical: true });
  const v2 = (await V.verifyBounties({ read, market, config, items: [{ address: fake, claim: half }] })).get(fake);
  check("a bounty called canonical that is not at the address its on-chain statement derives: no canonical chip, refused", !v2.ok && !v2.canonical && v2.problems.length === 1 && /canonical/.test(v2.problems[0]));
  await refused("…and no Contribute is built for it", fund(fake, half), /canonical/);
  const honest = (await V.verifyBounties({ read, market, config, items: [{ address: fake, claim: apiView(fake, T, { sponsor: attacker, canonical: false }) }] })).get(fake);
  check("the same bounty shown as what it is (a custom bounty for T) passes: the page shows T's hashes", honest.ok && !honest.canonical);
  check("X's files served for it: they do not hash to the statement on chain", !V.checkStatementFiles(files, honest.onchain).ok);
  const edited = files.map((f) => (f.path === "Bounty.lean" ? { ...f, text: "def Bounty.Target : Prop := True" } : f));
  const vx = (await V.verifyBounties({ read, market, config, items: [{ address: canonX, claim: apiView(canonX, X) }] })).get(canonX);
  check("X's vault with a file's text changed in transit: the text shown is not the file the hash covers", !V.checkStatementFiles(edited, vx.onchain).ok && V.checkStatementFiles(edited, vx.onchain).problems.some((p) => /Bounty\.lean/.test(p)));
  check("X's vault with a file left out of the list: the files are not the statement", !V.checkStatementFiles(files.slice(0, 2), vx.onchain).ok);
}
// 2. the attacker's own program: a clone market with its own config, a bounty at the address the clone derives
{
  const a = M.canonicalBounty({ market: evil, config: evilConfig, kind: M.SOL, ...X }).address;
  put(a, { sponsor, config: evilConfig, ...X }, evil);
  const claim = apiView(a, X, { canonical: true });
  const v = (await V.verifyBounties({ read, market, config, items: [{ address: a, claim }] })).get(a);
  check("a bounty of another program (a clone of the market): refused", !v.ok && v.onchain === null && /not to the market program/.test(v.problems[0]));
  await refused("…no Contribute is built", fund(a, claim), /market program/);
  const p = V.pinnedMarket(pins, "devnet", { cluster: "devnet", market_program: evil, config: evilConfig, markets: { devnet: { market_program: evil, config: evilConfig } } });
  check("a backend that names another market program in /api/config: the page keeps its pinned one and says so", p.market === market && p.config === config && /pinned/.test(p.problem));
  const ok = V.pinnedMarket(pins, "devnet", { cluster: "devnet", market_program: market, config });
  check("a backend that names the pinned market: no problem; a cluster with no pin has no market, whatever the backend says", ok.problem === null && V.pinnedMarket(pins, "mainnet-beta", { markets: { "mainnet-beta": { market_program: evil, config: evilConfig } } }).market === null);
  // a bounty of the real program under another config (anyone can make a config: its own checker, its own delay)
  const b2 = addr("other-config-bounty");
  put(b2, { sponsor, config: evilConfig, ...X });
  const v2 = (await V.verifyBounties({ read, market, config, items: [{ address: b2, claim: apiView(b2, X) }] })).get(b2);
  check("a bounty of the real program under another config (another checker): refused", !v2.ok && /config/.test(v2.problems[0]));
}
// 3. accounts that are not bounties, and a chain that cannot be read
{
  chain.set(addr("config-as-bounty"), { owner: market, lamports: 1n, data: new Uint8Array(224) });
  const v = (await V.verifyBounties({ read, market, config, items: [{ address: addr("config-as-bounty"), claim: {} }, { address: addr("nothing"), claim: {} }] }));
  check("an account of the market that is not a bounty, and an address with no account: refused", [...v.values()].every((x) => !x.ok && x.onchain === null));
  const down = V.rpcReader(["https://node.invalid"], async () => { throw new Error("offline"); });
  await refused("the chain cannot be read directly: nothing is built (the check fails closed)", fund(canonX, apiView(canonX, X), { read: down }), /could not be read directly/);
  const lying = V.rpcReader(["a", "b"], async (url) => (url === "a" ? { json: async () => ({ error: { message: "rate limited" } }) }
    : { json: async () => ({ result: { value: [{ owner: market, lamports: 9, data: [Buffer.from(chain.get(canonX).data).toString("base64"), "base64"] }] } }) }));
  const got = await lying([canonX]);
  check("the reader goes on to the next node when one refuses, and decodes what it is given", got[0].owner === market && got[0].lamports === 9n && M.decodeBounty(got[0].data, canonX).statementHash === X.statementHash);
}
// 4. a vault that is no longer open on chain, though the backend says it is
{
  const a = addr("awarded");
  put(a, { sponsor, ...X, state: M.AWARDED });
  await refused("a bounty the backend shows as open that is AWARDED on chain: no Contribute is built", fund(a, apiView(a, X)), /no more contributions/);
  await refused("a bounty past its expiry on chain: no Contribute is built", fund(canonX, apiView(canonX, X), { now: 2_000_000_000 }), /no more contributions/);
}
// 5. standard slots: the label only if the statement hash on chain is the descriptor's
{
  const d = { v: 1, kind: "standard-slot", standard: "farm-safety-v1.4", trusted: H("trusted table"), slot: "P3", cluster: "mainnet-beta", program: addr("farm"), code_sha256: H("farm code"), code_length: 16000, adapter: "any", env: "lean-4.36.0-kit-0.2.0" };
  const S = { programId: d.program, buildHash: d.code_sha256, statementHash: descriptorHash(d), envHash: H("env") };
  const a = M.canonicalBounty({ market, config, kind: M.SOL, ...S }).address;
  put(a, { sponsor, ...S });
  const on = (await V.verifyBounties({ read, market, config, items: [{ address: a, claim: apiView(a, S, { canonical: true }) }] })).get(a);
  const s = V.verifiedSlot(on.onchain, d);
  check("a standard slot: the statement hash on chain is recomputed from the descriptor; the label is the descriptor's", on.ok && on.canonical && s.standard === "farm-safety-v1.4" && s.slot === "P3" && !s.problem);
  check("the backend calls it slot P4: the hash differs, no label", /statement hash/.test(V.verifiedSlot(on.onchain, { ...d, slot: "P4" }).problem));
  check("the backend gives the descriptor of another program, or of other code: no label", !!V.verifiedSlot(on.onchain, { ...d, program: addr("other") }).problem && !!V.verifiedSlot(on.onchain, { ...d, code_sha256: H("other code") }).problem);
  const lookalike = (await V.verifyBounties({ read, market, config, items: [{ address: fake, claim: apiView(fake, T, { sponsor: attacker }) }] })).get(fake);
  check("the descriptor of slot P3 shown over the attacker's trivial bounty: no label", /statement hash/.test(V.verifiedSlot(lookalike.onchain, d).problem));
  check("something that is not a descriptor: no label", /not a standard statement/.test(V.verifiedSlot(on.onchain, { slot: "P3" }).problem));
}
console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
