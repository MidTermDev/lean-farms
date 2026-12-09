// node server/test/farms.mjs
// The reference farm on two clusters (DESIGN.md §9.11), on fake chains: the relay's rule for farm transactions, the
// relay for the other cluster (reads, limits, only the configured farm program's transactions), the farms list and
// the positions lookup (and what they answer when a node refuses the scan), /api/config, and that nothing of the
// other cluster is relayed until a farm program is configured there.
import { farmTransaction } from "../farms.mjs";
import * as M from "../../web/src/market.js";
import * as F from "../../web/src/farm.js";
import { buildTransaction } from "../chain.mjs";
import { boot, api } from "./harness.mjs";
import { addr, keyOf, newWorld, setProgram, setAccount } from "./world.mjs";
import { startFakeRpc } from "./fake-rpc.mjs";
import { addFarm } from "./farmworld.mjs";

let passed = 0, failed = 0;
const check = (what, ok, detail = "") => { ok ? passed++ : failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${!ok && detail ? ` (${detail})` : ""}`); };
const user = keyOf("farm-user"), U = user.publicKey, bh = addr("blockhash");
const DEV = addr("devnet-farm-program"), MAIN = addr("mainnet-farm-program"), LEAN = "B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111", LSOL = "LSoLDHpfdqaM4DSe76EX5Yj72ZT14UgLQFb7964QCib";
const WALLET = ["ComputeBudget111111111111111111111111111111"];
const rule = (ixs, farm = MAIN) => farmTransaction(ixs.map((i) => ({ program: i.programId, keys: i.keys.map((k) => k.pubkey), data: Buffer.from(i.data) })), { farm, system: M.SYSTEM, tokens: [M.TOKEN, M.TOKEN_2022], ata: M.ATA, walletPrograms: WALLET });
const k = (n) => addr(n);

// ---- the rule ----
const a = { program: MAIN, farm: k("f"), position: k("p"), user: U, authority: k("auth"), userToken: k("ut") };
const stake = F.stake({ ...a, stakeVault: k("sv"), stakeMint: LSOL, amount: 5 }), claim = F.claim({ ...a, rewardVault: k("rv"), rewardMint: LEAN, tokenProgram: M.TOKEN_2022 });
const exit = F.exit({ ...a, stakeVault: k("sv"), stakeMint: LSOL });
const mk = (to, space, owner) => F.createAccount({ from: U, to, space, owner });
const transfer = (to, n) => ({ programId: M.SYSTEM, keys: [{ pubkey: U, isSigner: true, isWritable: true }, { pubkey: to, isSigner: false, isWritable: true }], data: Buffer.concat([Buffer.from([2, 0, 0, 0]), Buffer.from(new BigUint64Array([BigInt(n)]).buffer)]) });
const tokenTransfer = { programId: M.TOKEN, keys: [k("a"), k("m"), k("b"), U].map((pubkey) => ({ pubkey, isSigner: false, isWritable: true })), data: Buffer.from([12, 1, 0, 0, 0, 0, 0, 0, 0, 6]) };
check("rule: Stake with its new position account; Claim and Exit with the two token accounts made beside them (SPL Token and Token-2022)", rule([mk(k("p"), 96, MAIN), stake]) && rule([F.createAta({ payer: U, owner: U, mint: LEAN, tokenProgram: M.TOKEN_2022 }), F.createAta({ payer: U, owner: U, mint: LSOL }), claim, exit]));
check("rule: Open with the farm account and two vault token accounts, one of each token program", rule([mk(k("f"), 152, MAIN), mk(k("sv"), 165, M.TOKEN), F.initializeAccount({ account: k("sv"), mint: LSOL, owner: k("auth") }),
  mk(k("rv"), 170, M.TOKEN_2022), F.initializeAccount({ account: k("rv"), mint: LEAN, owner: k("auth"), tokenProgram: M.TOKEN_2022 }), F.open({ ...a, funder: U, funderToken: k("ft"), rewardVault: k("rv"), rewardMint: LEAN, stakeVault: k("sv"), bump: 254, rate: 1, start: 5, end: 9 })]));
check("rule: a farm instruction of another program id (devnet's, or anyone's) is not this cluster's", !rule([{ ...stake, programId: DEV }]) && !rule([stake], DEV) && !rule([stake], ""));
check("rule: a SOL transfer or a token transfer beside a farm instruction is refused; so is a transfer alone", !rule([stake, transfer(k("x"), 1)]) && !rule([stake, tokenTransfer]) && !rule([transfer(k("x"), 1)]) && !rule([tokenTransfer]));
check("rule: an account made for another program, an oversized one, or a token account of the wrong size is refused", !rule([mk(k("p"), 96, k("other-program")), stake]) && !rule([mk(k("p"), 2000, MAIN), stake]) && !rule([mk(k("v"), 200, M.TOKEN), stake]) && !rule([mk(k("v"), 4000, M.TOKEN_2022), stake]) && !rule([mk(k("v"), 82, M.TOKEN), stake]));
check("rule: any other token instruction (a mint's creation, an approval, a close) is refused", [20, 4, 9, 7, 6].every((tag) => !rule([stake, { programId: M.TOKEN, keys: [], data: Buffer.concat([Buffer.from([tag]), Buffer.alloc(32)]) }])));
check("rule: one or two associated token accounts alone pass (the faucet's first step); three, or with anything else, do not", rule([F.createAta({ payer: U, owner: U, mint: LSOL })]) && rule([F.createAta({ payer: U, owner: U, mint: LSOL }), F.createAta({ payer: U, owner: U, mint: LEAN, tokenProgram: M.TOKEN_2022 })])
  && !rule([1, 2, 3].map(() => F.createAta({ payer: U, owner: U, mint: LSOL }))) && !rule([F.createAta({ payer: U, owner: U, mint: LSOL }), transfer(k("x"), 1)]) && !rule([]));
check("rule: more than four farm instructions in one transaction are refused", !rule([stake, claim, exit, stake, claim]));

// ---- two clusters ----
const main = newWorld();
setProgram(main, MAIN, { so: Buffer.from("the mainnet farm build ".repeat(400)) });
const mf = addFarm(main, { program: MAIN, name: "main", stake: { mint: LSOL, decimals: 9 }, reward: { mint: LEAN, decimals: 6, token2022: true, extensions: [[18, 64], [19, 120]] }, rate: 2500, start: 300_000_100, end: 300_900_100, total: 7_000_000_000n,
  positions: [{ owner: U, amount: 7_000_000_000n }] });
const mrpc = await startFakeRpc(main);
const send = async (h, ixs, cluster, signers = []) => {
  const tx = buildTransaction(ixs, U, bh, [user, ...signers]);
  return (await api(h, `/api/rpc${cluster ? `?cluster=${cluster}` : ""}`, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "sendTransaction", params: [tx.bytes.toString("base64"), { encoding: "base64" }] }) })).json;
};
const rpc = async (h, method, params, cluster) => (await api(h, `/api/rpc${cluster ? `?cluster=${cluster}` : ""}`, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) })).json;

{ // devnet only: nothing of mainnet is relayed
  const h = await boot({ port: 18610, env: { MAINNET_RPC_URL: mrpc.url, FARM_PROGRAM: DEV } });
  try {
    setProgram(h.w, DEV, { so: Buffer.from("the devnet farm build ".repeat(400)) });
    const df = addFarm(h.w, { program: DEV, name: "dev", stake: { mint: k("test-stake"), decimals: 6 }, reward: { mint: k("test-reward"), decimals: 6 }, rate: 10000, start: 300_000_050, end: 305_000_050 });
    const c = (await api(h, "/api/config")).json.farm, l = (await api(h, "/api/farms")).json;
    check("devnet only: /api/config names one cluster; the list has devnet's farm; the old fields are as before", Object.keys(c.clusters).join() === "devnet" && c.program === DEV && c.clusters.devnet.program === DEV && l.farms.length === 1 && l.farms[0].address === df.farm && l.farms[0].cluster === "devnet" && l.programs.devnet === DEV);
    check("devnet only: a read or a transaction for mainnet is not passed on", /nothing is passed on to mainnet-beta/.test((await rpc(h, "getSlot", [], "mainnet-beta")).error?.message || "") && !!(await send(h, [stake], "mainnet-beta")).error && main.sent.length === 0);
    check("devnet: the devnet farm's transaction is sent; mainnet's program id is refused there", !!(await send(h, [{ ...stake, programId: DEV }])).result && !!(await send(h, [stake])).error);
    check("an unknown cluster name is refused", !!(await rpc(h, "getSlot", [], "testnet")).error);
  } finally { h.stop(); }
}
{ // both clusters
  const h = await boot({ port: 18611, env: { MAINNET_RPC_URL: mrpc.url, FARM_PROGRAM: DEV, FARM_PROGRAM_MAINNET: MAIN, FARM_TOKEN2022: "mainnet-beta" } });
  try {
    setProgram(h.w, DEV, { so: Buffer.from("the devnet farm build ".repeat(400)) });
    const df = addFarm(h.w, { program: DEV, name: "dev", stake: { mint: k("test-stake"), decimals: 6 }, reward: { mint: k("test-reward"), decimals: 6 }, rate: 10000, start: 300_000_050, end: 305_000_050 });
    const c = (await api(h, "/api/config")).json.farm, l = (await api(h, "/api/farms")).json;
    check("both: /api/config names mainnet first, then devnet, each with its program; Token-2022 is taken where the configuration says", Object.keys(c.clusters).join() === "mainnet-beta,devnet" && c.clusters["mainnet-beta"].program === MAIN && c.clusters.devnet.program === DEV
      && c.clusters["mainnet-beta"].token2022 === true && c.clusters.devnet.token2022 === false && c.clusters["mainnet-beta"].faucet === undefined);
    check("both: the list has mainnet's farm first, each farm with its cluster", l.farms.map((f) => `${f.cluster}:${f.address}`).join() === `mainnet-beta:${mf.farm},devnet:${df.farm}` && Object.keys(l.errors).length === 0);
    const got = await rpc(h, "getMultipleAccounts", [[mf.farm, LEAN], { encoding: "base64" }], "mainnet-beta"), dev = await rpc(h, "getAccountInfo", [mf.farm, { encoding: "base64" }]);
    const mint = F.decodeMint(Buffer.from(got.result.value[1].data[0], "base64")), farm = F.decodeFarm(Buffer.from(got.result.value[0].data[0], "base64"));
    check("both: a mainnet read goes to the mainnet node (the farm and its Token-2022 reward mint are there, not on devnet), and decodes", got.result.value[0].owner === MAIN && dev.result.value === null && farm.rate === 2500n && farm.stakeVault === mf.stakeVault
      && got.result.value[1].owner === M.TOKEN_2022 && mint.decimals === 6 && mint.extensions.join() === "metadata pointer,token metadata" && mint.riskyExtensions.length === 0);
    const before = main.sent.length, devSent = h.w.sent.length;
    check("both: the mainnet farm's transactions are sent to mainnet (Stake with its position; Claim and Exit)", !!(await send(h, [mk(keyOf("pos").publicKey, 96, MAIN), { ...stake, keys: stake.keys.map((x, i) => (i === 1 ? { ...x, pubkey: keyOf("pos").publicKey, isSigner: true } : x)) }], "mainnet-beta", [keyOf("pos")])).result
      && !!(await send(h, [F.createAta({ payer: U, owner: U, mint: LEAN, tokenProgram: M.TOKEN_2022 }), claim, exit], "mainnet-beta")).result && main.sent.length === before + 2 && h.w.sent.length === devSent);
    const market = M.submit({ market: h.market, prover: U, bounty: h.B.counter, payee: U, commitment: "a".repeat(64) });
    check("both: to mainnet nothing else is sent: not a transfer, not the devnet farm's instruction, not a market instruction, not a transfer beside a farm instruction",
      !!(await send(h, [transfer(k("x"), 5)], "mainnet-beta")).error && !!(await send(h, [{ ...stake, programId: DEV }], "mainnet-beta")).error && !!(await send(h, [market], "mainnet-beta")).error
      && !!(await send(h, [stake, transfer(k("x"), 5)], "mainnet-beta")).error && main.sent.length === before + 2);
    check("both: on devnet the mainnet farm's instruction is refused, and devnet's own still goes", !!(await send(h, [stake])).error && !!(await send(h, [{ ...stake, programId: DEV }])).result);
    check("both: a method off the list is refused for mainnet too", /not passed on/.test((await rpc(h, "getProgramAccounts", [MAIN], "mainnet-beta")).error?.message || ""));
    const pos = (await api(h, `/api/farms/positions?owner=${U}&cluster=mainnet-beta`)).json, none = (await api(h, `/api/farms/positions?owner=${U}`)).json;
    check("both: a wallet's positions are found on the cluster asked for", pos.positions.length === 1 && pos.positions[0].address === mf.positions[0] && F.decodePosition(Buffer.from(pos.positions[0].data, "base64")).amount === 7_000_000_000n && none.positions.length === 0 && pos.cluster === "mainnet-beta");
    // sends are limited per address: twelve a minute for the other cluster, counted apart from devnet's
    let refused = 0; for (let i = 0; i < 14; i++) { const r = await api(h, "/api/rpc?cluster=mainnet-beta", { method: "POST", headers: { "Content-Type": "application/json", "X-Real-IP": "198.51.100.9" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "sendTransaction", params: ["AA==", { encoding: "base64" }] }) }); if (r.status === 429) refused++; }
    const still = await api(h, "/api/rpc", { method: "POST", headers: { "Content-Type": "application/json", "X-Real-IP": "198.51.100.9" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getSlot", params: [] }) });
    check("both: a thirteenth send to mainnet within a minute from one address is refused (429); its devnet reads go on", refused === 2 && still.status === 200 && still.json.result > 0);
  } finally { h.stop(); }
}
{ // a mainnet node that refuses getProgramAccounts (a public node may): the page is told, nothing breaks
  const strict = newWorld(); for (const [key, v] of main.accounts) strict.accounts.set(key, v);
  const srpc = await startFakeRpc(strict, 0, { refuse: ["getProgramAccounts"] });
  const h = await boot({ port: 18612, env: { MAINNET_RPC_URL: srpc.url, FARM_PROGRAM: DEV, FARM_PROGRAM_MAINNET: MAIN } });
  try {
    const l = (await api(h, "/api/farms")).json, pos = await api(h, `/api/farms/positions?owner=${U}&cluster=mainnet-beta`);
    check("a node that refuses the scan: the list answers with the cluster's error and no farm of it; the positions lookup answers 200 with an error and none", l.farms.every((f) => f.cluster !== "mainnet-beta") && /did not answer/.test(l.errors["mainnet-beta"] || "") && l.programs["mainnet-beta"] === MAIN
      && pos.status === 200 && pos.json.positions.length === 0 && /did not answer/.test(pos.json.error || ""));
    const read = await rpc(h, "getMultipleAccounts", [[mf.farm, mf.positions[0]], { encoding: "base64" }], "mainnet-beta");
    check("…and the farm and a remembered position are still read by address", read.result.value[0].owner === MAIN && F.decodePosition(Buffer.from(read.result.value[1].data[0], "base64")).owner === U);
  } finally { h.stop(); srpc.server.close(); }
}
{ // a superseded program on the market's cluster: its farms are listed, marked, after the program in force's; its transactions still go; its positions are found
  const OLD = addr("old-devnet-farm-program");
  const h = await boot({ port: 18613, env: { MAINNET_RPC_URL: mrpc.url, FARM_PROGRAM: DEV, FARM_PROGRAM_SUPERSEDED: OLD, FARM_TOKEN2022: "devnet" } });
  try {
    const nf = addFarm(h.w, { program: DEV, name: "new", stake: { mint: k("s9"), decimals: 9 }, reward: { mint: k("r22"), decimals: 6, token2022: true, extensions: [[18, 64], [19, 90]] }, rate: 10000, start: 300_000_050, end: 305_000_050 });
    const of = addFarm(h.w, { program: OLD, name: "old", stake: { mint: k("s6"), decimals: 6 }, reward: { mint: k("r6"), decimals: 6 }, rate: 10000, start: 299_000_050, end: 304_000_050, total: 5n, positions: [{ owner: U, amount: 5n }] });
    const c = (await api(h, "/api/config")).json.farm, l = (await api(h, "/api/farms")).json, pos = (await api(h, `/api/farms/positions?owner=${U}`)).json;
    check("superseded: the configuration names the program in force and the one it superseded; devnet's program takes Token-2022", c.program === DEV && c.clusters.devnet.program === DEV && c.clusters.devnet.superseded.join() === OLD && c.clusters.devnet.token2022 === true);
    check("superseded: the list has the farm of the program in force, then the superseded program's, marked; the wallet's position there is found", l.farms.map((f) => `${f.address}:${!!f.superseded}`).join() === `${nf.farm}:false,${of.farm}:true` && l.farms[1].program === OLD
      && pos.positions.length === 1 && pos.positions[0].address === of.positions[0]);
    check("superseded: transactions of both programs are sent (an Exit from the old one, a Claim of a Token-2022 reward on the new one); any other program's are not", !!(await send(h, [{ ...exit, programId: OLD }])).result && !!(await send(h, [F.createAta({ payer: U, owner: U, mint: k("r22"), tokenProgram: M.TOKEN_2022 }), { ...claim, programId: DEV }])).result
      && !!(await send(h, [{ ...exit, programId: MAIN }])).error);
  } finally { h.stop(); }
}
mrpc.server.close();
console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
