#!/usr/bin/env node
// Sets up the devnet demo of the reference farm (run once per program; DESIGN.md §9.10, §9.12), shaped like the
// farm intended for mainnet: the stake token an SPL Token test mint of 9 decimals with no freeze authority (its
// mint authority is the faucet's key), the reward token a Token-2022 test mint of 6 decimals carrying exactly the
// metadata pointer and token metadata extensions, with no mint and no freeze authority once the budget is minted,
// and one farm opened with the whole reward budget.
//   node scripts/farm-devnet.mjs            prints what it would do
//   node scripts/farm-devnet.mjs --send     does it, and writes the addresses into devnet.json (`farm`)
// The reward mint is made beforehand with spl-token (5.x), since its metadata needs the token-metadata interface,
// and named in devnet.json as farm.reward_mint with farm.reward_program:
//   spl-token create-token --program-id TokenzQdB… --enable-metadata --decimals 6 --fee-payer K --mint-authority K
//   spl-token initialize-metadata MINT NAME SYMBOL URI --update-authority <K's address> …; create-account MINT; mint MINT 70400 ACCOUNT;
//   spl-token authorize MINT mint --disable
// DEPLOYER (default ~/.config/lean-proof-market/devnet-deployer.json) pays; FAUCET_KEY (default
// ~/.config/lean-proof-market/devnet/faucet.json) is the stake token's mint authority. Devnet only.
import { readFileSync, writeFileSync, existsSync } from "node:fs";
import { homedir } from "node:os";
import { randomBytes } from "node:crypto";
import { rpcClient, signer, buildTransaction } from "../server/chain.mjs";
import * as M from "../web/src/market.js";
import * as F from "../web/src/farm.js";

const env = process.env, send = process.argv.includes("--send");
const dir = `${homedir()}/.config/lean-proof-market`;
const file = new URL("../devnet.json", import.meta.url).pathname, dev = JSON.parse(readFileSync(file, "utf8"));
if (dev.cluster !== "devnet") throw new Error("devnet only");
const RPC = rpcClient(dev.rpc), payer = signer(env.DEPLOYER ?? `${dir}/devnet-deployer.json`), faucet = signer(env.FAUCET_KEY ?? `${dir}/devnet/faucet.json`);
const PROGRAM = dev.programs.lean_farms ?? (() => { throw new Error("devnet.json: programs.lean_farms"); })();
const DEC = 9, UNIT = 10n ** 6n; // (the stake token's decimals; the reward token's unit)
// the demo farm: 0.01 reward tokens a slot for about two weeks of slots (devnet made about 4.17 slots a second when
// this was written: 5,040,000 slots), a budget of 50,400 reward tokens
const RATE = 10_000n, SLOTS = BigInt(env.FARM_SLOTS || 5_040_000), BUDGET = RATE * SLOTS;
const sleep = (ms) => new Promise((ok) => setTimeout(ok, ms));
const fresh = () => signer(randomBytes(32));
async function run(what, ixs, signers) {
  console.log(`${send ? "" : "(would) "}${what}`);
  if (!send) return null;
  const { value } = await RPC.call("getLatestBlockhash", [{ commitment: "confirmed" }]);
  const tx = buildTransaction(ixs, payer.publicKey, value.blockhash, [payer, ...signers]);
  const sig = await RPC.call("sendTransaction", [tx.bytes.toString("base64"), { encoding: "base64", preflightCommitment: "confirmed", maxRetries: 5 }]);
  for (let i = 0; i < 60; i++) {
    await sleep(1500);
    const st = (await RPC.call("getSignatureStatuses", [[sig]])).value[0];
    if (st?.err) throw new Error(`${what}: ${JSON.stringify(st.err)} (${sig})`);
    if (st && ["confirmed", "finalized"].includes(st.confirmationStatus)) { console.log(`  ${sig}`); return sig; }
  }
  throw new Error(`${what}: not confirmed (${sig})`);
}
const u8 = (v) => Uint8Array.of(v), cat = (...p) => Buffer.concat(p.map((x) => Buffer.from(x)));
const ix = (programId, keys, data) => ({ programId, keys: keys.map(([pubkey, isSigner, isWritable]) => ({ pubkey, isSigner, isWritable })), data });
// SPL Token InitializeMint2 (no freeze authority), MintTo, SetAuthority(mint authority → none)
const initMint = (mint, authority) => ix(M.TOKEN, [[mint, false, true]], cat(u8(20), u8(DEC), M.key(authority), u8(0)));
const dropMintAuthority = (mint, authority) => ix(M.TOKEN, [[mint, false, true], [authority, true, false]], cat(u8(6), u8(0), u8(0)));

const farm = dev.farm ?? {};
if (!farm.stake_mint) {
  const m = fresh();
  await run(`create the test stake token ${m.publicKey} (SPL Token, ${DEC} decimals, no freeze authority, mint authority the faucet ${faucet.publicKey})`,
    [F.createAccount({ from: payer.publicKey, to: m.publicKey, space: 82, owner: M.TOKEN }), initMint(m.publicKey, faucet.publicKey)], [m]);
  farm.stake_mint = m.publicKey; farm.faucet_authority = faucet.publicKey;
}
if (!farm.reward_mint || !farm.reward_program) throw new Error("devnet.json farm.reward_mint and farm.reward_program: make the Token-2022 reward mint first (see the head of this file)");
const RP = farm.reward_program;
if (send) writeFileSync(file, JSON.stringify({ ...dev, farm }, null, 1) + "\n");
if (!farm.demo) {
  const f = fresh(), sv = fresh(), rv = fresh(), [auth, bump] = F.authority(f.publicKey, PROGRAM);
  const slot = send ? await RPC.call("getSlot", [{ commitment: "confirmed" }]) : 0;
  const start = BigInt(slot) + 300n, end = start + SLOTS; // starts about two minutes after it is opened
  const vault = (k, mint, tokenProgram) => [F.createAccount({ from: payer.publicKey, to: k.publicKey, space: 165, owner: tokenProgram }), F.initializeAccount({ account: k.publicKey, mint, owner: auth, tokenProgram })];
  await run(`open the demo farm ${f.publicKey}: ${RATE} units a slot from slot ${start} to ${end} (budget ${BUDGET / UNIT} reward tokens), authority ${auth}`,
    [F.createAccount({ from: payer.publicKey, to: f.publicKey, space: F.FARM_SIZE, owner: PROGRAM }), ...vault(sv, farm.stake_mint, M.TOKEN), ...vault(rv, farm.reward_mint, RP),
      F.open({ program: PROGRAM, farm: f.publicKey, funder: payer.publicKey, funderToken: F.ata(payer.publicKey, farm.reward_mint, RP), rewardVault: rv.publicKey, rewardMint: farm.reward_mint,
        authority: auth, stakeVault: sv.publicKey, bump, rate: RATE, start, end, tokenProgram: RP })], [f, sv, rv]);
  Object.assign(farm, { demo: f.publicKey, demo_authority: auth, demo_stake_vault: sv.publicKey, demo_reward_vault: rv.publicKey, demo_rate: String(RATE), demo_start: String(start), demo_end: String(end) });
}
if (send) { writeFileSync(file, JSON.stringify({ ...dev, farm }, null, 1) + "\n"); console.log("devnet.json updated"); }
console.log(JSON.stringify(farm, null, 1));
