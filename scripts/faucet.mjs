#!/usr/bin/env node
// The test-token faucet of the devnet farm (DESIGN.md §9.10), as a process of its own on the machine that holds the
// mint-authority key of the test stake token: the backend holds no key and only queues requests (server/farms.mjs).
// Loop: GET /internal/faucet (the checker's bearer token) → for each waiting wallet, mint FAUCET_AMOUNT of FAUCET_MINT
// into the wallet's associated token account, which must exist already (the visitor creates it and pays its rent:
// this key pays one transaction fee per grant and nothing else), then POST /internal/faucet with the signature or
// the reason. The key can mint this one devnet test token and holds a little devnet SOL for fees: nothing else.
//   API_URL, LPM_TOKEN_FILE (or LPM_TOKEN), RPC_URL, FAUCET_KEY (keypair file), FAUCET_MINT, FAUCET_AMOUNT (base units)
import { readFileSync } from "node:fs";
import { rpcClient, signer, buildTransaction } from "../server/chain.mjs";
import * as F from "../web/src/farm.js";

const env = process.env;
const API = env.API_URL, MINT = env.FAUCET_MINT, AMOUNT = BigInt(env.FAUCET_AMOUNT || "1000000000");
if (!API || !MINT || !env.FAUCET_KEY) { console.error("API_URL, FAUCET_MINT and FAUCET_KEY are needed"); process.exit(2); }
if ((env.CLUSTER || "devnet") !== "devnet") { console.error("the faucet is for devnet only"); process.exit(2); }
const token = env.LPM_TOKEN || readFileSync(env.LPM_TOKEN_FILE, "utf8").trim();
const RPC = rpcClient(env.RPC_URL || "https://api.devnet.solana.com"), key = signer(env.FAUCET_KEY);
const api = async (method, body) => {
  const r = await fetch(`${API}/internal/faucet`, { method, headers: { authorization: `Bearer ${token}`, "content-type": "application/json" }, body: body && JSON.stringify(body), signal: AbortSignal.timeout(20000) });
  if (!r.ok) throw new Error(`${method} /internal/faucet: HTTP ${r.status}`);
  return r.json();
};
const sleep = (ms) => new Promise((ok) => setTimeout(ok, ms));
console.log(`faucet on: mint ${MINT}, ${AMOUNT} base units a grant, authority ${key.publicKey}, node ${RPC.host}`);

async function grant(wallet) {
  const to = F.ata(wallet, MINT);
  const acc = (await RPC.call("getAccountInfo", [to, { encoding: "base64", commitment: "confirmed" }]))?.value;
  const t = acc && acc.owner === "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA" ? F.decodeTokenAccount(Buffer.from(acc.data[0], "base64")) : null;
  if (!t || t.mint !== MINT || t.owner !== wallet || t.state !== 1) return { error: "the wallet has no token account for the test token yet: create it first (the page does), then ask again" };
  const { value } = await RPC.call("getLatestBlockhash", [{ commitment: "confirmed" }]);
  const tx = buildTransaction([F.mintTo({ mint: MINT, to, authority: key.publicKey, amount: AMOUNT })], key.publicKey, value.blockhash, [key]);
  const signature = await RPC.call("sendTransaction", [tx.bytes.toString("base64"), { encoding: "base64", preflightCommitment: "confirmed", maxRetries: 5 }]);
  for (let i = 0; i < 40; i++) {
    await sleep(1500);
    const st = (await RPC.call("getSignatureStatuses", [[signature]])).value[0];
    if (st?.err) return { error: "the mint transaction failed" };
    if (st && ["confirmed", "finalized"].includes(st.confirmationStatus)) return { signature };
  }
  return { error: "the mint transaction was not confirmed in a minute: ask again" };
}

for (;;) {
  let jobs = [];
  try { jobs = (await api("GET")).jobs; } catch (e) { console.log(e.message); }
  for (const j of jobs) {
    let r;
    try { r = j.mint !== MINT ? { error: "the faucet serves another mint" } : await grant(j.wallet); } catch (e) { r = { error: "the faucet could not reach the node: ask again" }; console.log(`${j.wallet}: ${e.message}`); }
    console.log(`${j.wallet}: ${r.signature || r.error}`);
    try { await api("POST", { wallet: j.wallet, ...r }); } catch (e) { console.log(e.message); }
  }
  await sleep(jobs.length ? 1000 : 4000);
}
