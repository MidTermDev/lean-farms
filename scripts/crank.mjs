#!/usr/bin/env node
// The release and buyback cranks as a process of their own (server/crank.mjs has the logic), for a deployment whose
// backend holds no key: this reads the chain itself (the awarded bounties, the market config, the treasury) and sends
// what is due. Release is open to anyone and pays recorded recipients; the buyback key can only run capped buybacks
// with a min_out.
//   RPC_URL, MARKET_PROGRAM, MARKET_CONFIG, TREASURY_PROGRAM, TREASURY_CONFIG, CLUSTER (devnet),
//   CRANK_KEY and BUYBACK_KEY (keypair files; either may be left out), RELEASE_EVERY (30 s), BUYBACK_EVERY (300 s)
import { rpcClient, signer } from "../server/chain.mjs";
import * as M from "../web/src/market.js";
import { dueReleases, buybackPlan, sendIx } from "../server/crank.mjs";

const env = process.env, CLUSTER = env.CLUSTER || "devnet";
const MARKET = env.MARKET_PROGRAM, CONFIG = env.MARKET_CONFIG, TREASURY = env.TREASURY_PROGRAM || "", TCONFIG = env.TREASURY_CONFIG || "";
if (!MARKET || !CONFIG || !(env.CRANK_KEY || env.BUYBACK_KEY)) { console.error("MARKET_PROGRAM, MARKET_CONFIG and CRANK_KEY or BUYBACK_KEY are needed"); process.exit(2); }
const RPC = rpcClient(env.RPC_URL || (CLUSTER === "devnet" ? "https://api.devnet.solana.com" : "https://api.mainnet-beta.solana.com"));
const S = { bounties: new Map(), config: null, treasury: null }, ctx = { S, RPC, M, MARKET, CONFIG, TREASURY, TCONFIG, CLUSTER };
const b64 = (s) => Buffer.from(s, "base64"), plain = (a) => JSON.parse(JSON.stringify(a, (_, v) => (typeof v === "bigint" ? v.toString() : v)));
const at = { encoding: "base64", commitment: "confirmed" };

async function readMarket() {
  const c = await RPC.call("getAccountInfo", [CONFIG, at]);
  S.config = c?.value?.owner === MARKET ? M.decodeConfig(b64(c.value.data[0])) : null;
  // the official config's bounties in state AWARDED (byte 8 = 2)
  const list = await RPC.call("getProgramAccounts", [MARKET, { ...at, filters: [{ dataSize: M.BOUNTY_SIZE }, { memcmp: { offset: 0, bytes: M.b58encode(Buffer.from("LPMBNTY1")) } },
    { memcmp: { offset: 8, bytes: M.b58encode(Buffer.from([M.AWARDED])) } }, { memcmp: { offset: 16, bytes: CONFIG } }] }]);
  S.bounties = new Map(list.map((a) => [a.pubkey, { address: a.pubkey, live: true, account: plain(M.decodeBounty(b64(a.account.data[0]), a.pubkey)) }]));
}
async function readTreasury() {
  const r = await RPC.call("getAccountInfo", [TCONFIG, at]);
  S.treasury = r?.value?.owner === TREASURY ? { ...plain(M.decodeTreasury(b64(r.value.data[0]))), lamports: String(r.value.lamports) } : null;
}

if (env.CRANK_KEY) {
  const key = signer(env.CRANK_KEY), tried = new Map();
  console.log(`release crank on, fee payer ${key.publicKey}, node ${RPC.host}`);
  const pass = async () => {
    try {
      await readMarket();
      for (const r of await dueReleases(ctx, tried)) {
        tried.set(r.address, Date.now());
        try { console.log(`release ${r.address}: ${await sendIx(RPC, r.ix, key)}`); } catch (e) { console.log(`release ${r.address}:`, e.message); }
      }
    } catch (e) { console.log("release crank:", e.message); }
  };
  pass(); setInterval(pass, 1000 * Number(env.RELEASE_EVERY || 30));
}
if (env.BUYBACK_KEY && TREASURY && TCONFIG) {
  const key = signer(env.BUYBACK_KEY);
  console.log(`buyback crank on, authority ${key.publicKey}`);
  setInterval(async () => {
    try {
      await readTreasury();
      if (!S.treasury) return;
      if (S.treasury.buybackAuthority !== key.publicKey) return console.log("buyback: BUYBACK_KEY is not the treasury's buyback authority");
      const plan = await buybackPlan(ctx);
      if (plan) console.log(`buyback ${plan.amount} lamports, min_out ${plan.minOut}: ${await sendIx(RPC, plan.ix, key)}`);
    } catch (e) { console.log("buyback:", e.message); }
  }, 1000 * Number(env.BUYBACK_EVERY || 300));
}
