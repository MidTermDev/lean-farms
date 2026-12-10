#!/usr/bin/env node
// The release, refund and buyback cranks as a process of their own (server/crank.mjs has the logic), for a deployment
// whose backend holds no key: this reads the chain itself (the bounties and receipts, the market config, the
// treasury) and sends what is due. Release, RefundContribution and Refund are open to anyone and pay recorded
// recipients; the buyback key can only run capped buybacks with a min_out.
//   RPC_URL, MARKET_PROGRAM, MARKET_CONFIG, TREASURY_PROGRAM, TREASURY_CONFIG, CLUSTER (devnet),
//   MARKET_SUPERSEDED ("program:config,…": earlier market programs, whose bounties are still released and refunded),
//   CRANK_KEY and BUYBACK_KEY (keypair files; either may be left out), RELEASE_EVERY (30 s), BUYBACK_EVERY (300 s),
//   CRANK_FLOOR, CRANK_DAILY_BUDGET, CRANK_MOST, CRANK_TOPUP (server/crank.mjs: the crank pays fees, never an account's rent)
import { rpcClient, signer } from "../server/chain.mjs";
import * as M from "../web/src/market.js";
import { crankPass, buybackPlan, sendIx, readBounties, readReceipts } from "../server/crank.mjs";

const env = process.env, CLUSTER = env.CLUSTER || "devnet";
const MARKET = env.MARKET_PROGRAM, CONFIG = env.MARKET_CONFIG, TREASURY = env.TREASURY_PROGRAM || "", TCONFIG = env.TREASURY_CONFIG || "";
if (!MARKET || !CONFIG || !(env.CRANK_KEY || env.BUYBACK_KEY)) { console.error("MARKET_PROGRAM, MARKET_CONFIG and CRANK_KEY or BUYBACK_KEY are needed"); process.exit(2); }
// superseded market programs whose bounties are still released and refunded: "program:config", separated by commas
const OLD = String(env.MARKET_SUPERSEDED || "").split(",").map((x) => x.trim().split(":")).filter((x) => x.length === 2 && x.every(M.isKey)).map(([program, config]) => ({ program, config }));
const RPC = rpcClient(env.RPC_URL || (CLUSTER === "devnet" ? "https://api.devnet.solana.com" : "https://api.mainnet-beta.solana.com"));
const S = { bounties: new Map(), config: null, configs: {}, treasury: null }, ctx = { S, RPC, M, MARKET, CONFIG, TREASURY, TCONFIG, CLUSTER, env };
const b64 = (s) => Buffer.from(s, "base64"), plain = (a) => JSON.parse(JSON.stringify(a, (_, v) => (typeof v === "bigint" ? v.toString() : v)));
const at = { encoding: "base64", commitment: "confirmed" };

async function readMarket() {
  const bounties = new Map();
  for (const m of [{ program: MARKET, config: CONFIG }, ...OLD]) {
    const c = await RPC.call("getAccountInfo", [m.config, at]);
    const cfg = c?.value?.owner === m.program ? M.decodeConfig(b64(c.value.data[0])) : null;
    if (!cfg) continue;
    S.configs[m.config] = cfg;
    m.v1 = !!cfg.v1; // (a superseded program's layout is its config's)
    if (m.config === CONFIG) S.config = cfg;
    const receipts = m.v1 ? new Map() : await readReceipts(RPC, M, m.program);
    for (const b of await readBounties(RPC, M, m)) bounties.set(b.address, { address: b.address, live: true, market: m.program, lamports: b.lamports.toString(), account: plain(b.account), receipts: receipts.get(b.address) || [] });
  }
  S.bounties = bounties;
}
async function readTreasury() {
  const r = await RPC.call("getAccountInfo", [TCONFIG, at]);
  S.treasury = r?.value?.owner === TREASURY ? { ...plain(M.decodeTreasury(b64(r.value.data[0]))), lamports: String(r.value.lamports) } : null;
}

if (env.CRANK_KEY) {
  const key = signer(env.CRANK_KEY), tried = {};
  console.log(`release and refund crank on, fee payer ${key.publicKey}, node ${RPC.host}`);
  const pass = async () => { try { await readMarket(); await crankPass(ctx, key, tried); } catch (e) { console.log("release crank:", e.message); } };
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
