// The two cranks, each on only when its key is given (a keypair file; never logged). They run inside the backend
// (startCranks) or apart from it, on a machine that holds the keys (scripts/crank.mjs: the public deployment):
//   CRANK_KEY    pays for Release once a bounty's veto window has passed (anyone may; payouts go to recorded keys);
//                looks every RELEASE_EVERY seconds (60)
//   BUYBACK_KEY  the treasury's buyback authority: every BUYBACK_EVERY seconds (3600), swaps fee SOL for $LEAN with a min_out taken from the pool
//                read just before and (on mainnet) Jupiter's price, the lower of the two less 1% (DESIGN.md §4.3)

import { signer, buildTransaction } from "./chain.mjs";

const now = () => Math.floor(Date.now() / 1000);

export async function sendIx(RPC, ix, key) {
  const { value } = await RPC.call("getLatestBlockhash", [{ commitment: "confirmed" }]);
  const tx = buildTransaction([ix], key.publicKey, value.blockhash, [key]);
  return RPC.call("sendTransaction", [tx.bytes.toString("base64"), { encoding: "base64", preflightCommitment: "confirmed" }]);
}

/** The Release instructions due now (awarded, veto window over, not tried in the last two minutes). */
export async function dueReleases({ S, M, MARKET }, tried = new Map()) {
  const out = [];
  for (const b of S.bounties.values()) {
    const a = b.account;
    if (!b.live || !a || a.state !== M.AWARDED || now() < a.awardTime + a.delay || Date.now() - (tried.get(b.address) || 0) < 120000) continue;
    const lean = a.kind === M.LEAN;
    if (lean && !S.config) continue;
    out.push({ address: b.address, ix: M.release(MARKET, b.address, a, S.config?.leanMint) });
  }
  return out;
}

/** The Buyback to send now, or null: fees ≥ 0.005 SOL, the interval passed; amount = min(max_in, fees). */
export async function buybackPlan({ S, RPC, M, TREASURY, TCONFIG, CLUSTER }, price = jupiterRate) {
  const t = S.treasury;
  if (!t) return null;
  const fees = BigInt(t.lamports) - BigInt(t.base);
  if (fees < 5_000_000n || now() < t.lastBuyback + t.interval) return null;
  const amount = fees < BigInt(t.maxIn) ? fees : BigInt(t.maxIn);
  const r = await RPC.call("getAccountInfo", [t.pool, { encoding: "base64", commitment: "confirmed" }]);
  const p = Buffer.from(r.value.data[0], "base64");
  if (p.length !== 256 || p.subarray(0, 8).toString() !== "LEANAMM1" || M.b58encode(p.subarray(16, 48)) !== M.NATIVE_MINT || M.b58encode(p.subarray(48, 80)) !== t.leanMint) throw new Error("the treasury's pool is not SOL/$LEAN");
  const fee = BigInt(p.readUInt16LE(12)), resA = p.readBigUInt64LE(208), resB = p.readBigUInt64LE(216);
  const net = amount * (10000n - fee);
  const fromPool = (net * resB) / (resA * 10000n + net);
  const rate = CLUSTER === "mainnet-beta" ? await price(t.leanMint) : null; // $LEAN per SOL, from outside
  const fromOutside = rate ? BigInt(Math.floor((Number(amount) / 1e9) * rate * 10 ** t.leanDecimals)) : fromPool;
  const minOut = ((fromPool < fromOutside ? fromPool : fromOutside) * 99n) / 100n;
  if (minOut <= 0n) return null;
  return { amount, minOut, ix: M.buyback({ treasury: TREASURY, tconfig: TCONFIG, ...t, auth: M.treasuryAuth(TCONFIG, TREASURY)[0],
    ammAuth: M.b58encode(p.subarray(176, 208)), vaultIn: M.b58encode(p.subarray(80, 112)), vaultOut: M.b58encode(p.subarray(112, 144)), amount, minOut }) };
}

async function jupiterRate(leanMint) {
  const sol = "So11111111111111111111111111111111111111112";
  const r = await fetch(`https://lite-api.jup.ag/price/v3?ids=${sol},${leanMint}`, { signal: AbortSignal.timeout(8000) });
  const j = await r.json();
  const a = j?.[sol]?.usdPrice, b = j?.[leanMint]?.usdPrice;
  return a > 0 && b > 0 ? a / b : null;
}

export function startCranks(ctx) {
  const { env } = ctx;
  if (env.CRANK_KEY) {
    const key = signer(env.CRANK_KEY), tried = new Map();
    console.log(`release crank on, fee payer ${key.publicKey}`);
    setInterval(async () => {
      try {
        for (const r of await dueReleases(ctx, tried)) {
          tried.set(r.address, Date.now());
          try { console.log(`release ${r.address}: ${await sendIx(ctx.RPC, r.ix, key)}`); } catch (e) { console.log(`release ${r.address}:`, e.message); }
        }
      } catch (e) { console.log("release crank:", e.message); }
    }, 1000 * Number(env.RELEASE_EVERY || 60));
  }
  if (env.BUYBACK_KEY && ctx.TREASURY && ctx.TCONFIG) {
    const key = signer(env.BUYBACK_KEY);
    console.log(`buyback crank on, authority ${key.publicKey}`);
    setInterval(async () => {
      try {
        if (ctx.S.treasury && ctx.S.treasury.buybackAuthority !== key.publicKey) return console.log("buyback: BUYBACK_KEY is not the treasury's buyback authority");
        const plan = await buybackPlan(ctx);
        if (plan) console.log(`buyback ${plan.amount} lamports, min_out ${plan.minOut}: ${await sendIx(ctx.RPC, plan.ix, key)}`);
      } catch (e) { console.log("buyback:", e.message); }
    }, 1000 * Number(env.BUYBACK_EVERY || 3600));
  }
}
