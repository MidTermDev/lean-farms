// The two cranks, each on only when its key is given (a keypair file; never logged). They run inside the backend
// (startCranks) or apart from it, on a machine that holds the keys (scripts/crank.mjs: the public deployment):
//   CRANK_KEY    pays for what anyone may send: Release once a bounty's veto window has passed, and, once a bounty
//                is unawarded past expiry + grace (or cancelled, or paid), RefundContribution for each receipt,
//                the sponsor's Refund and the close (payouts and refunds go to recorded keys; the crank chooses
//                nothing); looks every RELEASE_EVERY seconds (60)
//   BUYBACK_KEY  the treasury's buyback authority: every BUYBACK_EVERY seconds (3600), swaps fee SOL for $LEAN with a min_out taken from the pool
//                read just before and (on mainnet) Jupiter's price, the lower of the two less 1% (DESIGN.md §4.3)

import { signer, buildTransaction } from "./chain.mjs";

const now = () => Math.floor(Date.now() / 1000);
const at = { encoding: "base64", commitment: "confirmed" };

export async function sendIxs(RPC, ixs, key) {
  const { value } = await RPC.call("getLatestBlockhash", [{ commitment: "confirmed" }]);
  const tx = buildTransaction(ixs, key.publicKey, value.blockhash, [key]);
  return RPC.call("sendTransaction", [tx.bytes.toString("base64"), { encoding: "base64", preflightCommitment: "confirmed" }]);
}
export const sendIx = (RPC, ix, key) => sendIxs(RPC, [ix], key);

/** Every receipt of a market program, by bounty: Map(bounty → [{ address, bounty, contributor, amount (string) }]). */
export async function readReceipts(RPC, M, program) {
  const list = await RPC.call("getProgramAccounts", [program, { ...at, filters: M.receiptFilters() }]);
  const by = new Map();
  for (const a of list) {
    const r = M.decodeReceipt(Buffer.from(a.account.data[0], "base64"), a.pubkey);
    if (!r) continue;
    if (!by.has(r.bounty)) by.set(r.bounty, []);
    by.get(r.bounty).push({ ...r, amount: r.amount.toString() });
  }
  for (const l of by.values()) l.sort((x, y) => (x.address < y.address ? -1 : 1));
  return by;
}
/** The bounties of one config of a market program (a superseded program's with `v1`), decoded, with their lamports. */
export async function readBounties(RPC, M, { program, config, v1 = false }) {
  const list = await RPC.call("getProgramAccounts", [program, { ...at, filters: [{ dataSize: v1 ? M.V1.BOUNTY_SIZE : M.BOUNTY_SIZE },
    { memcmp: { offset: 0, bytes: M.b58encode(Buffer.from(v1 ? M.V1.BOUNTY_MAGIC : M.BOUNTY_MAGIC)) } }, { memcmp: { offset: 16, bytes: config } }] }]);
  return list.map((a) => ({ address: a.pubkey, lamports: BigInt(a.account.lamports), account: M.decodeBounty(Buffer.from(a.account.data[0], "base64"), a.pubkey) })).filter((b) => b.account && b.account.config === config);
}

/** Everything anyone may send now for the live bounties, each a transaction of its own:
 *   release   an AWARDED bounty whose veto window has passed: the escrow to the recorded winner
 *   receipt   a receipt of a bounty that is REFUNDING, PAID, or OPEN past expiry + grace: its amount (PAID: its rent
 *             alone) back to its contributor; a $LEAN amount into the contributor's associated token account, made
 *             first if it is not there (the crank pays that account's rent)
 *   refund    the sponsor's part of an OPEN bounty past expiry + grace; and, once no receipt is left, the close
 * Recipients are the recorded ones in every case: the crank chooses nothing. `payer` is the crank's address (it pays
 * for token accounts it makes); `tried`: what was sent in the last two minutes is left out. At most `most` items. */
export function dueWork({ S, M, MARKET }, tried = new Map(), payer = null, { t = now(), most = 24 } = {}) {
  const out = [], fresh = (id) => Date.now() - (tried.get(id) || 0) >= 120000;
  const add = (what, address, id, ixs) => { if (out.length < most && fresh(id)) out.push({ what, address, id, ixs }); };
  for (const b of S.bounties.values()) {
    const a = b.account;
    if (!b.live || !a) continue;
    const market = b.market || MARKET, mint = (S.configs?.[a.config] ?? S.config)?.leanMint, lean = a.kind === M.LEAN;
    if (lean && !mint) continue;
    if (a.state === M.AWARDED) { // (a $LEAN payout goes into the winner's associated token account, made first if it is not there)
      if (t >= a.awardTime + a.delay) add("release", b.address, b.address, [...(lean && !a.v1 && payer ? [M.createAta({ payer, owner: a.winner, mint })] : []), M.release(market, b.address, a, mint)]); continue; }
    if (!M.refundDue(a, t)) continue;
    for (const r of b.receipts || []) {
      const x = M.refundContribution({ market, bounty: b.address, b: a, r, mint, payer });
      add("receipt", b.address, r.address, [...x.pre, x.ix]);
    }
    if (a.state === M.OPEN || Number(a.receipts) === 0) {
      // v1 (a superseded program): the refund goes to the recorded account itself
      const ix = M.refund(market, b.address, a, mint, false, a.v1 ? a.refundOwner : null);
      // (the sponsor's part and the later close are two sendings: each has its own two minutes)
      add("refund", b.address, a.state === M.OPEN ? b.address : `${b.address}:close`, [...(lean && !a.v1 && payer ? [M.createAta({ payer, owner: a.refundOwner, mint })] : []), ix]);
    }
  }
  return out;
}
/** The Release instructions due now (awarded, veto window over, not tried in the last two minutes). */
export async function dueReleases(ctx, tried = new Map()) {
  return dueWork(ctx, tried, null, { most: Infinity }).filter((w) => w.what === "release").map((w) => ({ address: w.address, ix: w.ixs.at(-1) }));
}
/** One pass of the release crank: sends what is due, one transaction each. */
export async function crankPass(ctx, key, tried, log = console.log) {
  for (const w of dueWork(ctx, tried, key.publicKey)) {
    tried.set(w.id, Date.now());
    try { log(`${w.what} ${w.address}${w.what === "receipt" ? ` (receipt ${w.id})` : ""}: ${await sendIxs(ctx.RPC, w.ixs, key)}`); } catch (e) { log(`${w.what} ${w.address}:`, e.message); }
  }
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
    setInterval(() => crankPass(ctx, key, tried).catch((e) => console.log("release crank:", e.message)), 1000 * Number(env.RELEASE_EVERY || 60));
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
