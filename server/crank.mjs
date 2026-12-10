// The two cranks, each on only when its key is given (a keypair file; never logged). They run inside the backend
// (startCranks) or apart from it, on a machine that holds the keys (scripts/crank.mjs: the public deployment):
//   CRANK_KEY    pays the fees of what anyone may send: Release once a bounty's veto window has passed, and, once a
//                bounty is unawarded past expiry + grace (or cancelled, or paid), RefundContribution for each
//                receipt, the sponsor's Refund and the close. Payouts and refunds go to recorded keys; the crank
//                chooses nothing. It pays fees and nothing else of anyone's: it never makes a token account (a
//                $LEAN amount is sent only into an account the recipient already has; otherwise the item waits and
//                the recipient sends it itself from the page); the one exception is a top-up, in the same
//                transaction as a SOL Release that would otherwise leave the winner or the fee vault below the rent
//                of an empty account: only for a payout of at least CRANK_TOPUP_MIN (lamports; default half that
//                rent), and at most CRANK_TOPUP_DAILY (10,000,000) a UTC day, apart from the fees (the third red
//                team's M4: 1-lamport bounties won to empty wallets drew the whole budget in top-ups). Below them the
//                item waits, costs nothing and holds back nothing: anyone sends that Release with the top-up from
//                the page. CRANK_TOPUP=0 turns top-ups off. Looks every RELEASE_EVERY seconds.
//                CRANK_FLOOR (lamports, 50,000,000): below this balance it sends nothing.
//                CRANK_DAILY_BUDGET (lamports, 200,000,000): fees of one UTC day; then it stops. A send the node
//                refused (nothing paid) is not counted.
//                CRANK_MOST (24): transactions a pass. A failing item is tried again after 2, 4, 8 … minutes (at
//                most 6 h; a send that goes through clears its count) and never ahead of items that have not
//                failed; bounties take turns; Releases go first.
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
/** The bounties of one config of a market program (a superseded v1 program's with `v1`), decoded, with their lamports. */
export async function readBounties(RPC, M, { program, config, v1 = false }) {
  const list = await RPC.call("getProgramAccounts", [program, { ...at, filters: [{ dataSize: v1 ? M.V1.BOUNTY_SIZE : M.BOUNTY_SIZE },
    { memcmp: { offset: 0, bytes: M.b58encode(Buffer.from(v1 ? M.V1.BOUNTY_MAGIC : M.BOUNTY_MAGIC)) } }, { memcmp: { offset: 16, bytes: config } }] }]);
  return list.map((a) => ({ address: a.pubkey, lamports: BigInt(a.account.lamports), account: M.decodeBounty(Buffer.from(a.account.data[0], "base64"), a.pubkey) })).filter((b) => b.account && b.account.config === config);
}

/** The crank's limits, from the environment. */
export const crankSettings = (env = {}) => ({ most: Number(env.CRANK_MOST || 24), floor: BigInt(env.CRANK_FLOOR || 50_000_000), budget: BigInt(env.CRANK_DAILY_BUDGET || 200_000_000),
  topup: env.CRANK_TOPUP !== "0", topupMin: env.CRANK_TOPUP_MIN != null ? BigInt(env.CRANK_TOPUP_MIN) : null, topupBudget: BigInt(env.CRANK_TOPUP_DAILY || 10_000_000), fee: 5000n });

/** Everything anyone may send now for the live bounties, as items (nothing is read or sent here):
 *   release   an AWARDED bounty whose veto window has passed: the escrow to the recorded winner
 *   receipt   a receipt of a bounty that is REFUNDING, PAID, or OPEN past expiry + grace: its amount (PAID: its rent
 *             alone) back to its contributor
 *   refund    the sponsor's part of an OPEN bounty past expiry + grace; and, once no receipt is left, the close
 * Each item: { what, address (the bounty), id, build(to) → instructions } and, when a $LEAN amount is to be paid,
 * `lean`: { mint, vault, owner (whose $LEAN account is paid), contributed (what stays in the vault), unchecked (the
 * program does not look at the destination when nothing is owed), legacy (a superseded program: the recorded key
 * may be the token account itself) }; for a SOL Release `sol`: { winner, feeVault, base, lamports }. Recipients are
 * the recorded ones in every case: the crank chooses nothing. */
export function dueItems({ S, M, MARKET }, t = now()) {
  const out = [], enc = (x) => Uint8Array.from(x, (c) => c.charCodeAt(0));
  for (const b of S.bounties.values()) {
    const a = b.account;
    if (!b.live || !a) continue;
    const market = b.market || MARKET, cfg = S.configs?.[a.config] ?? S.config, mint = cfg?.leanMint, lean = a.kind === M.LEAN;
    if (lean && !mint) continue;
    const legacy = !!a.v1 || !!cfg?.old, bounty = b.address;
    const auth = lean ? M.createProgramAddress([enc("vlt1"), M.key(bounty), [a.vaultBump]], market) : null;
    if (lean && !auth) continue; // (a record whose bump derives no address: nothing can be built for it)
    const L = (owner, more) => ({ mint, vault: a.vault, owner, legacy, contributed: 0n, unchecked: false, ...more });
    if (a.state === M.AWARDED) {
      if (t < a.awardTime + a.delay) continue;
      out.push(lean ? { what: "release", address: bounty, id: bounty, lean: L(a.winner, { unchecked: !legacy }),
        build: (to) => [M.releaseLean({ market, bounty, to, sponsor: a.sponsor, vault: a.vault, vaultAuth: auth, mint })] }
        : { what: "release", address: bounty, id: bounty, sol: { winner: a.winner, feeVault: a.feeVault, base: BigInt(a.base), lamports: b.lamports != null ? BigInt(b.lamports) : null },
          build: () => [M.releaseSol({ market, bounty, winner: a.winner, feeVault: a.feeVault, sponsor: a.sponsor })] });
      continue;
    }
    if (!M.refundDue(a, t)) continue;
    for (const r of b.receipts || []) {
      out.push(!lean || a.state === M.PAID ? { what: "receipt", address: bounty, id: r.address, build: () => [M.refundContributionSol({ market, bounty, receipt: r.address, contributor: r.contributor })] }
        : { what: "receipt", address: bounty, id: r.address, lean: L(r.contributor, { contributed: -1n }),
          build: (to) => [M.refundContributionLean({ market, bounty, receipt: r.address, contributor: r.contributor, to, vault: a.vault, vaultAuth: auth, mint })] });
    }
    if (a.state === M.OPEN || Number(a.receipts) === 0) {
      // (the sponsor's part and the later close are two sendings, each with its own id)
      const id = a.state === M.OPEN ? bounty : `${bounty}:close`;
      out.push(!lean ? { what: "refund", address: bounty, id, build: () => [M.refundSol({ market, bounty, sponsor: a.sponsor })] }
        : { what: "refund", address: bounty, id, lean: L(a.refundOwner, { contributed: BigInt(a.contributed || 0), unchecked: !legacy }),
          build: (to) => [M.refundLean({ market, bounty, sponsor: a.sponsor, to, vault: a.vault, vaultAuth: auth, mint })] });
    }
  }
  return out;
}

/** Where a $LEAN item pays, from accounts read just now (`get(address)` → { owner, data, lamports } or null):
 * { to } or { skip: why }. Only an account that is already there: the recipient's associated token account, or (a
 * superseded program) the recorded token account itself. When the vault holds nothing above what stays in it and the
 * program does not look at the destination then, the associated account's address is passed whether it exists or
 * not. The crank never makes an account. */
export function destination(M, item, get) {
  const L = item.lean;
  if (!L) return { to: null };
  const ata = M.ataAddress(L.owner, L.mint);
  const tok = (x, owner) => !!x && x.owner === M.TOKEN_2022 && x.data.length >= 165 && M.b58encode(x.data.subarray(0, 32)) === L.mint && x.data[108] === 1
    && (owner == null || M.b58encode(x.data.subarray(32, 64)) === owner);
  const v = get(L.vault);
  if (L.unchecked && L.contributed >= 0n && tok(v) && Buffer.from(v.data).readBigUInt64LE(64) <= L.contributed) return { to: ata };
  if (tok(get(ata), L.owner)) return { to: ata };
  if (L.legacy && tok(get(L.owner))) return { to: L.owner };
  return { skip: `${L.owner} has no $LEAN account: the crank makes none; the recipient sends this itself from the page` };
}

/** The transfers that go before a SOL Release in the same transaction, so that the runtime's rent rule does not
 * refuse it: the winner or the fee vault holds nothing and would be paid less than the rent of an empty account
 * (`min0`): each gets what is missing, never more than `min0`. → [{ to, lamports }]. */
export function topUps(item, get, min0) {
  const s = item.sol;
  if (!s || s.lamports == null || min0 == null) return [];
  const a = s.lamports - s.base, fee = a / 20n, pay = a - fee, out = [];
  const empty = (k) => { const x = get(k); return !x || BigInt(x.lamports) === 0n; };
  if (pay > 0n && pay < min0 && empty(s.winner)) out.push({ to: s.winner, lamports: min0 - pay });
  if (fee > 0n && fee < min0 && empty(s.feeVault)) out.push({ to: s.feeVault, lamports: min0 - fee });
  return out;
}

/** The items to try now, in order: none that failed and is still waiting out its time; Releases first; items that
 * never failed before those that did; bounties in turn (the first item of each, then the second of each, …). */
export function inOrder(items, fail = new Map(), nowMs = Date.now()) {
  const rank = new Map(), seen = new Map();
  for (const w of items) { const n = seen.get(w.address) || 0; seen.set(w.address, n + 1); rank.set(w, n); }
  const key = (w) => [w.what === "release" ? 0 : 1, fail.get(w.id)?.n || 0, rank.get(w)];
  return items.filter((w) => !(fail.get(w.id)?.until > nowMs)).map((w, i) => ({ w, k: key(w), i }))
    .sort((x, y) => x.k[0] - y.k[0] || x.k[1] - y.k[1] || x.k[2] - y.k[2] || x.i - y.i).map((x) => x.w);
}
const BACKOFF = (n) => Math.min(120000 * 2 ** Math.max(0, n - 1), 6 * 3600 * 1000);

/** What is due now with its instructions, for tests and tools that have no chain at hand: `get` answers for the
 * accounts (default: none exist). → [{ what, address, id, ixs }] or, for an item that waits, { …, skip }. */
export function dueWork(ctx, { t = now(), get = () => null, min0 = null, payer = null, fail = new Map(), most = Infinity } = {}) {
  return inOrder(dueItems(ctx, t), fail).slice(0, most).map((w) => plan(ctx.M, w, get, min0, payer));
}
function plan(M, w, get, min0, payer) {
  const d = destination(M, w, get);
  if (d.skip) return { what: w.what, address: w.address, id: w.id, skip: d.skip, owner: w.lean.owner };
  const ups = payer ? topUps(w, get, min0) : [];
  return { what: w.what, address: w.address, id: w.id, topUp: ups.reduce((n, u) => n + u.lamports, 0n), ups,
    ixs: [...ups.map((u) => M.transfer({ from: payer, to: u.to, lamports: u.lamports })), ...w.build(d.to)] };
}
/** The Release instructions due now (awarded, veto window over), with no top-up. */
export async function dueReleases(ctx) {
  return dueWork(ctx).filter((w) => w.what === "release" && w.ixs).map((w) => ({ address: w.address, ix: w.ixs.at(-1) }));
}

/** One pass of the release crank: sends what is due, one transaction each, within its limits. `state` is kept
 * between passes: { fail: Map(id → { n, until }), day, spent, waits: Map(id → { address, what, owner, why }) }. */
export async function crankPass(ctx, key, state, log = console.log, { t = now(), nowMs = Date.now() } = {}) {
  const { RPC, M } = ctx, lim = ctx.crank ?? crankSettings(ctx.env ?? process.env);
  state.fail ??= new Map(); state.waits = new Map(); state.spent ??= 0n; state.topped ??= 0n;
  const day = Math.floor(nowMs / 86400000);
  if (state.day !== day) { state.day = day; state.spent = 0n; state.topped = 0n; state.said = {}; }
  const say = (k, msg) => { if (!state.said?.[k]) { (state.said ??= {})[k] = true; log(msg); } };
  // (items that wait cost nothing and do not count against `most`: up to sixteen times as many are looked at)
  const items = inOrder(dueItems(ctx, t), state.fail, nowMs).slice(0, lim.most * 16);
  if (!items.length) return [];
  const balance = BigInt((await RPC.call("getBalance", [key.publicKey, { commitment: "confirmed" }])).value);
  if (balance < lim.floor) { say("floor", `crank: the fee payer holds ${balance} lamports, below its floor of ${lim.floor}: nothing is sent`); return []; }
  // the accounts the items pay into, read now: a $LEAN item's vault and destination, a SOL Release's winner and fee vault
  const want = new Set();
  for (const w of items) {
    if (w.lean) { want.add(w.lean.vault); want.add(M.ataAddress(w.lean.owner, w.lean.mint)); if (w.lean.legacy) want.add(w.lean.owner); }
    if (w.sol && lim.topup) { want.add(w.sol.winner); want.add(w.sol.feeVault); }
  }
  const list = [...want], got = new Map();
  for (let i = 0; i < list.length; i += 100) {
    const r = await RPC.call("getMultipleAccounts", [list.slice(i, i + 100), at]);
    r.value.forEach((v, j) => got.set(list[i + j], v && { owner: v.owner, lamports: v.lamports, data: Buffer.from(v.data[0], "base64") }));
  }
  const min0 = lim.topup && items.some((w) => w.sol) ? BigInt(await RPC.call("getMinimumBalanceForRentExemption", [0])) : null;
  // a top-up only for a payout of at least `least` (each top-up is then at most min0 − least), within its own day's cap
  const least = min0 == null ? null : lim.topupMin ?? min0 / 2n;
  const sent = [];
  let tried = 0;
  for (const w of items) {
    if (tried >= lim.most) break;
    let p = plan(M, w, (a) => got.get(a) ?? null, min0, key.publicKey);
    const f = state.fail.get(w.id) || { n: 0 };
    if (!p.skip && p.topUp > 0n && (p.ups.some((u) => min0 - u.lamports < least) || state.topped + p.topUp > lim.topupBudget))
      p = { ...p, skip: `the payout is below the rent of an empty account and ${state.topped + p.topUp > lim.topupBudget ? "today's top-ups are spent" : "too small for a top-up"}: anyone sends this Release with the top-up from the page`, owner: w.sol.winner };
    if (p.skip) {
      // (it waits like a failing item, costs nothing, and holds back nothing after it)
      state.waits.set(w.id, { address: w.address, what: w.what, owner: p.owner, why: p.skip });
      state.fail.set(w.id, { n: f.n + 1, until: nowMs + BACKOFF(f.n + 1) });
      continue;
    }
    if (state.spent + lim.fee > lim.budget) { say("budget", `crank: today's budget of ${lim.budget} lamports is spent (${state.spent}): nothing more is sent until tomorrow (UTC)`); break; }
    state.spent += lim.fee; state.topped += p.topUp; tried++;
    try {
      const sig = await sendIxs(RPC, p.ixs, key);
      state.fail.set(w.id, { n: 0, until: nowMs + 120000 }); // (not again before the reader has seen it land; a send that went through clears the count)
      sent.push({ ...p, sig });
      log(`${w.what} ${w.address}${w.what === "receipt" ? ` (receipt ${w.id})` : ""}${p.topUp ? ` (with ${p.topUp} lamports so that the payout is not below an empty account's rent)` : ""}: ${sig}`);
    } catch (e) {
      // the node refused it (its simulation failed): nothing was paid, so nothing is counted
      state.spent -= lim.fee; state.topped -= p.topUp;
      state.fail.set(w.id, { n: f.n + 1, until: nowMs + BACKOFF(f.n + 1) });
      log(`${w.what} ${w.address}: ${e.message} (again in ${Math.round(BACKOFF(f.n + 1) / 60000)} min)`);
    }
  }
  return sent;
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
    const key = signer(env.CRANK_KEY), state = {};
    console.log(`release crank on, fee payer ${key.publicKey}`);
    ctx.crankState = state;
    setInterval(() => crankPass(ctx, key, state).catch((e) => console.log("release crank:", e.message)), 1000 * Number(env.RELEASE_EVERY || 60));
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
