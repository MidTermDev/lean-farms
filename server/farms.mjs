// The reference farm's side of the backend (DESIGN.md §9.10), devnet only: which of the page's farm transactions the
// RPC relay passes on, the list of farms opened on the reference program, and the queue of the test-token faucet.
//
// The faucet. The backend holds no key (§5): it only keeps a queue. A visitor asks for test stake tokens for a
// wallet (POST /api/faucet); the request waits here until the faucet service (scripts/faucet.mjs, on the machine
// that holds the mint-authority key of the test stake token, and nothing else of value) takes it with the checker's
// bearer token, mints a fixed amount into the wallet's own associated token account (which the visitor creates and
// pays for: the faucet pays a transaction fee and no rent), and reports the signature. One request per wallet per
// day, six attempts per address per day, `maxPerDay` grants a day for everyone, at most 50 waiting. The token is a
// devnet test mint worth nothing; the worst a flood can do is use up the day's grants and the key's few fees.
//
// State (JSON lines):  { t: "faucet", wallet, at }  a request accepted;  { t: "faucetdone", wallet, signature | error }.

import { b58encode } from "../web/src/market.js";

const DAY = 86400, MAGIC = b58encode(Buffer.from("LFARM001"));

/** Is this parsed transaction one the farm page sends? `ixs`: [{ program, keys, data }] (top level). At least one
 * instruction of the farm program, and beside it only: wallet programs (compute budget, memo, guard), a System
 * createAccount of a farm (152 bytes) or a position (96 bytes) owned by the farm program, or of a token account
 * (165 bytes) owned by SPL Token; SPL Token InitializeAccount3; an associated-token-account creation. Without a
 * farm instruction: only the creation of one or two associated token accounts (what the faucet asks for first). */
export function farmTransaction(ixs, { farm, system, token, ata, walletPrograms }) {
  if (!farm) return false;
  let ours = 0, atas = 0;
  for (const x of ixs) {
    if (x.program === farm) { ours++; continue; }
    if (walletPrograms.includes(x.program)) continue;
    if (x.program === ata && (x.data.length === 0 || (x.data.length === 1 && x.data[0] <= 1)) && x.keys[5] === token) { atas++; continue; }
    if (x.program === system && x.data.length === 52 && x.data.readUInt32LE(0) === 0) {
      const space = x.data.readBigUInt64LE(12), owner = b58encode(x.data.subarray(20, 52));
      if ((owner === farm && (space === 152n || space === 96n)) || (owner === token && space === 165n)) continue;
      return false;
    }
    if (x.program === token && x.data.length === 33 && x.data[0] === 18) continue;
    return false;
  }
  return ours > 0 ? ours <= 4 : atas >= 1 && atas <= 2;
}

/** ctx: { program, demo, stakeMint, rewardMint, faucetMint, faucetAmount (string, base units), maxPerDay, rpc: { call },
 * isKey, now(), record(entry) } */
export function createFarms(ctx) {
  const last = new Map(); // wallet → { at, state: "queued" | "taken" | "sent" | "failed", taken_at, signature, error }
  const byIp = new Map(); // address → times of its attempts in the last day
  const grants = []; // times of the grants of the last day
  const on = !!(ctx.program && ctx.faucetMint);

  function apply(x) {
    if (x.t === "faucet") { last.set(x.wallet, { at: x.at, state: "queued" }); grants.push(x.at); return true; }
    if (x.t === "faucetdone") { const r = last.get(x.wallet); if (r) Object.assign(r, x.signature ? { state: "sent", signature: x.signature } : { state: "failed", error: x.error }); return true; }
    return false;
  }
  const view = (wallet) => {
    const r = last.get(wallet);
    return { mint: ctx.faucetMint, amount: ctx.faucetAmount, every: DAY, wallet,
      last: r ? { at: r.at, state: r.state === "taken" ? "queued" : r.state, signature: r.signature ?? null, error: r.error ?? null } : null,
      // a request that failed (no token account yet, say) can be made again at once
      next_at: r && r.state !== "failed" ? r.at + DAY : null };
  };
  const refuse = (status, message) => Object.assign(new Error(message), { status, visitor: true });

  /** A visitor's request. */
  function ask(wallet, ip) {
    if (!on) throw refuse(404, "there is no test-token faucet here");
    if (!ctx.isKey(wallet)) throw refuse(400, "wallet: a base58 address");
    const t = ctx.now(), r = last.get(wallet);
    if (r && r.state !== "failed" && t - r.at < DAY) return { ...view(wallet), already: true };
    const mine = (byIp.get(ip) || []).filter((x) => t - x < DAY);
    if (mine.length >= 6) throw refuse(429, "this address has asked six times today: try again tomorrow");
    while (grants.length && t - grants[0] >= DAY) grants.shift();
    if (grants.length >= ctx.maxPerDay) throw refuse(429, "today's test tokens are given out: try again tomorrow");
    if ([...last.values()].filter((x) => x.state === "queued" || x.state === "taken").length >= 50) throw refuse(503, "many requests are waiting: try again in a minute");
    byIp.delete(ip); byIp.set(ip, [...mine, t]);
    if (byIp.size > 20000) for (const k of byIp.keys()) { if (byIp.size <= 15000) break; byIp.delete(k); }
    ctx.record({ t: "faucet", wallet, at: t });
    return { ...view(wallet), already: false };
  }
  /** The faucet service takes what waits (a request taken and not reported within two minutes is handed out again;
   * one that has waited an hour is dropped as failed). */
  function take(limit = 5) {
    const t = ctx.now(), out = [];
    for (const [wallet, r] of last) {
      if (r.state === "taken" && t - r.taken_at > 120) r.state = "queued";
      if (r.state !== "queued") continue;
      if (t - r.at > 3600) { ctx.record({ t: "faucetdone", wallet, error: "the faucet did not answer in time: ask again" }); continue; }
      if (out.length >= limit) break;
      r.state = "taken"; r.taken_at = t;
      out.push({ wallet, at: r.at, mint: ctx.faucetMint, amount: ctx.faucetAmount });
    }
    return out;
  }
  /** The faucet service reports: { wallet, signature } or { wallet, error }. */
  function done(body) {
    const r = last.get(body?.wallet);
    if (!r || (r.state !== "taken" && r.state !== "queued")) throw refuse(409, "no request of that wallet is waiting");
    const signature = typeof body.signature === "string" && /^[1-9A-HJ-NP-Za-km-z]{64,90}$/.test(body.signature) ? body.signature : null;
    ctx.record({ t: "faucetdone", wallet: body.wallet, ...(signature ? { signature } : { error: String(body.error || "the mint failed").replace(/[^\x20-\x7e]/g, " ").slice(0, 200) }) });
    return { ok: true };
  }

  // ---- the farms opened on the reference program: every 152-byte account of it tagged "LFARM001" ----
  let farms = { at: 0, list: [], error: null }, reading = null;
  async function list() {
    if (!ctx.program) return { program: null, farms: [] };
    if (Date.now() - farms.at > 30000 && !reading) {
      reading = (async () => {
        try {
          const r = await ctx.rpc.call("getProgramAccounts", [ctx.program, { encoding: "base64", commitment: "confirmed", filters: [{ dataSize: 152 }, { memcmp: { offset: 0, bytes: MAGIC } }] }]);
          farms = { at: Date.now(), list: r.slice(0, 500).map((a) => ({ address: a.pubkey, data: a.account.data[0] })), error: null };
        } catch (e) { farms = { ...farms, at: Date.now() - 20000, error: "the node did not answer" }; }
        finally { reading = null; }
      })();
    }
    if (reading && !farms.list.length) await reading;
    return { program: ctx.program, demo: ctx.demo, farms: farms.list, read_at: Math.floor(farms.at / 1000), error: farms.error };
  }
  /** The positions a wallet holds on the program (96-byte accounts whose owner field, at byte 40, is the wallet). */
  const posCache = new Map();
  async function positions(owner) {
    if (!ctx.program || !ctx.isKey(owner)) return { positions: [] };
    const hit = posCache.get(owner);
    if (hit && Date.now() - hit.at < 1500) return hit.body;
    const r = await ctx.rpc.call("getProgramAccounts", [ctx.program, { encoding: "base64", commitment: "confirmed", filters: [{ dataSize: 96 }, { memcmp: { offset: 40, bytes: owner } }] }]);
    const body = { positions: r.slice(0, 200).map((a) => ({ address: a.pubkey, data: a.account.data[0] })) };
    if (posCache.size > 2000) posCache.clear();
    posCache.set(owner, { at: Date.now(), body });
    return body;
  }
  const config = () => (ctx.program ? { program: ctx.program, demo: ctx.demo || null, stake_mint: ctx.stakeMint || null, reward_mint: ctx.rewardMint || null,
    faucet: on ? { mint: ctx.faucetMint, amount: ctx.faucetAmount, every: DAY } : null } : null);
  return { apply, ask, view, take, done, list, positions, config, on };
}
