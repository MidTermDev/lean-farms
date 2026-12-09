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

const DAY = 86400, MAGIC = b58encode(Buffer.from("LFARM001")), POS_MAGIC = b58encode(Buffer.from("LFPOS001"));

/** Is this parsed transaction one the farm page sends? `ixs`: [{ program, keys, data }] (top level). At least one
 * instruction of the farm program (`farm`: the reference farm's program id on the cluster the transaction is for),
 * and beside it only: wallet programs (compute budget, memo, guard); a System createAccount of an account owned by
 * the farm program (a farm or a position: at most 1,024 bytes) or of a token account owned by SPL Token (165
 * bytes) or Token-2022 (165 to 512 bytes: extensions); InitializeAccount3 of either token program; an
 * associated-token-account creation for either token program. Without a farm instruction: only the creation of one
 * or two associated token accounts (what the devnet faucet asks for first). Nothing else is sent from here: no
 * transfer, no other program. */
export function farmTransaction(ixs, { farm, system, tokens, ata, walletPrograms }) {
  // `farm`: the cluster's farm program, or several (the one in force and those it superseded, still used to exit)
  const farms = (Array.isArray(farm) ? farm : [farm]).filter(Boolean);
  if (!farms.length) return false;
  let ours = 0, atas = 0;
  for (const x of ixs) {
    if (farms.includes(x.program)) { ours++; continue; }
    if (walletPrograms.includes(x.program)) continue;
    if (x.program === ata && (x.data.length === 0 || (x.data.length === 1 && x.data[0] <= 1)) && tokens.includes(x.keys[5])) { atas++; continue; }
    if (x.program === system && x.data.length === 52 && x.data.readUInt32LE(0) === 0) {
      const space = x.data.readBigUInt64LE(12), owner = b58encode(x.data.subarray(20, 52));
      if ((farms.includes(owner) && space >= 1n && space <= 1024n) || (owner === tokens[0] && space === 165n) || (tokens.indexOf(owner) > 0 && space >= 165n && space <= 512n)) continue;
      return false;
    }
    if (tokens.includes(x.program) && x.data.length === 33 && x.data[0] === 18) continue;
    return false;
  }
  return ours > 0 ? ours <= 4 : atas >= 1 && atas <= 2;
}

/** ctx: { cluster (the market's: where the demo and the faucet are), program (the reference farm's id there), demo,
 * stakeMint, rewardMint, faucetMint, faucetAmount (string, base units), maxPerDay, rpc: { call }, isKey, now(),
 * record(entry), others: { cluster: { program, rpc: { call } } } (the reference farm on another cluster: mainnet,
 * once it is deployed there; empty until then), superseded: [program ids on the market's cluster that `program`
 * replaced: their farms are listed last, marked, and can still be used (to exit)] } */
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

  // ---- the reference farm by cluster: every 152-byte account of its program tagged "LFARM001", and a wallet's positions ----
  const olds = (ctx.superseded || []).filter((p) => ctx.isKey(p) && p !== ctx.program);
  const where = { ...(ctx.program ? { [ctx.cluster]: { program: ctx.program, rpc: ctx.rpc, old: olds } } : {}), ...Object.fromEntries(Object.entries(ctx.others || {}).filter(([, v]) => v?.program && v.rpc)) };
  const programsOf = (c) => (where[c] ? [where[c].program, ...(where[c].old || [])] : []);
  const order = Object.keys(where).sort((a, b) => (b === "mainnet-beta") - (a === "mainnet-beta")); // mainnet first
  const scans = new Map(); // cluster → { at, list, error, reading }
  async function scan(cluster) {
    const w = where[cluster];
    let f = scans.get(cluster);
    if (!f) scans.set(cluster, (f = { at: 0, list: [], error: null, reading: null }));
    if (Date.now() - f.at > 30000 && !f.reading) {
      f.reading = (async () => {
        try {
          const list = [];
          for (const program of programsOf(cluster)) {
            const r = await w.rpc.call("getProgramAccounts", [program, { encoding: "base64", commitment: "confirmed", filters: [{ memcmp: { offset: 0, bytes: MAGIC } }] }]);
            list.push(...r.slice(0, 500).map((a) => ({ cluster, program, ...(program !== w.program && { superseded: true }), address: a.pubkey, data: a.account.data[0] })));
          }
          f.list = list; f.error = null; f.at = Date.now();
        } catch { f.error = `the ${cluster} node did not answer the scan for farms: open a farm by its address`; f.at = Date.now() - 20000; }
        finally { f.reading = null; }
      })();
    }
    if (f.reading && !f.list.length) await f.reading;
    return f;
  }
  /** Every farm of the configured programs, mainnet's first; `errors`: the clusters whose node refused the scan
   * (a public node may): the page then still opens a farm by its address. */
  async function list() {
    const got = await Promise.all(order.map(scan));
    return { programs: Object.fromEntries(order.map((c) => [c, where[c].program])), program: ctx.program || null, demo: ctx.demo || null, farms: got.flatMap((f) => f.list),
      errors: Object.fromEntries(order.map((c, i) => [c, got[i].error]).filter(([, e]) => e)), read_at: Math.floor(Math.max(0, ...got.map((f) => f.at)) / 1000) };
  }
  /** The positions a wallet holds on a cluster's farm program (accounts tagged "LFPOS001" whose owner field, at
   * byte 40, is the wallet). A node that refuses the scan gives `error` and no positions: the page then reads the
   * positions it remembers having created. */
  const posCache = new Map();
  async function positions(owner, cluster = ctx.cluster) {
    const w = where[cluster];
    if (!w || !ctx.isKey(owner)) return { cluster, positions: [] };
    const key = `${cluster}:${owner}`, hit = posCache.get(key);
    if (hit && Date.now() - hit.at < 1500) return hit.body;
    let body;
    try {
      const found = [];
      for (const program of programsOf(cluster)) {
        const r = await w.rpc.call("getProgramAccounts", [program, { encoding: "base64", commitment: "confirmed", filters: [{ memcmp: { offset: 0, bytes: POS_MAGIC } }, { memcmp: { offset: 40, bytes: owner } }] }]);
        found.push(...r.slice(0, 200).map((a) => ({ address: a.pubkey, data: a.account.data[0] })));
      }
      body = { cluster, positions: found };
    } catch { body = { cluster, positions: [], error: `the ${cluster} node did not answer the scan for positions` }; }
    if (posCache.size > 2000) posCache.clear();
    posCache.set(key, { at: Date.now(), body });
    return body;
  }
  /** The farm programs whose transactions the relay passes on a cluster (the one in force first), or null. */
  const programOn = (cluster) => (where[cluster] ? programsOf(cluster) : null);
  /** For /api/config: the old fields are the market cluster's farm; `clusters` has every configured one, mainnet first. */
  const config = () => (order.length ? { program: ctx.program || null, demo: ctx.demo || null, stake_mint: ctx.stakeMint || null, reward_mint: ctx.rewardMint || null,
    faucet: on ? { mint: ctx.faucetMint, amount: ctx.faucetAmount, every: DAY } : null,
    clusters: Object.fromEntries(order.map((c) => [c, { program: where[c].program, superseded: where[c].old || [], token2022: (ctx.token2022 || []).includes(c), ...(c === ctx.cluster ? { demo: ctx.demo || null, stake_mint: ctx.stakeMint || null, reward_mint: ctx.rewardMint || null, faucet: on } : {}) }])) } : null);
  return { apply, ask, view, take, done, list, positions, config, programOn, on };
}
