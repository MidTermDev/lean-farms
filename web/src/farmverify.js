// What the farm page checks for itself, and every farm transaction it builds (DESIGN.md §9.11, §10.11). The third
// red team's H1: the page took the farm program from the backend's /api/config and read farms, vaults, mints and
// positions through the backend's relay, so a hostile backend could name a program of its own and have the visitor
// sign a Stake that hands it a writable token account. Now:
//   * the farm programs are pinned per cluster in the site's own config.js (`farms`: the program in force and the
//     superseded ones whose positions still claim and exit), never taken from the backend;
//   * every account a farm transaction depends on is read through the nodes the page asks directly (verify.js
//     `rpcReader`: all asked, the answers must agree), never through the relay;
//   * the farm account must belong to a pinned program; its vaults must be token accounts of the authority its own
//     record derives, the mints those vaults' mints under the same token program, a position the farm program's and
//     this farm's and this wallet's; the wallet's token accounts are its associated ones, derived here;
//   * what the page showed of the farm (`shown`: its terms and mints) is only compared: a difference builds nothing.
// Nothing here takes a program id, farm, vault, mint, token account or authority from the backend.
import * as M from './market.js';
import * as F from './farm.js';

const fail = (m) => { throw new Error(m); };
const isToken = (o) => o === M.TOKEN || o === M.TOKEN_2022;

/** The reference farm on a cluster as pinned in config.js (`farms[cluster]`: { program, superseded: [...],
 * token2022 }), never the backend's word. `problem`: the backend names something else. program null: none pinned
 * there, and nothing is built. */
export function pinnedFarm(pins, cluster, api) {
  const p = pins?.[cluster] || null;
  if (!p || !M.isKey(p.program)) return { program: null, superseded: [], token2022: false, problem: null };
  const superseded = (p.superseded || []).filter((k) => M.isKey(k) && k !== p.program);
  const named = api?.farm?.clusters?.[cluster] || null;
  const problem = named?.program && named.program !== p.program ? `the backend names the farm program ${named.program}; this site is pinned to ${p.program}`
    : named && (named.superseded || []).some((k) => !superseded.includes(k)) ? `the backend names a superseded farm program this site does not pin (${(named.superseded || []).filter((k) => !superseded.includes(k)).join(', ')})` : null;
  return { program: p.program, superseded, token2022: !!p.token2022, problem };
}
const needPin = (pin) => (pin?.program ? pin : fail('no farm program is pinned for this cluster: nothing can be sent'));
export const programsOf = (pin) => (pin?.program ? [pin.program, ...(pin.superseded || [])] : []);

/** A mint as the page needs it: { address, program: "spl" | "2022" | null, tokenProgram, decimals, freezeAuthority,
 * mintAuthority, extensions, riskyExtensions, refusedExtensions }; program null: not a mint. */
export function mintOf(address, a) {
  if (!a || !isToken(a.owner)) return { address, program: null };
  const m = F.decodeMint(a.data);
  if (!m || !m.initialized || (a.owner === M.TOKEN && a.data.length !== F.MINT_SIZE)) return { address, program: null };
  return { address, program: a.owner === M.TOKEN ? 'spl' : '2022', tokenProgram: a.owner, ...m };
}
/** A token account of `tokenProgram`, decoded; null otherwise. */
const tokenOf = (acc, tokenProgram) => (acc && acc.owner === tokenProgram ? F.decodeTokenAccount(acc.data) : null);

/** A farm as read directly: { address, program, superseded, lib, f, authority, sv, rv, stakeMint, rewardMint,
 * wallet: { lamports, stakeAta, rewardAta, stake, reward } | null, positions: [{ address, p }] }.
 * `positions`: addresses to look at (the backend's scan, the browser's memory): only those that are, on chain, the
 * farm program's positions of this farm and this wallet are kept. Throws on anything else. */
export async function readFarm({ read, pin, address, wallet = null, positions = [] }) {
  needPin(pin);
  if (!M.isKey(address)) fail('not an address');
  const [fa] = await read([address]);
  if (!fa) fail('there is no account at this address');
  if (!programsOf(pin).includes(fa.owner)) fail(`the account belongs to ${fa.owner}, not to the reference farm program pinned for this cluster`);
  const superseded = fa.owner !== pin.program, lib = superseded ? F.legacy : F;
  const f = lib.decodeFarm(fa.data);
  if (!f) fail('the account is not a farm of the reference farm program');
  const authority = F.authorityOf(address, f.bump, fa.owner);
  if (!authority) fail('the farm\'s record derives no authority');
  const [sva, rva] = await read([f.stakeVault, f.rewardVault]);
  const vault = (acc, what) => {
    const t = acc && isToken(acc.owner) ? F.decodeTokenAccount(acc.data) : null;
    if (!t || t.owner !== authority) fail(`the farm's ${what} vault is not a token account of the farm's authority`);
    return { ...t, tokenProgram: acc.owner };
  };
  const sv = vault(sva, 'stake'), rv = vault(rva, 'reward');
  const keep = [...new Set(positions.filter(M.isKey))];
  const sAta = wallet ? F.ata(wallet, sv.mint, sv.tokenProgram) : null, rAta = wallet ? F.ata(wallet, rv.mint, rv.tokenProgram) : null;
  const [sm, rm, ...rest] = await read([sv.mint, rv.mint, ...(wallet ? [wallet, sAta, rAta] : []), ...keep]);
  const stakeMint = mintOf(sv.mint, sm), rewardMint = mintOf(rv.mint, rm);
  if (stakeMint.tokenProgram !== sv.tokenProgram || rewardMint.tokenProgram !== rv.tokenProgram) fail('a vault\'s mint is not a mint of the vault\'s token program');
  let w = null, found = [];
  if (wallet) {
    const [wa, sa, ra, ...ps] = rest;
    w = { lamports: wa ? BigInt(wa.lamports) : 0n, stakeAta: sAta, rewardAta: rAta, stake: tokenOf(sa, sv.tokenProgram)?.amount ?? null, reward: tokenOf(ra, rv.tokenProgram)?.amount ?? null };
    found = keep.map((k, i) => ({ address: k, a: ps[i] })).filter((x) => x.a && x.a.owner === fa.owner)
      .map((x) => ({ address: x.address, p: lib.decodePosition(x.a.data) })).filter((x) => x.p && x.p.farm === address && x.p.owner === wallet)
      .sort((p, q) => Number(q.p.amount - p.p.amount));
  }
  return { address, program: fa.owner, superseded, lib, f, authority, sv, rv, stakeMint, rewardMint, wallet: w, positions: found };
}

/** What the page showed of a farm, against the read: its program, schedule, vaults and mints. */
function compare(r, shown) {
  if (!shown) return;
  const d = [];
  const diff = (what, a, b) => { if (a !== undefined && String(a) !== String(b)) d.push(`${what}: the page showed ${a}, the chain has ${b}`); };
  diff('program', shown.program, r.program);
  for (const k of ['rate', 'start', 'end', 'stakeVault', 'rewardVault']) diff(k, shown.f?.[k], r.f[k]);
  diff('stake token', shown.stakeMint, r.sv.mint);
  diff('reward token', shown.rewardMint, r.rv.mint);
  if (d.length) fail(`This farm is not what the page showed; nothing was sent. ${d.join('; ')}`);
}
/** The wallet's position in the read, by address. */
function positionIn(r, position) {
  const q = r.positions.find((x) => x.address === position);
  if (!q) fail('That position is not, on chain, this wallet\'s position in this farm.');
  return q;
}
const userBase = (r, wallet) => ({ program: r.program, farm: r.address, user: wallet, authority: r.authority });

/** Stake `amount` (base units) of the farm's stake token from the wallet's associated account: into `position` (an
 * existing position of the wallet's) or, if null, a new position at `newPosition` (a fresh keypair's address, which
 * must sign), made first as an account of the pinned program. Not on a superseded program. → { ixs, read }. */
export async function stakeTx({ read, pin, address, wallet, position = null, newPosition = null, amount, shown = null }) {
  const r = await readFarm({ read, pin, address, wallet, positions: position ? [position] : [] });
  compare(r, shown);
  if (r.superseded) fail('This farm is on a superseded program: it takes no new stakes.');
  const amt = BigInt(amount);
  if (amt <= 0n || amt >= 2n ** 64n) fail('Enter an amount to stake.');
  if ((r.wallet.stake ?? 0n) < amt) fail('This wallet\'s token account does not hold that much.');
  if (position) positionIn(r, position);
  else if (!M.isKey(newPosition)) fail('no position account');
  const pos = position || newPosition;
  const ixs = [...(position ? [] : [F.createAccount({ from: wallet, to: pos, space: F.POS_SIZE, owner: pin.program })]),
    F.stake({ ...userBase(r, wallet), tokenProgram: r.sv.tokenProgram, position: pos, userToken: r.wallet.stakeAta, stakeVault: r.f.stakeVault, stakeMint: r.sv.mint, amount: amt, newPosition: !position })];
  return { ixs, read: r };
}
/** The wallet's own associated account for a mint, made if it is not there (the wallet pays its rent). */
const ownAta = (r, wallet, mint, tokenProgram) => F.createAta({ payer: wallet, owner: wallet, mint, tokenProgram });
const claimIxs = (r, wallet, q) => [ownAta(r, wallet, r.rv.mint, r.rv.tokenProgram),
  F.claim({ ...userBase(r, wallet), tokenProgram: r.rv.tokenProgram, position: q.address, userToken: r.wallet.rewardAta, rewardVault: r.f.rewardVault, rewardMint: r.rv.mint })];
const exitIxs = (r, wallet, q) => [ownAta(r, wallet, r.sv.mint, r.sv.tokenProgram),
  F.exit({ ...userBase(r, wallet), tokenProgram: r.sv.tokenProgram, position: q.address, userToken: r.wallet.stakeAta, stakeVault: r.f.stakeVault, stakeMint: r.sv.mint })];
/** Claim (`claim`), Exit (`exit`), or both in one transaction, of the wallet's `position`. → { ixs, read }. */
export async function positionTx({ read, pin, address, wallet, position, claim = false, exit = false, shown = null }) {
  if (!claim && !exit) fail('nothing to send');
  const r = await readFarm({ read, pin, address, wallet, positions: [position] });
  compare(r, shown);
  const q = positionIn(r, position);
  if (claim && exit) { const c = claimIxs(r, wallet, q), e = exitIxs(r, wallet, q); return { ixs: [c[0], e[0], c[1], e[1]], read: r }; }
  return { ixs: claim ? claimIxs(r, wallet, q) : exitIxs(r, wallet, q), read: r };
}
/** The wallet's own associated account of the farm's stake token (before asking the faucet). → { ixs, read }. */
export async function stakeAccountTx({ read, pin, address, wallet, shown = null }) {
  const r = await readFarm({ read, pin, address, wallet });
  compare(r, shown);
  return { ixs: [ownAta(r, wallet, r.sv.mint, r.sv.tokenProgram)], read: r };
}

/** The slot and the pace (seconds a slot) as the nodes asked directly say: { slot (BigInt), pace }. At least `min`
 * nodes must answer; their slots must lie within `spread` of each other (the highest is taken), their paces within
 * a quarter of each other (the mean is taken, bounded to 0.2 to 2 s). */
export function rpcClock(urls, fetchFn = fetch, { min = 2, spread = 300 } = {}) {
  const list = [...new Set(urls || [])];
  const call = async (u, method, params) => {
    const r = await fetchFn(u, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) });
    const j = await r.json();
    if (j.error || j.result == null) throw new Error(j.error?.message || 'no answer');
    return j.result;
  };
  return async () => {
    if (!list.length) fail('no node is configured for this page\'s own check of the chain');
    const got = (await Promise.allSettled(list.map(async (u) => {
      const [slot, samples] = await Promise.all([call(u, 'getSlot', [{ commitment: 'confirmed' }]), call(u, 'getRecentPerformanceSamples', [4])]);
      const n = samples.reduce((a, s) => a + s.numSlots, 0), t = samples.reduce((a, s) => a + s.samplePeriodSecs, 0);
      if (!Number.isSafeInteger(slot) || !(n > 0 && t > 0)) throw new Error('not a slot');
      return { slot: BigInt(slot), pace: t / n };
    }))).filter((g) => g.status === 'fulfilled').map((g) => g.value);
    if (got.length < Math.max(1, min)) fail(`the chain's clock could not be read for certain (${got.length} of the ${list.length} nodes this page asks answered, and ${min} must)`);
    const slots = got.map((g) => g.slot), hi = slots.reduce((a, b) => (a > b ? a : b)), lo = slots.reduce((a, b) => (a < b ? a : b));
    const paces = got.map((g) => g.pace), pHi = Math.max(...paces), pLo = Math.min(...paces);
    if (hi - lo > BigInt(spread) || pHi > pLo * 1.25) fail('the nodes this page asks disagree about the chain\'s clock: nothing is sent without that check');
    return { slot: hi, pace: Math.min(2, Math.max(0.2, paces.reduce((a, b) => a + b, 0) / paces.length)) };
  };
}

/** Open: a farm of the pinned program in force (never a superseded one) for two mints read from the chain, funded
 * from the funder's associated account of the reward mint. `farm`, `stakeVault`, `rewardVault`: fresh keypairs'
 * addresses (they sign). The schedule: `from` slots after the slot the nodes asked directly give, for `len` slots
 * at `rate`; `pace`, the seconds a slot the page used to turn the visitor's times into slots, must be within a
 * tenth of theirs. → { ixs, start, end, authority, bump }. */
export async function openTx({ read, clock, pin, funder, stakeMint, rewardMint, farm, stakeVault, rewardVault, rate, from, len, pace }) {
  needPin(pin);
  for (const k of [funder, stakeMint, rewardMint, farm, stakeVault, rewardVault]) if (!M.isKey(k)) fail('not an address');
  const [sa, ra] = await read([stakeMint, rewardMint]);
  const sm = mintOf(stakeMint, sa), rm = mintOf(rewardMint, ra);
  const takes = (m) => m.program === 'spl' || (m.program === '2022' && pin.token2022 && !m.refusedExtensions.length);
  if (!takes(sm) || !takes(rm)) fail('The farm program does not take one of these mints.');
  const funderToken = F.ata(funder, rm.address, rm.tokenProgram), [fa] = await read([funderToken]);
  const rt = BigInt(rate), n = BigInt(len), budget = rt * n;
  if (rt <= 0n || n <= 0n || budget >= 2n ** 64n) fail('The schedule is not one the program takes.');
  if ((tokenOf(fa, rm.tokenProgram)?.amount ?? 0n) < budget) fail('This wallet does not hold the budget.');
  const c = await clock();
  if (!(pace > 0) || Math.abs(pace - c.pace) > c.pace / 10) fail('The pace of the slots the page used is not the chain\'s: read the form again.');
  const start = c.slot + BigInt(from), end = start + n;
  const [authority, bump] = F.authority(farm, pin.program);
  const vault = (address, m) => [F.createAccount({ from: funder, to: address, space: F.TOKEN_ACCOUNT_SIZE, owner: m.tokenProgram }), F.initializeAccount({ account: address, mint: m.address, owner: authority, tokenProgram: m.tokenProgram })];
  const ixs = [F.createAccount({ from: funder, to: farm, space: F.FARM_SIZE, owner: pin.program }), ...vault(stakeVault, sm), ...vault(rewardVault, rm),
    F.open({ program: pin.program, farm, funder, funderToken, rewardVault, rewardMint: rm.address, authority, stakeVault, bump, rate: rt, start, end, tokenProgram: rm.tokenProgram })];
  return { ixs, start, end, authority, bump };
}
