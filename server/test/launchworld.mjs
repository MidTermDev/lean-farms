// Fixture launches for the tests' fake chains (lean-launch web/INTERFACE.md §3): a launch account as Announce and
// the later instructions leave it, its mint (SPL Token, or Token-2022 with a token-metadata extension naming it), its
// vault and USDC vault, and receipts.
import * as M from "../../web/src/market.js";
import * as L from "../../web/src/launch.js";
import * as LV from "../../web/src/launchverify.js";
import { addr, setAccount } from "./world.mjs";
import { mintBytes, tokenAccountBytes } from "./farmworld.mjs";

/** A launch account's 744 bytes from its fields (the names decodeLaunch gives; `terms` as encodeTerms takes them). */
export function launchBytes(f) {
  const d = Buffer.alloc(L.LAUNCH_SIZE), k = (o, a) => a && d.set(M.b58decode(a), o), n = (o, v) => d.writeBigUInt64LE(BigInt(v ?? 0), o);
  d.write("LLAUNCH1", 0, "ascii");
  d[8] = f.bump; d[9] = f.quote; d[10] = f.venue; d[11] = f.state ?? L.ANNOUNCED; d[12] = f.decimals; d[13] = f.quoteDecimals ?? (f.quote ? 6 : 9);
  k(16, f.mint); k(48, f.vault); k(80, f.quoteVault); k(112, f.launcher); k(144, f.team);
  for (const [o, key] of [[176, "announced"], [184, "start"], [192, "end"], [200, "deadline"], [208, "soft"], [216, "hard"], [224, "tPresale"], [232, "tPool"], [240, "tTeam"], [248, "vest"], [256, "raised"], [264, "open"], [272, "used"], [280, "opened"], [288, "paidBack"], [296, "claimed"], [304, "teamClaimed"], [312, "base"], [448, "poolBps"], [456, "tProtocol"]]) n(o, f[key]);
  k(320, f.pool);
  (f.table || []).forEach(({ kind, amount }, i) => { d[352 + 16 * i] = kind; n(360 + 16 * i, amount); });
  d[464] = f.mintMode ?? 0;
  d.set(L.encodeTerms(f.terms), 600); d[708] = f.lpDone ?? 0; k(712, f.lpKey);
  if (f.protocol) { const p = f.protocol; d[466] = p.seed.length; d[467] = p.destBump; k(472, p.program); d.set(Buffer.from(p.hash, "hex"), 504); k(536, p.destination); d.set(p.seed, 568); }
  return d;
}
export const receiptBytes = ({ launch, contributor, amount }) => { const d = Buffer.alloc(L.RECEIPT_SIZE); d.write("LLRCPT01", 0, "ascii"); d.set(M.b58decode(launch), 8); d.set(M.b58decode(contributor), 40); d.writeBigUInt64LE(BigInt(amount), 72); return d; };
/** A Token-2022 mint with a metadata pointer and a token-metadata extension naming it. */
export function namedMint({ name, symbol, decimals, supply, mint, mintAuthority = null }) {
  const s = (t) => { const b = Buffer.from(t); const h = Buffer.alloc(4); h.writeUInt32LE(b.length); return Buffer.concat([h, b]); };
  const meta = Buffer.concat([Buffer.alloc(32), Buffer.from(M.b58decode(mint)), s(name), s(symbol), s(""), Buffer.alloc(4)]);
  const d = mintBytes({ decimals, supply, mintAuthority, extensions: [[18, 64], [19, meta.length]] });
  meta.copy(d, 166 + 4 + 64 + 4);
  return d;
}
/** Puts a launch on world `w` → { launch, auth, vault, receipts }. `l`: the fields of launchBytes, without the keys a
 * fixture derives (mint, vault, quote vault, bump, decimals, the totals by kind); `token`: { name, symbol, decimals };
 * `receipts`: [{ contributor, amount }]; `usdc`: the cluster's USDC mint (a USDC launch). */
/** The venue's usual terms (as the wizard offers them): CPMM and DAMM v2 lock the LP with its fees to the launcher,
 * CPMM at the cluster's first fee tier, DAMM v2 at a flat 1%; the Lean AMM burns it; a launch whose protocol takes
 * the LP (`lpToProtocol`) sends it unlocked to the protocol's destination. */
export function usualTerms(l, launcher, net = L.NETS.devnet) {
  const t = l.lpToProtocol ? { lpLock: 1, lpDest: l.protocol.destination } : l.venue === LV.AMM ? { lpLock: 2 } : { lpLock: 0, lpDest: launcher };
  if (l.venue === LV.CPMM) t.config = net.cpmmConfig;
  if (l.venue === LV.DAMM) t.cliff = 10_000_000n;
  return { ...t, ...(l.terms || {}) };
}
export function addLaunch(w, { program, name, token, l, receipts = [], usdc = null, launcher = addr(`launcher:${name}`), net = L.NETS.devnet }) {
  // the Rent sysvar as mainnet and devnet have it since their 2026 rent cut (Finalize funds its wSOL account from it)
  setAccount(w, "SysvarRent111111111111111111111111111111111", { owner: "Sysvar1111111111111111111111111111111111111", lamports: 1, data: Buffer.from("DwoAAAAAAAAAAAAAAADwPzI=", "base64") });
  const launch = addr(`launch:${name}`), mint = addr(`launch:${name}:mint`), [auth, bump] = LV.authority(launch, program), tp = token.spl ? M.TOKEN : M.TOKEN_2022;
  const supply = l.table.reduce((s, e) => s + BigInt(e.amount), 0n), by = (k) => l.table.filter((e) => e.kind === k).reduce((s, e) => s + BigInt(e.amount), 0n);
  const vault = M.ataAddress(auth, mint, tp), qv = usdc ? M.ataAddress(auth, usdc, M.TOKEN) : null;
  setAccount(w, mint, { owner: tp, lamports: 2_500_000, data: token.spl ? mintBytes({ decimals: token.decimals, supply, mintAuthority: l.mintMode ? auth : null }) : namedMint({ ...token, supply, mint, mintAuthority: l.mintMode && l.state !== L.FINALIZED ? auth : l.mintMode ? l.protocol.destination : null }) });
  const held = l.state === L.FINALIZED ? supply - by(LV.POOL) - by(LV.PROTOCOL) - BigInt(l.claimed || 0) - BigInt(l.teamClaimed || 0) : l.state === L.RECLAIMED ? 0n : supply;
  setAccount(w, vault, { owner: tp, lamports: 2_074_080, data: tokenAccountBytes({ mint, owner: auth, amount: held, token2022: !token.spl }) });
  const live = BigInt(l.raised || 0) - BigInt(l.paidBack || 0) - (l.state === L.FINALIZED ? BigInt(l.used || 0) : 0n), base = 5_066_880n;
  if (usdc) setAccount(w, qv, { owner: M.TOKEN, lamports: 2_039_280, data: tokenAccountBytes({ mint: usdc, owner: auth, amount: live }) });
  setAccount(w, launch, { owner: program, lamports: usdc ? base : base + live, data: launchBytes({ ...l, terms: usualTerms(l, launcher, net), bump, quote: usdc ? 1 : 0, mint, vault, quoteVault: qv, launcher, team: l.team || launcher, decimals: token.decimals,
    tPresale: by(LV.PRESALE), tPool: by(LV.POOL), tTeam: by(LV.TEAM), tProtocol: by(LV.PROTOCOL), vest: L.VEST, open: l.open ?? receipts.length, base: usdc ? 0 : base }) });
  const made = receipts.map((r, i) => { const a = addr(`launch:${name}:receipt:${i}`); setAccount(w, a, { owner: program, lamports: 1_447_680, data: receiptBytes({ launch, contributor: r.contributor, amount: r.amount }) }); return a; });
  return { launch, mint, auth, vault, receipts: made };
}
