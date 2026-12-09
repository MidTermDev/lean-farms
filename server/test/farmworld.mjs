// Fixture farms for the tests' fake chains: a reference-farm program's farm, its two vaults, their mints (SPL Token
// or Token-2022, with extensions) and a position, written as the program and the token programs lay them out.
import * as M from "../../web/src/market.js";
import * as F from "../../web/src/farm.js";
import { addr, setAccount } from "./world.mjs";

const u64 = (v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v)); return b; };
/** A mint: SPL Token (82 bytes), or Token-2022 with `extensions` ([type number, length]…). */
export function mintBytes({ decimals, mintAuthority = null, freezeAuthority = null, supply = 0n, extensions = null }) {
  const d = Buffer.alloc(extensions ? 166 + extensions.reduce((n, [, l]) => n + 4 + l, 0) : 82);
  if (mintAuthority) { d.writeUInt32LE(1, 0); d.set(M.b58decode(mintAuthority), 4); }
  d.writeBigUInt64LE(BigInt(supply), 36); d[44] = decimals; d[45] = 1;
  if (freezeAuthority) { d.writeUInt32LE(1, 46); d.set(M.b58decode(freezeAuthority), 50); }
  if (extensions) { d[165] = 1; let o = 166; for (const [t, l] of extensions) { d.writeUInt16LE(t, o); d.writeUInt16LE(l, o + 2); o += 4 + l; } }
  return d;
}
export function tokenAccountBytes({ mint, owner, amount = 0n, token2022 = false }) {
  const d = Buffer.alloc(token2022 ? 170 : 165);
  d.set(M.b58decode(mint), 0); d.set(M.b58decode(owner), 32); d.writeBigUInt64LE(BigInt(amount), 64); d[108] = 1;
  if (token2022) { d[165] = 2; d.writeUInt16LE(7, 166); } // (account type, then the immutable-owner extension)
  return d;
}
/** Puts a farm on world `w`: { program, name, stake: { mint, decimals, token2022, extensions, freezeAuthority }, reward: {…},
 * rate, start, end, total (staked), paid, positions: [{ owner, amount }] } → { farm, authority, stakeVault, rewardVault, positions }. */
export function addFarm(w, { program, name, stake, reward, rate, start, end, total = 0n, paid = 0n, acc = 0n, positions = [], legacy = false }) {
  const farm = addr(`farm:${name}`), [authority, bump] = F.authority(farm, program), sv = addr(`farm:${name}:stake-vault`), rv = addr(`farm:${name}:reward-vault`);
  const budget = BigInt(rate) * (BigInt(end) - BigInt(start));
  for (const [m, vault, amount] of [[stake, sv, total], [reward, rv, budget - BigInt(paid)]]) {
    const tp = m.token2022 ? M.TOKEN_2022 : M.TOKEN;
    setAccount(w, m.mint, { owner: tp, lamports: 1_461_600, data: mintBytes({ decimals: m.decimals, mintAuthority: m.mintAuthority, freezeAuthority: m.freezeAuthority, extensions: m.token2022 ? m.extensions || [] : null }) });
    setAccount(w, vault, { owner: tp, lamports: 2_039_280, data: tokenAccountBytes({ mint: m.mint, owner: authority, amount, token2022: m.token2022 }) });
  }
  // (`legacy`: a superseded program's records: a scale at 104 and a carry at 128 in the farm, a 96-byte position)
  const d = Buffer.concat([Buffer.from("LFARM001"), u64(bump), Buffer.from(M.b58decode(sv)), Buffer.from(M.b58decode(rv)), u64(rate), u64(start), u64(end), u64(legacy ? F.U64_MAX / budget : 0), u64(start), u64(acc), u64(0), u64(total), u64(paid)]);
  setAccount(w, farm, { owner: program, lamports: 1_948_800, data: d });
  const made = positions.map((p, i) => {
    const a = addr(`farm:${name}:position:${i}`);
    setAccount(w, a, { owner: program, lamports: legacy ? 1_559_040 : 1_614_720, data: Buffer.concat([Buffer.from("LFPOS001"), Buffer.from(M.b58decode(farm)), Buffer.from(M.b58decode(p.owner)), u64(p.amount), u64(p.mark ?? 0), ...(legacy ? [] : [u64(0)]), u64(p.rewards ?? 0)]) });
    return a;
  });
  return { farm, authority, bump, stakeVault: sv, rewardVault: rv, positions: made };
}
