// node web/test/farm-verify.mjs: every farm transaction the site builds (web/src/farmverify.js: Open, Stake into a
// new or an existing position, Claim, Exit, Claim and exit, the wallet's own token account before the faucet)
// against a backend that lies and nodes that lie or are silent. The third red team's H1
// (/home/ubuntu/vaults-redteam3/web/t2-lying.mjs, Q6: the farm page built Stake/Claim/Exit/Open for the program id
// the backend's /api/config named, from accounts read through its relay) with the opposite outcome: the programs
// are config.js's pins, every account is read from the nodes asked directly, and nothing of the attacker's reaches
// an instruction.
import * as M from "../src/market.js";
import * as F from "../src/farm.js";
import * as FV from "../src/farmverify.js";
import * as V from "../src/verify.js";
import { farmClusters } from "../src/farmpage.js";
import { addr, newWorld, setAccount } from "../../server/test/world.mjs";
import { addFarm, mintBytes, tokenAccountBytes } from "../../server/test/farmworld.mjs";

let passed = 0, failed = 0;
const check = (what, ok, detail = "") => { ok ? passed++ : failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${!ok && detail ? ` (${detail})` : ""}`); };
const refused = async (what, p, want) => { try { const r = await p; check(what, false, `it was built: ${JSON.stringify(r.ixs?.map((i) => i.programId))}`); } catch (e) { check(what, want.test(e.message), e.message); } };
const keysOf = (ix) => ix.keys.map((k) => k.pubkey);
/** No instruction names one of the attacker's values, as program or account. */
const clean = (ixs, bad) => ixs.every((i) => !bad.includes(i.programId) && i.keys.every((k) => !bad.includes(k.pubkey)) && !bad.some((b) => M.hex(i.data).includes(M.hex(M.key(b)))));

// the chain: the pinned program P with a farm, its superseded program O with one, the attacker's program X with a
// look-alike farm of its own mints and vaults; the wallet has a position in each and token accounts of every mint
const P = addr("fv:farm-program"), O = addr("fv:old-farm-program"), X = addr("fv:evil-farm-program");
const pins = { devnet: { program: P, superseded: [O], token2022: true }, "mainnet-beta": { program: addr("fv:main-farm-program"), superseded: [], token2022: true } };
const pin = FV.pinnedFarm(pins, "devnet", {});
const w = newWorld(), me = addr("fv:wallet"), attacker = addr("fv:attacker");
const stake = { mint: addr("fv:stake-mint"), decimals: 6 }, reward = { mint: addr("fv:reward-mint"), decimals: 6, token2022: true, extensions: [[18, 64]] };
const good = addFarm(w, { program: P, name: "fv-good", stake, reward, rate: 1000, start: 299_900_000, end: 301_000_000, total: 5_000_000n, positions: [{ owner: me, amount: 5_000_000n }] });
const old = addFarm(w, { program: O, name: "fv-old", stake, reward, rate: 10, start: 299_000_000, end: 302_000_000, total: 7n, positions: [{ owner: me, amount: 7n }], legacy: true });
const evilStake = { mint: addr("fv:evil-stake-mint"), decimals: 6 }, evilReward = { mint: addr("fv:evil-reward-mint"), decimals: 6 };
const evil = addFarm(w, { program: X, name: "fv-evil", stake: evilStake, reward: evilReward, rate: 1000, start: 299_900_000, end: 301_000_000, positions: [{ owner: me, amount: 1n }] });
setAccount(w, me, { owner: M.SYSTEM, lamports: 5_000_000_000 });
for (const m of [stake, reward, evilStake, evilReward]) setAccount(w, F.ata(me, m.mint, m.token2022 ? M.TOKEN_2022 : M.TOKEN), { owner: m.token2022 ? M.TOKEN_2022 : M.TOKEN, lamports: 2_039_280, data: tokenAccountBytes({ mint: m.mint, owner: me, amount: 10n ** 12n, token2022: m.token2022 }) });
const read = async (list) => list.map((a) => { const x = w.accounts.get(a); return x ? { owner: x.owner, lamports: x.lamports, data: new Uint8Array(x.data) } : null; });
const BAD = [X, attacker, evil.farm, evil.stakeVault, evil.rewardVault, evil.authority, evilStake.mint, evilReward.mint, ...evil.positions, F.ata(me, evilStake.mint), F.ata(me, evilReward.mint)];
const shownOf = (r) => ({ program: r.program, f: r.f, stakeMint: r.sv.mint, rewardMint: r.rv.mint });

// ---------------------------------------------------------------- the pins: the backend's config is not taken
{
  const api = { cluster: "devnet", farm: { clusters: { devnet: { program: X, superseded: [attacker], demo: evil.farm, stake_mint: evilStake.mint, reward_mint: evilReward.mint, faucet: true }, "mainnet-beta": { program: X, superseded: [] } } } };
  const p = FV.pinnedFarm(pins, "devnet", api);
  check("a backend that names another farm program: the page keeps config.js's pin and says so", p.program === P && p.superseded.join() === O && /pinned to/.test(p.problem));
  const cl = farmClusters(pins, api);
  check("farmClusters: the programs are the pins on both clusters, mainnet first; no hint of a backend that names another program is taken (no demo, no test mints, no faucet)", cl.length === 2 && cl[0].cluster === "mainnet-beta" && cl[0].program === pins["mainnet-beta"].program && cl[1].program === P
    && cl.every((k) => !k.demo && !k.stake_mint && !k.faucet));
  const hon = farmClusters(pins, { farm: { clusters: { devnet: { program: P, superseded: [O], demo: good.farm, stake_mint: stake.mint, faucet: true }, "mainnet-beta": { program: pins["mainnet-beta"].program, stake_mint: evilStake.mint } } } });
  check("an honest backend: devnet's hints (demo farm, test mints, faucet) are taken; on mainnet no hint ever is (a mint is named only by the page's own list)", hon[1].demo === good.farm && hon[1].stake_mint === stake.mint && hon[1].faucet && !hon[0].stake_mint);
  check("a cluster with no pin has no farm, whatever the backend says", farmClusters({ devnet: pins.devnet }, api).length === 1 && FV.pinnedFarm({}, "devnet", api).program === null);
  await refused("no pin: nothing is built", FV.stakeTx({ read, pin: FV.pinnedFarm({}, "devnet", api), address: good.farm, wallet: me, position: good.positions[0], amount: 1n }), /no farm program is pinned/);
}
// ---------------------------------------------------------------- the honest case, each transaction
{
  const r = await FV.readFarm({ read, pin, address: good.farm, wallet: me, positions: [good.positions[0], old.positions[0], evil.positions[0], attacker] });
  check("readFarm: the pinned program's farm, its vaults the authority's, the mints as the vaults say; of four positions named only the wallet's in this farm is kept", r.program === P && !r.superseded && r.authority === good.authority && r.sv.mint === stake.mint && r.rv.mint === reward.mint
    && r.rv.tokenProgram === M.TOKEN_2022 && r.positions.length === 1 && r.positions[0].address === good.positions[0] && r.wallet.stake === 10n ** 12n);
  const shown = shownOf(r);
  const s = await FV.stakeTx({ read, pin, address: good.farm, wallet: me, position: good.positions[0], amount: 1000n, shown });
  const k = keysOf(s.ixs[0]);
  check("Stake into the wallet's position: the pinned program, the farm, the position, the wallet, its own stake account, the farm's vault and mint, the authority, SPL Token", s.ixs.length === 1 && s.ixs[0].programId === P
    && k.join() === [good.farm, good.positions[0], me, F.ata(me, stake.mint), good.stakeVault, stake.mint, good.authority, M.TOKEN].join() && s.ixs[0].keys[3].isWritable && clean(s.ixs, BAD));
  const np = addr("fv:new-position");
  const n = await FV.stakeTx({ read, pin, address: good.farm, wallet: me, newPosition: np, amount: 1000n, shown });
  check("Stake into a new position: its account is made as the pinned program's (104 bytes), then Stake with the position signing", n.ixs.length === 2 && n.ixs[0].programId === M.SYSTEM && M.b58encode(n.ixs[0].data.slice(20, 52)) === P && n.ixs[1].programId === P && n.ixs[1].keys[1].pubkey === np && n.ixs[1].keys[1].isSigner && clean(n.ixs, BAD));
  const c = await FV.positionTx({ read, pin, address: good.farm, wallet: me, position: good.positions[0], claim: true, shown });
  check("Claim: the wallet's own reward account (Token-2022, made if missing, the wallet paying), then Claim to the pinned program with the farm's reward vault", c.ixs.length === 2 && c.ixs[0].programId === M.ATA && keysOf(c.ixs[0]).join() === [me, F.ata(me, reward.mint, M.TOKEN_2022), me, reward.mint, M.SYSTEM, M.TOKEN_2022].join()
    && c.ixs[1].programId === P && keysOf(c.ixs[1])[4] === good.rewardVault && keysOf(c.ixs[1])[3] === F.ata(me, reward.mint, M.TOKEN_2022) && clean(c.ixs, BAD));
  const e = await FV.positionTx({ read, pin, address: good.farm, wallet: me, position: good.positions[0], exit: true, shown });
  check("Exit: the wallet's own stake account, then Exit with the farm's stake vault", e.ixs.length === 2 && e.ixs[1].programId === P && e.ixs[1].data[0] === 3 && keysOf(e.ixs[1])[4] === good.stakeVault && clean(e.ixs, BAD));
  const ce = await FV.positionTx({ read, pin, address: good.farm, wallet: me, position: good.positions[0], claim: true, exit: true, shown });
  check("Claim and exit in one transaction: both accounts, then Claim, then Exit", ce.ixs.length === 4 && ce.ixs[2].data[0] === 2 && ce.ixs[3].data[0] === 3 && clean(ce.ixs, BAD));
  const a = await FV.stakeAccountTx({ read, pin, address: good.farm, wallet: me, shown });
  check("the wallet's own stake account before the faucet: the stake mint as the farm's vault says, paid and owned by the wallet", a.ixs.length === 1 && keysOf(a.ixs[0]).join() === [me, F.ata(me, stake.mint), me, stake.mint, M.SYSTEM, M.TOKEN].join());
  const o = await FV.positionTx({ read, pin, address: old.farm, wallet: me, position: old.positions[0], claim: true, exit: true });
  check("a farm of the superseded program (pinned as such): Claim and Exit go to that program, with its legacy records", o.ixs[2].programId === O && o.ixs[3].programId === O && o.read.superseded && clean(o.ixs, BAD));
  await refused("a superseded program takes no new stakes: no Stake is built", FV.stakeTx({ read, pin, address: old.farm, wallet: me, newPosition: np, amount: 1n }), /superseded/);
}
// ---------------------------------------------------------------- the attacker's program, farm, vaults, mints, positions
{
  for (const [what, p] of [["Stake (new position)", FV.stakeTx({ read, pin, address: evil.farm, wallet: me, newPosition: addr("fv:np2"), amount: 1n })], ["Stake (its position)", FV.stakeTx({ read, pin, address: evil.farm, wallet: me, position: evil.positions[0], amount: 1n })],
    ["Claim", FV.positionTx({ read, pin, address: evil.farm, wallet: me, position: evil.positions[0], claim: true })], ["Exit", FV.positionTx({ read, pin, address: evil.farm, wallet: me, position: evil.positions[0], exit: true })],
    ["Claim and exit", FV.positionTx({ read, pin, address: evil.farm, wallet: me, position: evil.positions[0], claim: true, exit: true })], ["the stake account", FV.stakeAccountTx({ read, pin, address: evil.farm, wallet: me })]])
    await refused(`H1 a farm of a program the backend names (not pinned): no ${what} is built`, p, /not to the reference farm program pinned/);
  await refused("H1 the attacker's position named for the pinned farm: no Claim is built", FV.positionTx({ read, pin, address: good.farm, wallet: me, position: evil.positions[0], claim: true }), /not, on chain, this wallet's position/);
  await refused("H1 a position of the pinned farm owned by another wallet: no Exit is built", FV.positionTx({ read, pin, address: good.farm, wallet: attacker, position: good.positions[0], exit: true }), /not, on chain, this wallet's position/);
  await refused("H1 a position of the superseded farm named for the farm in force: no Claim is built", FV.positionTx({ read, pin, address: good.farm, wallet: me, position: old.positions[0], claim: true }), /not, on chain/);
  // a farm of the pinned program whose record names vaults that are not its authority's (as no Open could leave it)
  const forged = addr("fv:forged-farm"), real = w.accounts.get(good.farm);
  const d = Buffer.from(real.data); d.set(M.key(evil.stakeVault), 16);
  setAccount(w, forged, { owner: P, lamports: 1_948_800, data: d });
  await refused("a farm record whose stake vault is not a token account of the farm's authority: nothing is built", FV.stakeTx({ read, pin, address: forged, wallet: me, newPosition: addr("fv:np3"), amount: 1n }), /vault is not a token account of the farm's authority/);
  // a vault whose mint account belongs to the other token program
  const vm = addr("fv:mixed-mint"), tf = addFarm(w, { program: P, name: "fv-mixed", stake: { mint: vm, decimals: 6 }, reward, rate: 1, start: 1, end: 2 });
  setAccount(w, vm, { owner: M.TOKEN_2022, lamports: 1, data: mintBytes({ decimals: 6, extensions: [] }) });
  await refused("a vault of SPL Token whose mint belongs to Token-2022: nothing is built", FV.stakeAccountTx({ read, pin, address: tf.farm, wallet: me }), /not a mint of the vault's token program/);
}
// ---------------------------------------------------------------- the page showed something else
{
  const r = await FV.readFarm({ read, pin, address: good.farm, wallet: me, positions: [good.positions[0]] });
  const lies = [["a rate", { ...shownOf(r), f: { ...r.f, rate: r.f.rate * 100n } }], ["an end", { ...shownOf(r), f: { ...r.f, end: r.f.end + 10_000_000n } }], ["a reward token", { ...shownOf(r), rewardMint: evilReward.mint }], ["a program", { ...shownOf(r), program: X }]];
  for (const [what, shown] of lies) await refused(`the page (read through a lying relay) showed ${what} the chain does not have: no Stake is built`, FV.stakeTx({ read, pin, address: good.farm, wallet: me, position: good.positions[0], amount: 1n, shown }), /not what the page showed/);
  await refused("…nor a Claim", FV.positionTx({ read, pin, address: good.farm, wallet: me, position: good.positions[0], claim: true, shown: lies[0][1] }), /not what the page showed/);
  await refused("a Stake of more than the wallet's account holds (as read directly): nothing is built", FV.stakeTx({ read, pin, address: good.farm, wallet: me, position: good.positions[0], amount: 10n ** 13n }), /does not hold/);
}
// ---------------------------------------------------------------- the nodes asked directly
{
  const node = (fn) => async (url, init) => ({ status: 200, json: async () => fn(url, JSON.parse(init.body)) });
  const acct = (a) => { const x = w.accounts.get(a); return x ? { owner: x.owner, lamports: Number(x.lamports), data: [Buffer.from(x.data).toString("base64"), "base64"] } : null; };
  const honest = (body) => ({ result: { value: body.params[0].map(acct) } });
  const liar = (body) => ({ result: { value: body.params[0].map((a) => (a === good.farm ? { ...acct(evil.farm), owner: P } : acct(a))) } });
  const two = (f1, f2) => node((u, b) => (u === "n1" ? f1(b) : f2(b)));
  await refused("two nodes, one of which gives another farm record at the farm's address: nothing is built", FV.stakeTx({ read: V.rpcReader(["n1", "n2"], two(honest, liar), { retryMs: 1 }), pin, address: good.farm, wallet: me, position: good.positions[0], amount: 1n }), /could not be read for certain/);
  await refused("one node silent where two must answer (mainnet): nothing is built", FV.positionTx({ read: V.rpcReader(["n1", "n2"], two(honest, () => { throw new Error("down"); }), { retryMs: 1 }), pin, address: good.farm, wallet: me, position: good.positions[0], claim: true }), /could not be read for certain/);
  const ok = await FV.positionTx({ read: V.rpcReader(["n1", "n2"], two(honest, honest), { retryMs: 1 }), pin, address: good.farm, wallet: me, position: good.positions[0], claim: true });
  check("two honest nodes: the Claim is built from their read", ok.ixs[1].programId === P);
  // the clock: the slot and the pace each node gives
  const clockNode = (slot, pace) => (b) => (b.method === "getSlot" ? { result: slot } : { result: [{ numSlots: 150, samplePeriodSecs: 150 * pace }] });
  const ck = (f1, f2) => FV.rpcClock(["n1", "n2"], two(f1, f2));
  const c1 = await ck(clockNode(300_000_000, 0.4), clockNode(300_000_010, 0.41))();
  check("the clock: two nodes a few slots apart: the higher slot, the mean pace", c1.slot === 300_000_010n && Math.abs(c1.pace - 0.405) < 1e-9);
  await refused("the clock: two nodes a day apart: no clock", ck(clockNode(300_000_000, 0.4), clockNode(300_216_000, 0.4))().then(() => ({ ixs: [] })), /disagree/);
  await refused("the clock: one silent of two: no clock", ck(clockNode(300_000_000, 0.4), () => { throw new Error("down"); })().then(() => ({ ixs: [] })), /could not be read for certain/);
}
// ---------------------------------------------------------------- Open
{
  const clock = async () => ({ slot: 300_000_000n, pace: 0.4 });
  const fresh = { farm: addr("fv:open-farm"), stakeVault: addr("fv:open-sv"), rewardVault: addr("fv:open-rv") };
  const o = await FV.openTx({ read, clock, pin, funder: me, stakeMint: stake.mint, rewardMint: reward.mint, ...fresh, rate: 10n, from: 750n, len: 1000n, pace: 0.4 });
  const [auth, bump] = F.authority(fresh.farm, P), last = o.ixs.at(-1);
  check("Open: the farm made as the pinned program in force's, two vaults of the mints' own token programs owned by the authority it derives, Open to the pinned program; the start from the nodes' slot",
    o.ixs.length === 6 && M.b58encode(o.ixs[0].data.slice(20, 52)) === P && last.programId === P && keysOf(last).join() === [fresh.farm, me, F.ata(me, reward.mint, M.TOKEN_2022), fresh.rewardVault, reward.mint, auth, M.TOKEN_2022, fresh.stakeVault].join()
    && last.data[1] === bump && o.start === 300_000_750n && o.end === 300_001_750n && M.b58encode(o.ixs[2].data.slice(1, 33)) === auth && M.b58encode(o.ixs[1].data.slice(20, 52)) === M.TOKEN && M.b58encode(o.ixs[3].data.slice(20, 52)) === M.TOKEN_2022 && clean(o.ixs, BAD));
  await refused("Open with a pace the nodes' is not within a tenth of (a relay's lie stretched the farm's length): nothing is built", FV.openTx({ read, clock, pin, funder: me, stakeMint: stake.mint, rewardMint: reward.mint, ...fresh, rate: 10n, from: 750n, len: 1000n, pace: 40 }), /pace/);
  await refused("Open with a budget the wallet's account (read directly) does not hold: nothing is built", FV.openTx({ read, clock, pin, funder: me, stakeMint: stake.mint, rewardMint: reward.mint, ...fresh, rate: 10n ** 12n, from: 750n, len: 1000n, pace: 0.4 }), /does not hold the budget/);
  const fee = addr("fv:fee-mint");
  setAccount(w, fee, { owner: M.TOKEN_2022, lamports: 1, data: mintBytes({ decimals: 6, extensions: [[1, 108]] }) });
  await refused("Open with a Token-2022 mint carrying an extension the program refuses (read directly): nothing is built", FV.openTx({ read, clock, pin, funder: me, stakeMint: fee, rewardMint: reward.mint, ...fresh, rate: 1n, from: 750n, len: 1000n, pace: 0.4 }), /does not take one of these mints/);
  await refused("Open where a 'mint' is the attacker's program account: nothing is built", FV.openTx({ read, clock, pin, funder: me, stakeMint: evil.farm, rewardMint: reward.mint, ...fresh, rate: 1n, from: 750n, len: 1000n, pace: 0.4 }), /does not take/);
  await refused("Open with no pinned program: nothing is built", FV.openTx({ read, clock, pin: { program: null }, funder: me, stakeMint: stake.mint, rewardMint: reward.mint, ...fresh, rate: 1n, from: 750n, len: 1000n, pace: 0.4 }), /no farm program is pinned/);
  const no2022 = { ...pin, token2022: false };
  await refused("Open of a Token-2022 mint where the pin says the program takes none: nothing is built", FV.openTx({ read, clock, pin: no2022, funder: me, stakeMint: stake.mint, rewardMint: reward.mint, ...fresh, rate: 1n, from: 750n, len: 1000n, pace: 0.4 }), /does not take/);
}

console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
