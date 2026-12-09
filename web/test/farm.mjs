// node web/test/farm.mjs [web/src/farm-fixtures.json]
// web/src/farm.js against the LiteSVM run of farm/build/lean_farms.so that wrote the fixtures (`make farm-fixtures`):
// every instruction is built again from its accounts and must be the same bytes and flags; the authority is the
// program address Rust derived; and for every step of a random run over three farms (a small budget, a usual one,
// one near 2^64) the mirror of the program's arithmetic must give the farm's and the position's records as the
// program left them, what each Claim paid and what each Exit returned, and must say "fails" exactly where the
// program refused for its arithmetic.
import { readFileSync } from 'fs';
import * as F from '../src/farm.js';

const fx = JSON.parse(readFileSync(process.argv[2] ?? new URL('../src/farm-fixtures.json', import.meta.url), 'utf8'));
let passed = 0, failed = 0;
const check = (what, ok, detail = '') => { ok ? passed++ : failed++; if (!ok || !process.env.QUIET) console.log(`${ok ? 'ok  ' : 'FAIL'}  ${what}${detail ? ` (${detail})` : ''}`); };
const unhex = (h) => Uint8Array.from(h.match(/../g) ?? [], (x) => parseInt(x, 16));
const hex = (b) => Array.from(b, (x) => x.toString(16).padStart(2, '0')).join('');
const same = (a, b) => JSON.stringify(a, (_, v) => (typeof v === 'bigint' ? v.toString() : v)) === JSON.stringify(b, (_, v) => (typeof v === 'bigint' ? v.toString() : v));
const program = fx.program;

// ---- instructions ----
for (const e of fx.instructions) {
  const k = e.keys.map((x) => x.pubkey);
  const a = { program, farm: k[0], position: k[1], user: k[2], userToken: k[3], authority: k[6] };
  const i = e.name === 'open' ? F.open({ program, farm: k[0], funder: k[1], funderToken: k[2], rewardVault: k[3], rewardMint: k[4], authority: k[5], stakeVault: k[7], bump: e.bump, rate: e.rate, start: e.start, end: e.end })
    : e.name === 'stake' || e.name === 'stake_new' ? F.stake({ ...a, stakeVault: k[4], stakeMint: k[5], amount: e.amount, newPosition: e.name === 'stake_new' })
    : e.name === 'claim' ? F.claim({ ...a, rewardVault: k[4], rewardMint: k[5] }) : F.exit({ ...a, stakeVault: k[4], stakeMint: k[5] });
  check(`instruction ${e.name}: the same accounts, flags and data as the LiteSVM run sent`, i.programId === e.programId && same(i.keys, e.keys) && hex(i.data) === e.data && k[e.name === 'open' ? 6 : 7] === 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA');
  if (e.name === 'open') {
    const f = F.decodeFarm(unhex(e.farm_after)), b = BigInt(e.rate) * (BigInt(e.end) - BigInt(e.start));
    check(`open: the record decodes to what was sent (rate ${e.rate}, ${BigInt(e.end) - BigInt(e.start)} slots), scale = floor((2^64-1)/budget), the schedule at its start`,
      f && f.rate === BigInt(e.rate) && f.start === BigInt(e.start) && f.end === BigInt(e.end) && f.bump === e.bump && f.stakeVault === k[7] && f.rewardVault === k[3]
      && F.budget(f) === b && f.scale === F.scaleOf(b) && f.last === f.start && f.acc === 0n && f.carry === 0n && f.total === 0n && f.paid === 0n);
    check('open: the authority is the address the farm\'s stored bump derives', F.authorityOf(k[0], f.bump, program) === k[5] && F.authority(k[0], program)[0] === k[5]);
  }
}
for (const a of fx.authorities) check(`authority of ${a.farm.slice(0, 8)}… is ["farm", farm, bump] under the program`, F.authority(a.farm, program)[0] === a.authority);

// ---- every step: records and payments ----
const n = { stake: 0, claim: 0, exit: 0 }, bad = [];
let paidTotal = 0n, refusedArith = 0, refusedOther = 0, pendingAhead = 0;
for (const [i, s] of fx.steps.entries()) {
  const f0 = F.decodeFarm(unhex(s.farm_before)), p0 = F.decodePosition(unhex(s.pos_before)), slot = BigInt(s.slot);
  const f1 = F.decodeFarm(unhex(s.farm_after)), p1 = F.decodePosition(unhex(s.pos_after));
  if (!s.ok) {
    // a refusal: a Claim or Exit of a position that does not exist yet, or an amount the arithmetic refuses
    const m = p0 || s.op === 'stake' ? F.apply(s.op, f0, p0, slot, BigInt(s.amount)) : 'no position';
    if (m === null) refusedArith++; else if (m === 'no position') refusedOther++; else bad.push(`step ${i}: the program refused a ${s.op} the mirror computes`);
    if (s.farm_before !== s.farm_after || s.pos_before !== s.pos_after) bad.push(`step ${i}: a refused instruction changed a record`);
    continue;
  }
  n[s.op]++;
  const m = F.apply(s.op, f0, p0, slot, BigInt(s.amount));
  if (!m) { bad.push(`step ${i}: the mirror fails a ${s.op} the program ran`); continue; }
  if (!same(m.farm, f1)) bad.push(`step ${i} (${s.op}, farm ${s.farm}): farm record ${JSON.stringify(m.farm, (_, v) => String(v))} is not the chain's`);
  if (!same({ amount: m.position.amount, mark: m.position.mark, rewards: m.position.rewards }, { amount: p1.amount, mark: p1.mark, rewards: p1.rewards })) bad.push(`step ${i} (${s.op}): position record differs`);
  if (s.op === 'claim') {
    if (m.paid !== BigInt(s.reward_paid) || F.pending(f0, p0, slot) !== BigInt(s.reward_paid)) bad.push(`step ${i}: pending ${F.pending(f0, p0, slot)} but the Claim paid ${s.reward_paid}`);
    paidTotal += BigInt(s.reward_paid);
    // what the page shows a moment earlier is never more than what the Claim then pays
    for (const back of [1n, 5n, 60n]) if (slot > back) { const q = F.pending(f0, p0, slot - back); if (q === null || q > BigInt(s.reward_paid)) bad.push(`step ${i}: pending ${back} slots earlier is more than was paid`); else pendingAhead++; }
  } else if (BigInt(s.reward_paid) !== 0n) bad.push(`step ${i}: a ${s.op} paid rewards`);
  if (s.op === 'exit' && (m.returned !== BigInt(s.stake_returned) || !same({ ...f0, total: f1.total }, f1) || p1.mark !== p0.mark || p1.rewards !== p0.rewards)) bad.push(`step ${i}: exit returned ${s.stake_returned}, or touched the reward state`);
  if (s.op === 'stake' && BigInt(s.stake_returned) !== -BigInt(s.amount)) bad.push(`step ${i}: stake moved ${s.stake_returned}`);
}
check(`the mirror gives the farm's and the position's records after each of ${n.stake} Stakes, ${n.claim} Claims and ${n.exit} Exits, on three farms`, bad.length === 0, bad.slice(0, 5).join('; '));
check(`pending rewards computed before each Claim equal what the Claim paid (${n.claim} Claims, ${paidTotal} units in all), and are never more a few slots earlier (${pendingAhead} readings)`, bad.length === 0 && n.claim > 50 && paidTotal > 0n);
check(`where the program refused (${fx.steps.filter((s) => !s.ok).length} steps), the mirror says so too: ${refusedArith} for its arithmetic, ${refusedOther} for a position that did not exist`, bad.length === 0);
check('an Exit reads nothing of the reward state: the mirror returns the stake from a farm whose reward numbers are nonsense', (() => {
  const s = fx.steps.find((x) => x.ok && x.op === 'exit' && BigInt(x.stake_returned) > 0n), f = F.decodeFarm(unhex(s.farm_before)), p = F.decodePosition(unhex(s.pos_before));
  const m = F.apply('exit', { ...f, acc: F.U64_MAX, carry: F.U64_MAX, scale: 0n, rate: F.U64_MAX }, { ...p, mark: F.U64_MAX, rewards: F.U64_MAX }, 0n);
  return m && m.returned === BigInt(s.stake_returned) && F.pending({ ...f, scale: 0n, total: 1n, last: 0n }, p, f.end) === null;
})());
check('decoders refuse what is not a record: a zeroed account, another tag, another length', F.decodeFarm(new Uint8Array(152)) === null && F.decodePosition(new Uint8Array(96)) === null
  && F.decodeFarm(unhex(fx.steps[0].pos_before.padEnd(304, '0'))) === null && F.decodePosition(unhex(fx.steps[0].farm_before).slice(0, 96)) === null && F.decodeFarm(new Uint8Array(151)) === null);
console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
