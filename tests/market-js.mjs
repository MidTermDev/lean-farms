// node tests/market-js.mjs web/src/market-fixtures.json
// web/src/market.js against the LiteSVM run that wrote the fixtures (`make fixtures`): every instruction the tests sent
// is built again from its parameters and must be the same bytes and accounts; the account images must decode to what
// was posted; program addresses, associated token accounts, the commitment and SHA-256 must agree with Rust's.
import { readFileSync } from 'fs';
import { createHash } from 'crypto';
import * as M from '../web/src/market.js';

const fx = JSON.parse(readFileSync(process.argv[2] ?? 'web/src/market-fixtures.json', 'utf8'));
const { market, treasury } = fx;
const get = (kind, name) => fx.entries.find((e) => e.kind === kind && e.name === name);
let passed = 0, failed = 0;
const check = (what, ok, detail = '') => {
  ok ? passed++ : failed++;
  console.log(`${ok ? 'ok  ' : 'FAIL'}  ${what}${detail ? ` (${detail})` : ''}`);
};
const eq = (a, b) => JSON.stringify(a, (_, v) => (typeof v === 'bigint' ? v.toString() : v)) ===
  JSON.stringify(b, (_, v) => (typeof v === 'bigint' ? v.toString() : v));

const builders = {
  InitConfig: (p) => M.initConfig({ market, ...p }), SetConfig: (p) => M.setConfig({ market, ...p }),
  PostSol: (p) => M.post({ market, ...p }), PostLean: (p) => M.post({ market, ...p }), Submit: (p) => M.submit({ market, ...p }),
  Award: (p) => M.award({ market, ...p }), Veto: (p) => M.veto({ market, ...p }), ReleaseSol: (p) => M.releaseSol({ market, ...p }),
  ReleaseLean: (p) => M.releaseLean({ market, ...p }), RefundSol: (p) => M.refundSol({ market, ...p }),
  RefundLean: (p) => M.refundLean({ market, ...p }), TreasuryInit: (p) => M.treasuryInit({ treasury, ...p }),
  TreasurySet: (p) => M.treasurySet({ treasury, ...p }), Buyback: (p) => M.buyback({ treasury, ...p }),
  Fund: (p) => M.fund({ treasury, ...p }),
};
for (const e of fx.entries.filter((e) => e.kind === 'ix')) {
  const i = builders[e.name](e.params);
  const keys = i.keys.map((k) => [k.pubkey, k.isSigner, k.isWritable]);
  check(`${e.name}: the same program, accounts and data`, i.programId === e.programId && eq(keys, e.accounts) && M.hex(i.data) === e.data,
    i.programId === e.programId && eq(keys, e.accounts) ? (M.hex(i.data) === e.data ? '' : `data ${M.hex(i.data)}`) : `accounts ${JSON.stringify(keys)}`);
}
check('every instruction kind is in the fixtures', Object.keys(builders).every((n) => get('ix', n)));

// program addresses, associated token accounts, the commitment, SHA-256
const pl = get('ix', 'PostLean').params;
check('vaultAuth: ["vlt1", bounty] and its bump, as Rust finds them', eq(M.vaultAuth(pl.bounty, market), [pl.vaultAuth, pl.bump]));
check('ataAddress: the vault is the associated token account of vaultAuth', M.ataAddress(pl.vaultAuth, pl.leanMint) === pl.vault);
const ti = get('ix', 'TreasuryInit').params;
check('treasuryAuth: ["trs1", tconfig] and its bump', eq(M.treasuryAuth(ti.tconfig, treasury), [ti.auth, ti.bump]));
check('ataAddress: wSOL (SPL Token) and $LEAN (Token-2022) accounts of the treasury authority',
  M.ataAddress(ti.auth, M.NATIVE_MINT, M.TOKEN) === ti.wsol && M.ataAddress(ti.auth, ti.leanMint) === ti.leanAcct);
const sp = get('ix', 'Submit').params;
check('sha256("archive")', M.hex(M.sha256(new TextEncoder().encode('archive'))) === sp.archiveSha256);
check('commitment = sha256("lpm-commit-v1" ‖ bounty ‖ payee ‖ sha256(archive))', M.hex(M.commitment(sp.bounty, sp.payee, sp.archiveSha256)) === sp.commitment);
let shaOk = true;
for (const n of [0, 1, 55, 56, 63, 64, 65, 119, 120, 1000, 100000]) {
  const b = Uint8Array.from({ length: n }, (_, i) => (i * 131 + n) & 255);
  shaOk &&= M.hex(M.sha256(b)) === createHash('sha256').update(b).digest('hex');
}
check('sha256 agrees with Node\'s on 11 lengths across block boundaries', shaOk);
check('base58 round trip, leading zeros kept', M.b58encode(M.b58decode(M.SYSTEM)) === M.SYSTEM && M.b58decode(M.SYSTEM).length === 32);

// account images
const acc = (n) => Uint8Array.from(get('account', n).data.match(/../g), (h) => parseInt(h, 16));
const ic = get('ix', 'InitConfig').params;
const c = M.decodeConfig(acc('config'));
check('decodeConfig: the config InitConfig made', c && c.admin === ic.admin && c.checker === ic.checker && c.feeVault === ic.feeVault
  && c.leanMint === ic.leanMint && c.leanDecimals === 6 && c.delay === Number(ic.delay) && c.grace === Number(ic.grace)
  && c.nextChecker === null && M.checkerAt(c, 0) === ic.checker);
check('checkerAt: a pending checker counts from nextFrom', M.checkerAt({ checker: 'a', nextChecker: 'b', nextFrom: 10 }, 9) === 'a'
  && M.checkerAt({ checker: 'a', nextChecker: 'b', nextFrom: 10 }, 10) === 'b');
const ps = get('ix', 'PostSol').params;
const bs = M.decodeBounty(acc('bountySolOpen'));
check('decodeBounty: the SOL bounty Post made', bs && bs.state === M.OPEN && bs.kind === M.SOL && bs.sponsor === ps.sponsor
  && bs.refundTo === ps.sponsor && bs.config === ps.config && bs.expiry === Number(ps.expiry) && bs.vault === null
  && bs.base === M.rent(448) && bs.buildHash === ps.buildHash && bs.statementHash === ps.statementHash && bs.envHash === ps.envHash
  && bs.programId === M.b58encode(M.key(ps.programId)) && bs.submissions === 0 && bs.winner === null);
const bl = M.decodeBounty(acc('bountyLeanOpen'));
check('decodeBounty: the $LEAN bounty Post made', bl && bl.kind === M.LEAN && bl.vault === pl.vault && bl.refundTo === pl.refundTo
  && bl.vaultBump === pl.bump && bl.feeVault === null);
const aw = get('ix', 'Award').params;
const ba = M.decodeBounty(acc('bountySolAwarded'));
check('decodeBounty: the bounty Award made', ba && ba.state === M.AWARDED && ba.winner === aw.payee && ba.commitment === aw.commitment
  && ba.verdictHash === aw.verdictHash && ba.awardIndex === aw.index && ba.submissions === 2);
const r = M.release(market, aw.bounty, ba, c.leanMint);
check('release(): built from the awarded record', eq(r.keys.map((k) => k.pubkey), [aw.bounty, ba.winner, ba.feeVault, ba.sponsor]) && r.data[0] === 6);
const rl = M.release(market, pl.bounty, { ...bl, winner: pl.refundTo }, pl.leanMint);
check('release(): a $LEAN record gives its vault authority from the stored bump', rl.keys[4].pubkey === pl.vaultAuth && rl.keys.length === 7);
check('solPayout: 5% rounded down', eq(M.solPayout(M.rent(448) + 21n, { base: M.rent(448) }), { reward: 21n, fee: 1n, winner: 20n }));
const t = M.decodeTreasury(acc('treasuryConfig'));
check('decodeTreasury: the config Init made', t && t.admin === ti.admin && t.buybackAuthority === ti.buybackAuthority && t.pool === ti.pool
  && t.wsol === ti.wsol && t.leanAcct === ti.leanAcct && t.authBump === ti.bump && t.maxIn === BigInt(ti.maxIn)
  && t.interval === Number(ti.interval) && t.marketConfig === ti.marketConfig && t.base === M.rent(336));
const sub = get('ix', 'Submit'), dsub = M.decodeIx(Uint8Array.from(sub.data.match(/../g), (x) => parseInt(x, 16)), sub.accounts.map((a) => a[0]));
check('decodeIx: the Submit read back', dsub?.name === 'Submit' && dsub.commitment === sp.commitment && dsub.accounts.payee === sp.payee);
const bb = get('ix', 'Buyback'), dbb = M.decodeTreasuryIx(Uint8Array.from(bb.data.match(/../g), (x) => parseInt(x, 16)), bb.accounts.map((a) => a[0]));
check('decodeTreasuryIx: the Buyback read back (15 accounts)', bb.accounts.length === 15 && dbb?.amount === BigInt(bb.params.amount) && dbb.accounts.leanAcct === bb.params.leanAcct);
check('submitIndex: the index from a Submit log line', M.submitIndex('Program log: 0x4c504d53, 0x1f, 0x0, 0x0, 0x0') === 31
  && M.submitIndex('Program log: 0x1, 0x2, 0x0, 0x0, 0x0') === null);

console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
