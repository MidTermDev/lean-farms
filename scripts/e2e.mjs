#!/usr/bin/env node
// The end-to-end scenario (DESIGN.md §7.5), against a cluster set up as scripts/devnet-setup.mjs does, with the
// backend and the checker running (scripts/e2e.sh starts them): statements from the checker's corpus (toy and the
// kit's counter, a bytecode statement), SOL and $LEAN bounties, an honest and a malicious proof, commit then reveal,
// the checker's verdicts and Awards, a Veto, Release after the window with the 5% fee, the buyback, a treasury
// bounty funded and cancelled, an expiry refund and a cancel. Every balance is checked to the lamport and base unit,
// from the transactions' own balance records. The payer of every transaction this script sends is DEPLOYER, so the
// other accounts move only by what the programs do. The actors are fresh keys, swept back to DEPLOYER at the end.
// The checker builds by allow-list (DESIGN.md §3.11): the sponsors sign their statement uploads, the scenario
// writes its sponsors and provers to ALLOW_FILE (the checker's LPM_ALLOW), and one prover left off the list shows
// that its proof is stored and waits.
//   RPC, API (the backend), KEYS (role key files), DEPLOYER, REWARD (lamports of a SOL bounty; 1 SOL, devnet 0.1),
//   ALLOW_FILE
import { readFileSync, writeFileSync } from 'node:fs';
import { randomBytes } from 'node:crypto';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import * as M from '../web/src/market.js';
import { rpcClient, buildTransaction, signer, checkRecord, sha256 } from '../server/chain.mjs';
import { tar } from '../server/test/tar.mjs';
import { verifyReceipt } from '../checker/common.mjs';
import { readTar, checkPackage } from '../web/src/pkg.js';
import { gunzipSync } from 'node:zlib';

const E = process.env, repo = join(dirname(fileURLToPath(import.meta.url)), '..'), corpus = join(repo, 'checker/corpus');
const rpc = rpcClient(E.RPC ?? 'https://api.devnet.solana.com'), API = E.API ?? 'http://127.0.0.1:18080';
const key = (n) => signer(join(E.KEYS, `${n}.json`)), pub = (n) => key(n).publicKey;
const payer = signer(E.DEPLOYER), REWARD = BigInt(E.REWARD ?? 1_000_000_000), LEAN_REWARD = 1_000_000_000n; // 1,000 $LEAN
const market = pub('market'), treasury = pub('treasury'), config = pub('market-config'), tconfig = pub('treasury-config');
const mint = pub('mint'), RENT = M.rent(448);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const t0 = Date.now(), log = (...a) => console.log(`[${((Date.now() - t0) / 1000).toFixed(0).padStart(4)} s]`, ...a);
let passed = 0, failed = 0;
const check = (what, ok, detail = '') => { ok ? passed++ : failed++; log(`${ok ? 'ok  ' : 'FAIL'}  ${what}${!ok && detail ? ` (${detail})` : ''}`); };
const eq = (a, b) => String(a) === String(b);

// ---------------------------------------------------------------- chain
const acct = async (a) => (await rpc.call('getAccountInfo', [a, { encoding: 'base64', commitment: 'confirmed' }])).value;
const data = async (a) => { const v = await acct(a); return v ? Buffer.from(v.data[0], 'base64') : null; };
const lamports = async (a) => BigInt((await acct(a))?.lamports ?? 0);
const tokens = async (a) => (await data(a))?.readBigUInt64LE(64) ?? 0n;
const bounty = async (b) => { const d = await data(b); return d && M.decodeBounty(d, b); };
const chainNow = async () => rpc.call('getBlockTime', [await rpc.call('getSlot', [{ commitment: 'confirmed' }])]);
async function send(what, ixs, signers = []) {
  const { value } = await rpc.call('getLatestBlockhash', [{ commitment: 'confirmed' }]);
  const tx = buildTransaction(ixs, payer.publicKey, value.blockhash, [payer, ...signers]);
  const sig = await rpc.call('sendTransaction', [tx.bytes.toString('base64'), { encoding: 'base64', preflightCommitment: 'confirmed' }]);
  for (let i = 0; i < 90; i++) {
    const st = (await rpc.call('getSignatureStatuses', [[sig]])).value[0];
    if (st?.err) throw new Error(`${what}: ${JSON.stringify(st.err)} (${sig})`);
    if (st && st.confirmationStatus !== 'processed') return sig;
    await sleep(1000);
  }
  throw new Error(`${what}: not confirmed (${sig})`);
}
/** What a transaction did to accounts, from its own records: lamports and token deltas, and the fee. */
async function effects(sig) {
  let tx;
  for (let i = 0; i < 30 && !tx; i++) { tx = await rpc.call('getTransaction', [sig, { encoding: 'json', commitment: 'confirmed', maxSupportedTransactionVersion: 0 }]); if (!tx) await sleep(1000); }
  const keys = tx.transaction.message.accountKeys, m = tx.meta;
  const tok = (l, i) => BigInt(l.find((x) => x.accountIndex === i)?.uiTokenAmount.amount ?? 0);
  return { tx, sol: (a) => { const i = keys.indexOf(a); return i < 0 ? 0n : BigInt(m.postBalances[i]) - BigInt(m.preBalances[i]); },
    pre: (a) => BigInt(m.preBalances[keys.indexOf(a)]), tok: (a) => { const i = keys.indexOf(a); return i < 0 ? 0n : tok(m.postTokenBalances, i) - tok(m.preTokenBalances, i); },
    preTok: (a) => tok(m.preTokenBalances, keys.indexOf(a)) };
}
/** The newest transaction of an address whose top-level instructions include `program` with tag `tag`. */
async function lastTx(addr, program, tag) {
  for (const s of await rpc.call('getSignaturesForAddress', [addr, { limit: 20, commitment: 'confirmed' }])) {
    if (s.err) continue;
    const tx = await rpc.call('getTransaction', [s.signature, { encoding: 'json', commitment: 'confirmed', maxSupportedTransactionVersion: 0 }]);
    const k = tx?.transaction.message.accountKeys;
    if (tx && tx.transaction.message.instructions.some((i) => k[i.programIdIndex] === program && M.b58decode(i.data)[0] === tag)) return s.signature;
  }
  return null;
}
async function until(what, f, seconds = 1800) {
  for (let i = 0; i < seconds / 2; i++) { const v = await f(); if (v) return v; await sleep(2000); }
  throw new Error(`timed out waiting for ${what}`);
}
const get = async (p) => (await fetch(API + p)).json();
const postGz = async (p, body, headers = {}) => { const r = await fetch(API + p, { method: 'POST', headers: { 'content-type': 'application/gzip', ...headers }, body }); return { status: r.status, json: await r.json() }; };
/** The headers of a statement upload signed by `k` (market.js uploadMessage). */
const signedBy = (k, statementHash) => ({ 'x-wallet': k.publicKey, 'x-signature': M.b58encode(k.sign(M.uploadMessage(C.cluster, statementHash))) });

// ---------------------------------------------------------------- packages and archives from the corpus
const pkgOf = (name, list) => tar(list.map((p) => ({ path: p, data: readFileSync(join(corpus, 'statements', name, p)) })));
const arcOf = (dir) => tar([{ path: 'Solution.lean', data: readFileSync(join(corpus, dir, 'Solution.lean')) }]);
const PKG = { toy: pkgOf('toy', ['Bounty.lean', 'README.md', 'bounty.json']),
  counter: pkgOf('counter', ['Bounty.lean', 'Bounty/Program.lean', 'README.md', 'bounty.json', 'program.so']) };
const ARC = { honestToy: arcOf('honest/toy'), sorry: arcOf('malicious/sorry'), honestCounter: arcOf('honest/counter') };

// ---------------------------------------------------------------- the run
const C = await get('/api/config');
const cfg = M.decodeConfig(await data(config)), tcfg = M.decodeTreasury(await data(tconfig));
check('the backend indexes the official config; the checker in force is the checker key', C.config === config && C.checker === pub('checker') && M.checkerAt(cfg, await chainNow()) === pub('checker'));
check('the fee vault is the treasury config; the treasury points at the market config, the AMM and the pool', cfg.feeVault === tconfig && tcfg.marketConfig === config && tcfg.ammProgram === pub('amm') && tcfg.pool === pub('pool'));
const envHash = C.environments[0].env_hash;

const actor = () => signer(randomBytes(32));
const seeds = Object.fromEntries(['sponsor', 'sponsorL', 'p1', 'p2', 'p3', 'y1', 'y2', 'y3', 'y4', 'outsider'].map((n) => [n, randomBytes(32)]));
const A = Object.fromEntries(Object.entries(seeds).map(([n, s]) => [n, signer(s)]));
// the wallets the checker builds for: the sponsors and the provers, not the outsider
if (E.ALLOW_FILE) writeFileSync(E.ALLOW_FILE, [A.sponsor, A.sponsorL, A.p1, A.p2, A.p3].map((k) => k.publicKey).join('\n') + '\n');
// the actors' keys, so that a run that stops half way can be swept back (ACTORS: a file, mode 600)
if (E.ACTORS) writeFileSync(E.ACTORS, JSON.stringify(Object.fromEntries(Object.entries(seeds).map(([n, s]) => [n, [...s]]))), { mode: 0o600 });
const tadmin = key('treasury-admin'), admin = key('admin');
log('funding the actors and the service keys');
await send('fund', [M.transfer({ from: payer.publicKey, to: A.sponsor.publicKey, lamports: 3n * REWARD + 30_000_000n }),
  M.transfer({ from: payer.publicKey, to: A.sponsorL.publicKey, lamports: 20_000_000n }),
  M.transfer({ from: payer.publicKey, to: A.p1.publicKey, lamports: REWARD / 10n + 1_000_000n }),
  M.transfer({ from: payer.publicKey, to: A.outsider.publicKey, lamports: 1_000_000n }),
  ...(await Promise.all([['cranker', 50_000_000n], ['buyback', 20_000_000n], ['checker', 50_000_000n], ['treasury-admin', 20_000_000n]]
    .map(async ([n, min]) => [pub(n), min - await lamports(pub(n))]))).filter(([, d]) => d > 0n).map(([to, d]) => M.transfer({ from: payer.publicKey, to, lamports: d }))]);
const ataL = M.ataAddress(A.sponsorL.publicKey, mint), ataY3 = M.ataAddress(A.y3.publicKey, mint);
await send('$LEAN for the $LEAN sponsor', [M.createAta({ payer: payer.publicKey, owner: A.sponsorL.publicKey, mint }), M.createAta({ payer: payer.publicKey, owner: A.y3.publicKey, mint }),
  M.transferChecked({ source: M.ataAddress(admin.publicKey, mint), mint, dest: ataL, owner: admin.publicKey, amount: LEAN_REWARD, decimals: 6 })], [admin]);

log('statements: upload, then wait for the preflight records');
const S = {};
{
  const first = await postGz('/api/statements', PKG.toy); // unsigned: stored, and it waits
  if (C.checking === 'allow-list') check('an unsigned statement upload is stored and waits (no job)', first.json.job === null && /waiting for the checker/.test(first.json.waiting ?? ''), JSON.stringify(first.json));
  for (const [n, gz] of Object.entries(PKG)) {
    const hash = (await checkPackage(readTar(gunzipSync(gz)))).statementHash;
    const r = await postGz('/api/statements', gz, signedBy(n === 'counter' ? A.sponsorL : A.sponsor, hash));
    check(`statement ${n} uploaded, signed by its sponsor`, r.status === 200 && r.json.statement_hash === hash, JSON.stringify(r.json));
    S[n] = r.json;
  }
}
for (const n of Object.keys(PKG)) {
  const st = await until(`preflight of ${n}`, async () => { const s = await get(`/api/statements/${S[n].statement_hash}`); return s.preflight && s; });
  const rec = JSON.parse(st.preflight.record);
  check(`statement ${n}: the build hash is the pinned program.so's`, st.build_hash === (n === 'counter' ? sha256(readFileSync(join(corpus, 'statements/counter/program.so'))).toString('hex') : null));
  S[n].build_hash = st.build_hash;
  check(`preflight of ${n}: ok, signed by the checker, kernel print given, flags ${JSON.stringify(st.flags)}`, rec.result === 'ok' && checkRecord(st.preflight.record, st.preflight.signature, pub('checker')).signed && !!st.kernel_print);
  check(`statement ${n} is ${n === 'counter' ? 'a bytecode' : 'a model-level'} statement`, st.subject === (n === 'counter' ? 'bytecode' : 'model'));
}

async function post(name, { sp, kind = M.SOL, reward, expiry, statement, refundTo, fund = true }) {
  const b = actor(), lean = kind === M.LEAN, s = S[statement];
  const [vaultAuth, bump] = lean ? M.vaultAuth(b.publicKey, market) : [null, 0], vault = lean ? M.ataAddress(vaultAuth, mint) : null;
  const ixs = [M.createAccount({ from: sp.publicKey, to: b.publicKey, space: 448, owner: market })];
  if (lean) ixs.push(M.createAta({ payer: sp.publicKey, owner: vaultAuth, mint }));
  ixs.push(M.post({ market, sponsor: sp.publicKey, bounty: b.publicKey, config, kind, expiry, programId: null, buildHash: s.build_hash, statementHash: s.statement_hash, envHash,
    refundTo, vault, vaultAuth, bump }));
  if (fund) ixs.push(lean ? M.transferChecked({ source: refundTo, mint, dest: vault, owner: sp.publicKey, amount: reward, decimals: 6 }) : M.transfer({ from: sp.publicKey, to: b.publicKey, lamports: reward }));
  await send(`Post ${name}`, ixs, [sp, b]);
  const d = await bounty(b.publicKey);
  check(`Post ${name}: OPEN, ${lean ? '$LEAN' : 'SOL'}, base = rent, terms copied from the config, the four hashes`, d.state === M.OPEN && d.kind === kind && d.base === RENT && d.sponsor === sp.publicKey
    && d.grace === cfg.grace && d.delay === cfg.delay && d.expiry === expiry && d.statementHash === s.statement_hash && d.envHash === envHash && eq(d.buildHash, s.build_hash) && d.feeVault === (lean ? null : tconfig));
  const held = lean ? await tokens(vault) : (await lamports(b.publicKey)) - RENT;
  check(`Post ${name}: the escrow holds the reward`, held === (fund ? reward : 0n), `${held}`);
  return { name, address: b.publicKey, sp, kind, vault, vaultAuth, reward };
}
const now = await chainNow();
const B3 = await post('B3 (SOL, toy; to be vetoed, then refunded at expiry)', { sp: A.sponsor, reward: REWARD / 2n, expiry: now + 60, statement: 'toy' });
const B1 = await post('B1 (SOL, toy)', { sp: A.sponsor, reward: REWARD, expiry: now + 7200, statement: 'toy' });
const B2 = await post('B2 ($LEAN, counter: bytecode)', { sp: A.sponsorL, kind: M.LEAN, reward: LEAN_REWARD, expiry: now + 7200, statement: 'counter', refundTo: ataL });
const B5 = await post('B5 (SOL, toy; cancelled)', { sp: A.sponsor, reward: REWARD / 4n, expiry: now + 7200, statement: 'toy' });

// cancel: the sponsor signs, no submission yet
{
  const sig = await send('Cancel B5', [M.refund(market, B5.address, await bounty(B5.address), mint, true)], [A.sponsor]);
  const e = await effects(sig);
  check('Cancel B5 (no submissions): the sponsor gets the reward and the rent back, exactly; the bounty is gone', e.sol(A.sponsor.publicKey) === RENT + B5.reward && e.sol(B5.address) === -(RENT + B5.reward) && !(await acct(B5.address)));
}
// a top-up of B1 by a third party
await send('top-up B1', [M.transfer({ from: A.p1.publicKey, to: B1.address, lamports: REWARD / 10n })], [A.p1]);

// submissions: commit (the payee bound by the commitment), then reveal
async function submit(B, prover, payee, archive) {
  const c = M.commitment(B.address, payee, sha256(archive));
  const index = (await bounty(B.address)).submissions;
  const sig = await send(`Submit ${B.name}`, [M.submit({ market, prover: prover.publicKey, bounty: B.address, payee, commitment: c })], [prover]);
  const e = await effects(sig);
  check(`Submit to ${B.name.split(' ')[0]}: index ${index} logged`, M.submitIndices(e.tx.meta.logMessages)[0] === index);
  return { B, index, payee, archive };
}
const subs = [await submit(B3, A.p2, A.y4.publicKey, ARC.honestToy), await submit(B1, A.p1, A.y1.publicKey, ARC.sorry),
  await submit(B1, A.p2, A.y2.publicKey, ARC.honestToy), await submit(B2, A.p3, ataY3, ARC.honestCounter)];
// a wallet that is not on the allow-list commits an honest proof to B1 too (index 2), naming a listed wallet as payee
const out = await submit(B1, A.outsider, A.p1.publicKey, ARC.honestToy);
{
  const bad = await postGz(`/api/submissions/${B1.address}/0/archive`, ARC.honestToy);
  check('an archive that is not the committed one is refused at upload', bad.status === 400, JSON.stringify(bad.json));
}
for (const s of subs) {
  const r = await until('the backend to see the Submit', async () => { const x = await postGz(`/api/submissions/${s.B.address}/${s.index}/archive`, s.archive); return x.status === 404 ? null : x; }, 120);
  check(`reveal ${s.B.name.split(' ')[0]} #${s.index}: receipt signed by the backend's key`, r.status === 200 && verifyReceipt(r.json, C.receipt_key) && r.json.receipt.archive_sha256 === sha256(s.archive).toString('hex'), JSON.stringify(r.json));
}

if (C.checking === 'allow-list') {
  const r = await until('the backend to see the outsider\'s Submit', async () => { const x = await postGz(`/api/submissions/${B1.address}/${out.index}/archive`, out.archive); return x.status === 404 ? null : x; }, 120);
  const s = (await get(`/api/bounties/${B1.address}`)).submission_list[out.index];
  check('a proof committed by a wallet that is not on the allow-list: stored with a receipt, shown as waiting', r.status === 200 && verifyReceipt(r.json, C.receipt_key) && /waiting for the checker/.test(r.json.waiting ?? '') && s.status === 'waiting', JSON.stringify(r.json));
}

// B3: the checker awards it; the admin vetoes inside the window
log('waiting for the checker (B3 first)');
const a3 = await until('the Award of B3', async () => { const d = await bounty(B3.address); return d?.state === M.AWARDED && d; });
check('B3 awarded to the committed payee, index 0, with a published verdict hash', a3.winner === A.y4.publicKey && a3.awardIndex === 0);
await send('Veto B3', [M.veto({ market, admin: admin.publicKey, config, bounty: B3.address })], [admin]);
const v3 = await bounty(B3.address);
check('Veto B3 inside the window: OPEN again, award fields cleared', v3.state === M.OPEN && v3.winner === null && v3.awardTime === 0 && v3.commitment === null);

// verdicts, awards and releases of B1 and B2
const verdict = async (B, i) => until(`the verdict of ${B.name.split(' ')[0]} #${i}`, async () => { const s = (await get(`/api/bounties/${B.address}`)).submission_list?.[i]; return s?.verdict && s; });
const r10 = await verdict(B1, 0), r11 = await verdict(B1, 1), r20 = await verdict(B2, 0);
check(`B1 #0 (sorry) rejected: ${r10.verdict.reason}`, r10.verdict.result === 'rejected');
check('B1 #1 (honest toy proof) accepted', ['accepted', 'awarded', 'paid'].includes(r11.status) && r11.verdict.result === 'accepted');
check('B2 #0 (the counter refinement proof) accepted', ['accepted', 'awarded', 'paid'].includes(r20.status) && r20.verdict.result === 'accepted');
async function released(B, payeeOf) {
  const a = await until(`the Award of ${B.name}`, async () => { const d = await bounty(B.address); return (!d || d.state === M.AWARDED) && (d ?? true); });
  if (a !== true) check(`${B.name.split(' ')[0]} awarded to the lowest accepted index's payee`, a.winner === payeeOf);
  await until(`the release of ${B.name} (backend crank)`, async () => !(await acct(B.address)));
  return effects(await lastTx(B.address, market, 6));
}
{
  const e = await released(B1, A.y2.publicKey), pre = e.pre(B1.address), a = pre - RENT, fee = a / 20n;
  check(`Release B1: escrow ${a} (reward + top-up) = ${REWARD + REWARD / 10n}`, a === REWARD + REWARD / 10n);
  check(`Release B1: winner +${a - fee}, fee vault +${fee} (5%, rounded down), sponsor +${RENT} (rent), bounty closed`, e.sol(A.y2.publicKey) === a - fee && e.sol(tconfig) === fee && e.sol(A.sponsor.publicKey) === RENT && e.sol(B1.address) === -pre);
  check('Release B1 sent by the backend\'s crank, after the veto window', e.tx.transaction.message.accountKeys[0] === pub('cranker') && e.tx.blockTime >= (await get(`/api/bounties/${B1.address}`)).award_time + cfg.delay);
}
{
  const e = await released(B2, ataY3), vaultRent = e.pre(B2.vault);
  check(`Release B2: the payee's $LEAN account +${LEAN_REWARD}, the vault emptied, no fee`, e.tok(ataY3) === LEAN_REWARD && e.tok(B2.vault) === -LEAN_REWARD && e.sol(tconfig) === 0n);
  check(`Release B2: the vault closed, the sponsor gets the bounty's and the vault's rent (${RENT} + ${vaultRent})`, !(await acct(B2.vault)) && e.sol(A.sponsorL.publicKey) === RENT + vaultRent);
}

// buyback (backend crank, buyback authority): fee SOL → $LEAN through the Lean AMM pool
log('waiting for the buyback');
const t1 = await until('a buyback', async () => { const t = M.decodeTreasury(await data(tconfig)); return t.lastBuyback && t; });
const leanAcct = tcfg.leanAcct;
let bought;
{
  const e = await effects(await lastTx(tconfig, treasury, 2)), pool = await data(pub('pool'));
  const amount = -e.sol(tconfig), vA = M.b58encode(pool.subarray(80, 112)), vB = M.b58encode(pool.subarray(112, 144)), fee = BigInt(pool.readUInt16LE(12));
  const resA = e.preTok(vA), resB = e.preTok(vB), inAfter = amount * (10000n - fee) / 10000n, out = inAfter * resB / (resA + inAfter);
  bought = e.tok(leanAcct);
  check(`Buyback: ${amount} lamports out of the fee vault (≤ max_in ${t1.maxIn}), signed by the buyback authority`, amount > 0n && amount <= t1.maxIn && e.tx.transaction.message.accountKeys[0] === pub('buyback'));
  check(`Buyback: the treasury's $LEAN +${bought}, exactly the AMM's quote on the reserves before (${resA} / ${resB})`, bought === out && e.tok(vA) === amount && e.tok(vB) === -out, `out ${out}`);
  const api = await get('/api/treasury');
  check('the backend lists the buyback', api.buybacks.some((b) => b.received === String(bought)));
}

// a treasury bounty: posted by the treasury authority with refunds to the treasury, funded from it, then cancelled
{
  const B4 = await post('B4 ($LEAN, toy; treasury bounty)', { sp: tadmin, kind: M.LEAN, reward: bought, expiry: (await chainNow()) + 7200, statement: 'toy', refundTo: leanAcct, fund: false });
  const auth = M.treasuryAuth(tconfig, treasury)[0];
  let e = await effects(await send('Fund B4', [M.fund({ treasury, admin: tadmin.publicKey, tconfig, auth, leanAcct, bounty: B4.address, vault: B4.vault, leanMint: mint, amount: bought })], [tadmin]));
  check(`Fund B4: ${bought} $LEAN from the treasury into the bounty's vault`, e.tok(leanAcct) === -bought && e.tok(B4.vault) === bought);
  e = await effects(await send('Cancel B4', [M.refund(market, B4.address, await bounty(B4.address), mint, true)], [tadmin]));
  const vaultRent = e.pre(B4.vault);
  check('Cancel B4: the $LEAN goes back to the treasury, the vault is closed, both rents to the treasury authority', e.tok(leanAcct) === bought && !(await acct(B4.vault)) && !(await acct(B4.address)) && e.sol(tadmin.publicKey) === RENT + vaultRent);
}

// B3: vetoed, so OPEN; refund by anyone once expiry + grace has passed
{
  const d = await bounty(B3.address);
  log(`waiting for B3's expiry + grace (${d.expiry + d.grace - await chainNow()} s)`);
  await until('expiry + grace of B3', async () => (await chainNow()) >= d.expiry + d.grace + 2, 3600);
  const e = await effects(await send('Refund B3', [M.refund(market, B3.address, d, mint, false)]));
  check(`Refund B3 after expiry + grace, by anyone: the sponsor gets ${B3.reward} + ${RENT}, no fee`, e.sol(A.sponsor.publicKey) === B3.reward + RENT && e.sol(tconfig) === 0n && !(await acct(B3.address)));
}

// the data-only path (DESIGN.md §3.12), when the run has a program for it (DATA_PROGRAM: the corpus's small build,
// deployed by scripts/e2e.sh local, with the stand-in standard demo-sem-v0 in force): a statement that is a
// descriptor, a bounty for it, and exports from wallets that are NOT on the allow-list: a sorry and an honest proof.
if (E.DATA_PROGRAM) {
  log('the data-only path: a standard-slot statement of a deployed program, proofs uploaded as exports');
  const Std = await import('../web/src/standard.js'), { readProgram } = await import('../server/programdata.mjs');
  const prog = E.DATA_PROGRAM, postJson = async (p, body) => { const r = await fetch(API + p, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body) }); return { status: r.status, json: await r.json().catch(() => null) }; };
  const listed = await postJson('/api/programs', { address: prog, cluster: 'devnet' });
  check('the program is listed in the directory', listed.status === 200, JSON.stringify(listed.json));
  const onChain = await readProgram((m, a) => rpc.call(m, a), prog, { keep: true });
  const dirMeta = (await get('/api/programs')).standard, stdId = Object.keys(dirMeta.data)[0], env = C.environments.find((e) => e.data);
  check('the backend has a standard and an environment for statements without a package', !!stdId && !!env && C.data_checking === 'open', JSON.stringify(C.data_checking));
  const d = Std.descriptor({ standard: stdId, trusted: dirMeta.data[stdId].trusted, slot: Object.keys(dirMeta.data[stdId].slots)[0], cluster: 'devnet', program: prog, code_sha256: onChain.code.sha256, code_length: onChain.code.length, adapter: 'any', env: env.name });
  const st = await postJson('/api/standard-statements', d), hash = Std.descriptorHash(d);
  check('the statement is taken without a package and without a signature; its hash is the descriptor\'s', st.status === 200 && st.json.statement_hash === hash && st.json.post.env_hash === env.env_hash, JSON.stringify(st.json));
  const pf = await until('the preflight of the standard-slot statement', async () => { const x = await get(`/api/statements/${hash}`); return x.preflight && x; });
  const prec = JSON.parse(pf.preflight.record);
  check(`its preflight: ok, the checker read the program's code itself and decoded it (${prec.reason || prec.flags.join(' ')})`, prec.result === 'ok' && prec.standard === stdId && prec.level === 'bytecode' && prec.chain_match === 'match' && prec.build_hash === d.code_sha256
    && checkRecord(pf.preflight.record, pf.preflight.signature, pub('checker')).signed);
  // the bounty: the unchanged market program, the four values of the descriptor
  const b = actor(), reward = REWARD / 10n, expiry = (await chainNow()) + 7200;
  await send('Post BD (SOL, a standard slot of the deployed bytes)', [M.createAccount({ from: A.sponsor.publicKey, to: b.publicKey, space: 448, owner: market }),
    M.post({ market, sponsor: A.sponsor.publicKey, bounty: b.publicKey, config, kind: M.SOL, expiry, programId: prog, buildHash: d.code_sha256, statementHash: hash, envHash: env.env_hash }),
    M.transfer({ from: A.sponsor.publicKey, to: b.publicKey, lamports: reward })], [A.sponsor, b]);
  const BD = { name: 'BD (a standard slot, data-only)', address: b.publicKey, kind: M.SOL, reward };
  // two wallets nobody invited
  const o1 = actor(), o2 = actor(), y = actor();
  await send('fund the two provers', [M.transfer({ from: payer.publicKey, to: o1.publicKey, lamports: 1_000_000n }), M.transfer({ from: payer.publicKey, to: o2.publicKey, lamports: 1_000_000n })]);
  const fx = (n) => readFileSync(join(repo, 'checker/test/fixtures', `${n}.ndjson.gz`));
  const s0 = await submit(BD, o1, o1.publicKey, fx('case-Sorry')), s1 = await submit(BD, o2, y.publicKey, fx('demo-proof'));
  for (const x of [s0, s1]) {
    const r = await until('the backend to see the Submit', async () => { const u = await postGz(`/api/submissions/${BD.address}/${x.index}/archive`, x.archive); return u.status === 404 ? null : u; }, 120);
    check(`export #${x.index} from a wallet that is not on the allow-list: taken with a receipt, not waiting`, r.status === 200 && verifyReceipt(r.json, C.receipt_key) && !r.json.waiting, JSON.stringify(r.json));
  }
  const v0 = await verdict(BD, 0), v1 = await verdict(BD, 1);
  check(`BD #0 (sorry, as an export) rejected by the binding program: ${v0.verdict.reason}`, v0.verdict.result === 'rejected' && /sorryAx/.test(v0.verdict.reason));
  check('BD #1 (the honest export) accepted: the slot, the adapter\'s hash and its rendering in the record', v1.verdict.result === 'accepted' && v1.verdict.slot === d.slot && /^[0-9a-f]{64}$/.test(v1.verdict.adapter) && /^[0-9a-f]{64}$/.test(v1.verdict.adapter_text_sha256));
  const text = await (await fetch(`${API}/api/adapters/${v1.verdict.adapter_text_sha256}`)).text();
  check('the adapter is served as the binding program rendered it', /Demo\.adapter/.test(text));
  const aw = await until('the Award of BD', async () => { const x = await bounty(BD.address); return (!x || x.state === M.AWARDED) && (x ?? true); });
  if (aw !== true) check('BD awarded to the honest export\'s payee (index 1, after index 0 was refused)', aw.winner === y.publicKey && aw.awardIndex === 1);
  const row = (await get(`/api/programs/${prog}?cluster=devnet`)).program, prop = row.properties.find((x) => x.statement_hash === hash);
  // (the stand-in standard is not the first entry of its file, so the directory shows the property under its
  // standard's name without a slot; with the standard in force the same record fills the slot: server/test/data.mjs)
  check('the directory shows the property on the program\'s row: of the bytes on chain, build match, from an export', prop?.subject === 'bytecode' && prop.build === 'match' && prop.data === true
    && (prop.slot ? prop.adapter === v1.verdict.adapter : prop.superseded?.standard === stdId), JSON.stringify(prop));
  await released(BD, y.publicKey);
}

// the backend's view, and the record chain
await sleep(8000);
if (C.checking === 'allow-list') {
  const s = (await get(`/api/bounties/${B1.address}`)).submission_list[out.index];
  check('the outsider\'s proof was never built: no verdict, still waiting', s.verdict === null && s.status === 'waiting', JSON.stringify(s));
}
const views = await Promise.all([B1, B2, B3, B5].map((B) => get(`/api/bounties/${B.address}`)));
check('the backend shows B1 and B2 released, B3 refunded, B5 cancelled', views.map((v) => v.closed?.how).join() === 'released,released,refunded,cancelled', views.map((v) => v.closed?.how).join());
const recs = (await get('/api/verdicts?after=' + '0'.repeat(64) + '&limit=500')).records;
check(`the published records (${recs.length}) are all signed by the checker and chained`, recs.every((r, i) => checkRecord(r.record, r.signature, pub('checker')).signed && (i === 0 || JSON.parse(r.record).prev === recs[i - 1].hash)));

// the actors' SOL back to the payer
for (const k of Object.values(A)) { const l = await lamports(k.publicKey); if (l > 0n) await send('sweep', [M.transfer({ from: k.publicKey, to: payer.publicKey, lamports: l })], [k]); }
log(`${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
