#!/usr/bin/env node
// The end-to-end scenario (DESIGN.md §7.5), against a cluster set up as scripts/devnet-setup.mjs does, with the
// backend and the checker running (scripts/e2e.sh starts them): statements from the checker's corpus (toy and the
// kit's counter, a bytecode statement), SOL and $LEAN bounties, an honest and a malicious proof, commit then reveal,
// the checker's verdicts and Awards, a Veto, Release after the window with the 5% fee, the buyback, a treasury
// bounty funded and cancelled, an expiry refund and a cancel; and the open vaults of DESIGN.md §10: contributions
// from two other wallets (one twice) with their receipts, a payout that includes them, the crank closing the
// receipts of a paid bounty, exact refunds of every receipt after expiry + grace sent by the crank, a canonical
// vault, and a first submission from a wallet the checker does not build for, refused by a signed record so that
// the proof after it is paid (§10.4). Every balance is checked to the lamport and base unit,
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
const rpc0 = rpcClient(E.RPC ?? 'https://api.devnet.solana.com'), API = E.API ?? 'http://127.0.0.1:18080';
// a public node's rate limit is waited out (the client's own few tries are not always enough there)
const rpc = { call: async (method, params) => { for (let i = 0; ; i++) { try { return await rpc0.call(method, params); } catch (e) { if (!e.retry || i >= 15) throw e; await new Promise((r) => setTimeout(r, 4000 * (i + 1))); } } } };
const key = (n) => signer(join(E.KEYS, `${n}.json`)), pub = (n) => key(n).publicKey;
const payer = signer(E.DEPLOYER), REWARD = BigInt(E.REWARD ?? 1_000_000_000), LEAN_REWARD = 1_000_000_000n; // 1,000 $LEAN
const market = pub('market'), treasury = pub('treasury'), config = pub('market-config'), tconfig = pub('treasury-config');
const mint = pub('mint'), RENT = M.rent(M.BOUNTY_SIZE), RRENT = M.rent(M.RECEIPT_SIZE);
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
/** The transactions of an address whose top-level instructions include `program` with tag `tag`, newest first. */
async function txsOf(addr, program, tag) {
  const out = [];
  for (const s of await rpc.call('getSignaturesForAddress', [addr, { limit: 40, commitment: 'confirmed' }])) {
    if (s.err) continue;
    const tx = await rpc.call('getTransaction', [s.signature, { encoding: 'json', commitment: 'confirmed', maxSupportedTransactionVersion: 0 }]);
    const k = tx?.transaction.message.accountKeys;
    if (tx && tx.transaction.message.instructions.some((i) => k[i.programIdIndex] === program && M.b58decode(i.data)[0] === tag)) out.push(s.signature);
  }
  return out;
}
const lastTx = async (addr, program, tag) => (await txsOf(addr, program, tag))[0] ?? null;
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
const seeds = Object.fromEntries(['sponsor', 'sponsorL', 'p1', 'p2', 'p3', 'y1', 'y2', 'y3', 'y4', 'y5', 'y6', 'outsider', 'c1', 'c2'].map((n) => [n, randomBytes(32)]));
const A = Object.fromEntries(Object.entries(seeds).map(([n, s]) => [n, signer(s)]));
// the wallets the checker builds for: the sponsors and the provers, not the outsider
if (E.ALLOW_FILE) writeFileSync(E.ALLOW_FILE, [A.sponsor, A.sponsorL, A.p1, A.p2, A.p3].map((k) => k.publicKey).join('\n') + '\n');
// the actors' keys, so that a run that stops half way can be swept back (ACTORS: a file, mode 600)
if (E.ACTORS) writeFileSync(E.ACTORS, JSON.stringify(Object.fromEntries(Object.entries(seeds).map(([n, s]) => [n, [...s]]))), { mode: 0o600 });
const tadmin = key('treasury-admin'), admin = key('admin');
log('funding the actors and the service keys');
await send('fund', [M.transfer({ from: payer.publicKey, to: A.sponsor.publicKey, lamports: 3n * REWARD + 50_000_000n }),
  M.transfer({ from: payer.publicKey, to: A.c1.publicKey, lamports: REWARD / 2n + 10_000_000n }),
  M.transfer({ from: payer.publicKey, to: A.c2.publicKey, lamports: REWARD / 2n + 10_000_000n }),
  M.transfer({ from: payer.publicKey, to: A.sponsorL.publicKey, lamports: 20_000_000n }),
  M.transfer({ from: payer.publicKey, to: A.p1.publicKey, lamports: REWARD / 10n + 1_000_000n }),
  M.transfer({ from: payer.publicKey, to: A.outsider.publicKey, lamports: 2_000_000n }),
  ...(await Promise.all([['cranker', 50_000_000n], ['buyback', 20_000_000n], ['checker', 50_000_000n], ['treasury-admin', 20_000_000n]]
    .map(async ([n, min]) => [pub(n), min - await lamports(pub(n))]))).filter(([, d]) => d > 0n).map(([to, d]) => M.transfer({ from: payer.publicKey, to, lamports: d }))]);
const ataL = M.ataAddress(A.sponsorL.publicKey, mint), ataY3 = M.ataAddress(A.y3.publicKey, mint), ataC1 = M.ataAddress(A.c1.publicKey, mint), LEAN_GIFT = 250_000_000n; // 250 $LEAN
await send('$LEAN for the $LEAN sponsor', [M.createAta({ payer: payer.publicKey, owner: A.sponsorL.publicKey, mint }), M.createAta({ payer: payer.publicKey, owner: A.y3.publicKey, mint }),
  M.createAta({ payer: payer.publicKey, owner: A.c1.publicKey, mint }),
  M.transferChecked({ source: M.ataAddress(admin.publicKey, mint), mint, dest: ataL, owner: admin.publicKey, amount: LEAN_REWARD, decimals: 6 }),
  M.transferChecked({ source: M.ataAddress(admin.publicKey, mint), mint, dest: ataC1, owner: admin.publicKey, amount: LEAN_GIFT, decimals: 6 })], [admin]);

log('statements: upload, then wait for the preflight records');
const S = {};
{
  const first = await postGz('/api/statements', PKG.toy); // unsigned: stored, and it waits
  // (a backend that has this package from an earlier run, signed, has its job already)
  if (C.checking === 'allow-list' && !(await get(`/api/statements/${first.json.statement_hash}`)).preflight && first.json.job === null) check('an unsigned statement upload is stored and waits (no job)', /waiting for the checker/.test(first.json.waiting ?? ''), JSON.stringify(first.json));
  else if (C.checking === 'allow-list') log('the toy statement is known to this backend already: the unsigned upload is not tried');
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

async function post(name, { sp, kind = M.SOL, reward, expiry, statement, refundOwner, fund = true }) {
  const b = actor(), lean = kind === M.LEAN, s = S[statement];
  const [vaultAuth, bump] = lean ? M.vaultAuth(b.publicKey, market) : [null, 0], vault = lean ? M.ataAddress(vaultAuth, mint) : null;
  const ixs = [M.createAccount({ from: sp.publicKey, to: b.publicKey, space: M.BOUNTY_SIZE, owner: market })];
  if (lean) ixs.push(M.createAta({ payer: sp.publicKey, owner: vaultAuth, mint }));
  ixs.push(M.post({ market, sponsor: sp.publicKey, bounty: b.publicKey, config, kind, expiry, programId: null, buildHash: s.build_hash, statementHash: s.statement_hash, envHash,
    refundOwner, vault, vaultAuth, bump }));
  if (fund) ixs.push(lean ? M.transferChecked({ source: M.ataAddress(sp.publicKey, mint), mint, dest: vault, owner: sp.publicKey, amount: reward, decimals: 6 }) : M.transfer({ from: sp.publicKey, to: b.publicKey, lamports: reward }));
  await send(`Post ${name}`, ixs, [sp, b]);
  const d = await bounty(b.publicKey);
  check(`Post ${name}: OPEN, ${lean ? '$LEAN' : 'SOL'}, base = rent, terms copied from the config, the four hashes`, d.state === M.OPEN && d.kind === kind && d.base === RENT && d.sponsor === sp.publicKey
    && d.grace === cfg.grace && d.delay === cfg.delay && d.expiry === expiry && d.statementHash === s.statement_hash && d.envHash === envHash && eq(d.buildHash, s.build_hash) && d.feeVault === (lean ? null : tconfig));
  const held = lean ? await tokens(vault) : (await lamports(b.publicKey)) - RENT;
  check(`Post ${name}: the escrow holds the reward`, held === (fund ? reward : 0n), `${held}`);
  return { name, address: b.publicKey, sp, kind, vault, vaultAuth, reward };
}
// B3 must take its contributions and its Submit before it expires: a minute on a local validator, seven on a public cluster
const B3_LIFE = Number(E.B3_LIFE ?? (/127\.0\.0\.1|localhost/.test(E.RPC ?? '') ? 60 : 420));
const now = await chainNow();
const B3 = await post('B3 (SOL, toy; to be vetoed, then refunded at expiry)', { sp: A.sponsor, reward: REWARD / 2n, expiry: now + B3_LIFE, statement: 'toy' });
const B1 = await post('B1 (SOL, toy)', { sp: A.sponsor, reward: REWARD, expiry: now + 7200, statement: 'toy' });
const B2 = await post('B2 ($LEAN, counter: bytecode)', { sp: A.sponsorL, kind: M.LEAN, reward: LEAN_REWARD, expiry: now + 7200, statement: 'counter' });
const B5 = await post('B5 (SOL, toy; cancelled)', { sp: A.sponsor, reward: REWARD / 4n, expiry: now + 7200, statement: 'toy' });

// cancel: the sponsor signs, no submission yet
{
  const sig = await send('Cancel B5', [M.refund(market, B5.address, await bounty(B5.address), mint, true)], [A.sponsor]);
  const e = await effects(sig);
  check('Cancel B5 (no submissions): the sponsor gets the reward and the rent back, exactly; the bounty is gone', e.sol(A.sponsor.publicKey) === RENT + B5.reward && e.sol(B5.address) === -(RENT + B5.reward) && !(await acct(B5.address)));
}
// a plain transfer into B1 by a third party: it has no receipt, it is the sponsor's part
await send('top-up B1', [M.transfer({ from: A.p1.publicKey, to: B1.address, lamports: REWARD / 10n })], [A.p1]);

// open vaults: two other wallets fund B1 and B3 (one of them B1 twice, into the same receipt), and B2 in $LEAN
const receipts = {};
async function contribute(B, who, amount) {
  const b = await bounty(B.address), id = `${B.address}:${who.publicKey}`, r = receipts[id] ?? actor();
  const { pre, ix } = M.contribute({ market, bounty: B.address, b, contributor: who.publicKey, receipt: r.publicKey, existing: !!receipts[id], amount, mint });
  const e = await effects(await send(`Contribute to ${B.name.split(' ')[0]}`, [...pre, ix], receipts[id] ? [who] : [who, r]));
  const first = !receipts[id];
  receipts[id] = r;
  const rc = M.decodeReceipt(await data(r.publicKey), r.publicKey), after = await bounty(B.address);
  const moved = B.kind === M.LEAN ? e.tok(B.vault) === amount && e.tok(M.ataAddress(who.publicKey, mint)) === -amount && e.sol(who.publicKey) === (first ? -RRENT : 0n)
    : e.sol(B.address) === amount && e.sol(who.publicKey) === -(amount + (first ? RRENT : 0n));
  check(`Contribute to ${B.name.split(' ')[0]} (${first ? 'a new receipt' : 'the same receipt again'}): ${amount} into the escrow, the receipt holds ${rc.amount}, the bounty counts ${after.receipts} receipt(s) and ${after.contributed} contributed`,
    moved && rc.bounty === B.address && rc.contributor === who.publicKey && after.receipts === b.receipts + (first ? 1 : 0) && after.contributed === b.contributed + amount && rc.amount >= amount, JSON.stringify({ moved, rc: String(rc.amount) }));
  B.contributed = (B.contributed ?? 0n) + amount;
  return r.publicKey;
}
const G = REWARD / 10n;
const r1a = await contribute(B1, A.c1, 2n * G);
await contribute(B1, A.c1, G);
const r1b = await contribute(B1, A.c2, G);
const r3a = await contribute(B3, A.c1, G), r3b = await contribute(B3, A.c2, 2n * G);
const r2a = await contribute(B2, A.c1, LEAN_GIFT);
{
  let err = '';
  try { await send('Cancel B1', [M.refund(market, B1.address, await bounty(B1.address), mint, true)], [A.sponsor]); } catch (e) { err = String(e.message); }
  check('a sponsor cannot cancel a bounty that others have funded (HasContributors)', /"Custom":21|: 0x15\b/.test(err), err);
  err = '';
  try { await send('early refund', [M.refundContribution({ market, bounty: B1.address, b: await bounty(B1.address), r: { address: r1a, contributor: A.c1.publicKey }, mint }).ix]); } catch (e) { err = String(e.message); }
  check('a contribution cannot be taken back while the bounty is open and not expired (TooEarly)', /"Custom":4\b|: 0x4\b/.test(err), err);
  const v = await until('the backend to show B1\'s receipts', async () => { const x = await get(`/api/bounties/${B1.address}`); return x.receipts === 2 && x; }, 120);
  check('the backend shows B1\'s vault: two receipts, their total, the sponsor\'s part', eq(v.contributed, 4n * G) && eq(v.sponsor_part, REWARD + G), JSON.stringify({ c: v.contributed, s: v.sponsor_part }));
}

// a canonical vault: the toy statement's own address under this config; opened here unless it is open already
// (an earlier run that stopped half way), funded by another wallet, proven and paid like any bounty
const B6 = await (async () => {
  const s = S.toy, args = { market, config, kind: M.SOL, programId: null, buildHash: s.build_hash, statementHash: s.statement_hash, envHash };
  const { address } = M.canonicalBounty(args);
  let d = await bounty(address);
  if (!d || d.state !== M.OPEN) {
    if (d) await until('the earlier canonical vault to be closed by the crank', async () => !(await acct(address)), 3600);
    const built = M.postCanonical({ ...args, sponsor: A.sponsor.publicKey });
    const sig = await send('Post B6 (canonical)', [...built.ixs, M.transfer({ from: A.sponsor.publicKey, to: address, lamports: G })], [A.sponsor]);
    d = await bounty(address);
    const t = (await effects(sig)).tx.blockTime;
    check('Post B6: the canonical vault of the toy statement is opened at the address derived from the config, the kind and the four hashes; its expiry is the Post\'s time + the config\'s term (the poster has no say)',
      built.bounty === address && d.state === M.OPEN && M.isCanonical(market, address, d) && Math.abs(d.expiry - (t + cfg.term)) <= 1 && d.sponsor === A.sponsor.publicKey && d.base === RENT, `${d.expiry} ${t} ${cfg.term}`);
    let err = '';
    try { await send('Post B6 again', M.postCanonical({ ...args, sponsor: A.c2.publicKey }).ixs, [A.c2]); } catch (e) { err = String(e.message); }
    check('a second canonical vault for the same statement is refused while the first is there', err !== '', err);
  } else log('B6: the canonical vault is open already; funding it');
  return { name: 'B6 (SOL, toy; canonical)', address, sp: { publicKey: d.sponsor }, kind: M.SOL, vault: null, reward: G };
})();
const r6 = await contribute(B6, A.c2, G);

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
  await submit(B1, A.p2, A.y2.publicKey, ARC.honestToy), await submit(B2, A.p3, A.y3.publicKey, ARC.honestCounter), await submit(B6, A.p2, A.y5.publicKey, ARC.honestToy)];
// the stalling case (§10.4): on B7 the first submission is from a wallet the checker does not build for, the second an honest proof
const B7 = await post('B7 (SOL, toy; a first submission the checker will not judge)', { sp: A.sponsor, reward: REWARD / 4n, expiry: now + 7200, statement: 'toy' });
const out7 = C.checking === 'allow-list' ? await submit(B7, A.outsider, A.outsider.publicKey, ARC.honestToy) : null;
subs.push(await submit(B7, A.p2, A.y6.publicKey, ARC.honestToy));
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
  await until('the backend to see the outsider\'s Submit to B7', async () => { const x = await postGz(`/api/submissions/${B7.address}/${out7.index}/archive`, out7.archive); return x.status === 404 ? null : x; }, 120);
}

// B3: the checker awards it; the admin vetoes inside the window
log('waiting for the checker (B3 first)');
const a3 = await until('the Award of B3', async () => { const d = await bounty(B3.address); return d?.state === M.AWARDED && d; });
check('B3 awarded to the committed payee, index 0, with a published verdict hash', a3.winner === A.y4.publicKey && a3.awardIndex === 0);
await send('Veto B3', [M.veto({ market, admin: admin.publicKey, config, bounty: B3.address })], [admin]);
const v3 = await bounty(B3.address);
check('Veto B3 inside the window: OPEN again, award fields cleared', v3.state === M.OPEN && v3.winner === null && v3.awardTime === 0 && v3.commitment === null);
check('B3 after the veto: its two receipts and their total are as before; the vault holds the sponsor\'s reward and both contributions', v3.receipts === 2 && v3.contributed === 3n * G && (await lamports(B3.address)) === RENT + B3.reward + 3n * G);

// verdicts, awards and releases of B1 and B2
const verdict = async (B, i) => until(`the verdict of ${B.name.split(' ')[0]} #${i}`, async () => { const s = (await get(`/api/bounties/${B.address}`)).submission_list?.[i]; return s?.verdict && s; });
const r10 = await verdict(B1, 0), r11 = await verdict(B1, 1), r20 = await verdict(B2, 0);
check(`B1 #0 (sorry) rejected: ${r10.verdict.reason}`, r10.verdict.result === 'rejected');
check('B1 #1 (honest toy proof) accepted', ['accepted', 'awarded', 'paid'].includes(r11.status) && r11.verdict.result === 'accepted');
check('B2 #0 (the counter refinement proof) accepted', ['accepted', 'awarded', 'paid'].includes(r20.status) && r20.verdict.result === 'accepted');
async function released(B, payeeOf) {
  const a = await until(`the Award of ${B.name}`, async () => { const d = await bounty(B.address); return (!d || d.state === M.AWARDED || d.state === M.PAID) && (d ?? true); });
  if (a !== true) check(`${B.name.split(' ')[0]} awarded to the lowest accepted index's payee`, a.winner === payeeOf);
  // the crank releases it, then closes its receipts and the bounty
  await until(`the release and the close of ${B.name} (backend crank)`, async () => !(await acct(B.address)));
  return effects(await lastTx(B.address, market, 6));
}
/** After a paid bounty is gone: each receipt was closed by the crank with its rent to its contributor and nothing
 * else, and the Refund that closed the bounty gave the sponsor `rents`. */
async function closedAfterPayout(B, list, rents) {
  let ok = true;
  for (const [r, who] of list) {
    const sig = await lastTx(r, market, 9), e = sig && await effects(sig);
    ok &&= !!e && e.sol(who.publicKey) === RRENT && e.sol(B.address) === 0n && !(await acct(r)) && e.tx.transaction.message.accountKeys[0] === pub('cranker');
  }
  check(`${B.name.split(' ')[0]} after the payout: the crank closed each receipt, its rent (${RRENT}) back to its contributor`, ok);
  const e = await effects(await lastTx(B.address, market, 7));
  check(`${B.name.split(' ')[0]} after the payout: the last Refund closed the bounty, ${rents} of rent to the sponsor`, e.sol(B.sp.publicKey) === rents && !(await acct(B.address)), `${e.sol(B.sp.publicKey)}`);
}
{
  const e = await released(B1, A.y2.publicKey), pre = e.pre(B1.address), a = pre - RENT, fee = a / 20n;
  check(`Release B1: escrow ${a} = the reward, the plain top-up and the three contributions (${REWARD + G + B1.contributed})`, a === REWARD + G + B1.contributed);
  check(`Release B1: winner +${a - fee}, fee vault +${fee} (5% of the whole vault, rounded down); the bounty keeps its rent until its receipts are closed`, e.sol(A.y2.publicKey) === a - fee && e.sol(tconfig) === fee && e.sol(A.sponsor.publicKey) === 0n && e.sol(B1.address) === -a);
  check('Release B1 sent by the backend\'s crank, after the veto window', e.tx.transaction.message.accountKeys[0] === pub('cranker') && e.tx.blockTime >= (await get(`/api/bounties/${B1.address}`)).award_time + cfg.delay);
  await closedAfterPayout(B1, [[r1a, A.c1], [r1b, A.c2]], RENT);
}
{
  // (the payee of a $LEAN bounty is a wallet; the crank pays into its associated $LEAN account, which exists: it makes none)
  const e = await released(B2, A.y3.publicKey), vaultRent = e.pre(B2.vault);
  check(`Release B2: the winner's $LEAN account +${LEAN_REWARD + LEAN_GIFT} (the reward and the contribution), the vault emptied, no fee`, e.tok(ataY3) === LEAN_REWARD + LEAN_GIFT && e.tok(B2.vault) === -(LEAN_REWARD + LEAN_GIFT) && e.sol(tconfig) === 0n && e.sol(A.sponsorL.publicKey) === 0n);
  await closedAfterPayout(B2, [[r2a, A.c1]], RENT + vaultRent);
  check('B2: the vault is closed with the bounty', !(await acct(B2.vault)));
}
{
  const e = await released(B6, A.y5.publicKey), a = e.pre(B6.address) - RENT, fee = a / 20n;
  check(`Release B6 (canonical): the whole vault ${a} less ${fee} to the winner`, e.sol(A.y5.publicKey) === a - fee && e.sol(tconfig) === fee && a >= 2n * G);
  await until('the canonical vault\'s account to be closed', async () => !(await acct(B6.address)), 600);
  check('B6: after the payout and the closing of its receipt the statement\'s address is free again', !(await acct(B6.address)) && !(await acct(r6)));
}
// B7: the outsider's first submission is refused by a signed record once refuse_after has passed; then the honest
// proof after it is awarded and paid
if (out7) {
  log(`waiting for the refusal of B7 #0 (refuse_after ${C.refuse_after} s after its Submit)`);
  const s = await until('the refused record of B7 #0', async () => { const x = (await get(`/api/bounties/${B7.address}`)).submission_list?.[out7.index]; return x?.status === 'refused' && x; }, 3600);
  const rec = s.verdict ?? {};
  check(`B7 #0, from a wallet the checker does not build for: refused by a signed record (${rec.reason})`, rec.result === 'refused' && rec.reason === 'not-invited', JSON.stringify(s));
  const e = await released(B7, A.y6.publicKey), a = e.pre(B7.address) - RENT;
  check('B7 #1, the honest proof after it, is awarded and paid: the refused submission did not hold the bounty', e.sol(A.y6.publicKey) === a - a / 20n && a === B7.reward);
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
  // (the backend reads the chain every few seconds: the buyback just seen there is listed by its next pass)
  let listed = false;
  for (let i = 0; i < 30 && !listed; i++) { listed = (await get('/api/treasury')).buybacks.some((b) => b.received === String(bought)); if (!listed) await sleep(2000); }
  check('the backend lists the buyback', listed);
}

// a treasury bounty: posted by the treasury authority with refunds to the treasury, funded from it, then cancelled
{
  const B4 = await post('B4 ($LEAN, toy; treasury bounty)', { sp: tadmin, kind: M.LEAN, reward: bought, expiry: (await chainNow()) + 7200, statement: 'toy', refundOwner: M.treasuryAuth(tconfig, treasury)[0], fund: false });
  const auth = M.treasuryAuth(tconfig, treasury)[0];
  let e = await effects(await send('Fund B4', [M.fund({ treasury, admin: tadmin.publicKey, tconfig, auth, leanAcct, bounty: B4.address, vault: B4.vault, leanMint: mint, amount: bought })], [tadmin]));
  check(`Fund B4: ${bought} $LEAN from the treasury into the bounty's vault`, e.tok(leanAcct) === -bought && e.tok(B4.vault) === bought);
  e = await effects(await send('Cancel B4', [M.refund(market, B4.address, await bounty(B4.address), mint, true)], [tadmin]));
  const vaultRent = e.pre(B4.vault);
  check('Cancel B4: the $LEAN goes back to the treasury, the vault is closed, both rents to the treasury authority', e.tok(leanAcct) === bought && !(await acct(B4.vault)) && !(await acct(B4.address)) && e.sol(tadmin.publicKey) === RENT + vaultRent);
}

// B3: vetoed, so OPEN; refund by anyone once expiry + grace has passed
{
  const left = v3.expiry + v3.grace - await chainNow();
  if (left > 0) log(`waiting for B3's expiry + grace (${left} s)`);
  await until('expiry + grace of B3', async () => (await chainNow()) >= v3.expiry + v3.grace + 2, 3600);
  // nobody but the crank acts: it sends the permissionless refunds of both receipts, the sponsor's part and the close
  await until('the refunds and the close of B3 (backend crank)', async () => !(await acct(B3.address)), 900);
  let ok = true, detail = '';
  for (const [r, who, amount] of [[r3a, A.c1, G], [r3b, A.c2, 2n * G]]) {
    const sig = await lastTx(r, market, 9), e = sig && await effects(sig);
    const good = !!e && e.sol(who.publicKey) === amount + RRENT && e.sol(B3.address) === -amount && !(await acct(r)) && e.tx.transaction.message.accountKeys[0] === pub('cranker');
    ok &&= good; if (!good) detail += ` ${who.publicKey}: ${e && e.sol(who.publicKey)}`;
  }
  check(`Refund of B3's receipts after expiry + grace, sent by the crank: each contributor gets exactly what it put in (${G}, ${2n * G}) and its receipt's rent`, ok, detail);
  let sponsorGot = 0n, feeGot = 0n;
  for (const sig of await txsOf(B3.address, market, 7)) { const e = await effects(sig); sponsorGot += e.sol(A.sponsor.publicKey); feeGot += e.sol(tconfig); }
  check(`Refund B3: the sponsor gets its ${B3.reward} and the rent ${RENT}, nothing of the contributions; no fee; the bounty is gone`, sponsorGot === B3.reward + RENT && feeGot === 0n && !(await acct(B3.address)), `${sponsorGot}`);
}

// the backend's view, and the record chain
await sleep(8000);
if (C.checking === 'allow-list') {
  const s = (await get(`/api/bounties/${B1.address}`)).submission_list[out.index];
  check('the outsider\'s proof on B1 was never built: it waits, or is refused by a record', (s.verdict === null && s.status === 'waiting') || (s.status === 'refused' && s.verdict?.result === 'refused'), JSON.stringify(s));
}
const views = await Promise.all([B1, B2, B3, B5, B6].map((B) => get(`/api/bounties/${B.address}`)));
check('the backend shows B1, B2 and the canonical B6 released, B3 refunded, B5 cancelled', views.map((v) => v.closed?.how).join() === 'released,released,refunded,cancelled,released', views.map((v) => v.closed?.how).join());
const recs = (await get('/api/verdicts?after=' + '0'.repeat(64) + '&limit=500')).records;
check(`the published records (${recs.length}) are all signed by the checker and chained`, recs.every((r, i) => checkRecord(r.record, r.signature, pub('checker')).signed && (i === 0 || JSON.parse(r.record).prev === recs[i - 1].hash)));

// the actors' SOL back to the payer
for (const k of Object.values(A)) { const l = await lamports(k.publicKey); if (l > 0n) await send('sweep', [M.transfer({ from: k.publicKey, to: payer.publicKey, lamports: l })], [k]); }
log(`${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
