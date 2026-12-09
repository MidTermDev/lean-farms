#!/usr/bin/env node
// The reference farm's seven source-level statements through the public path (DESIGN.md §9.10), as anyone would:
// upload each statement package (signed by the sponsor's wallet), wait for the checker's preflight, post a small
// SOL bounty that names the farm program and the pinned build, commit the proof from the prover's wallet, reveal
// the archive, and wait for the checker's verdict. Nothing here talks to the checker: only the public API and the
// chain. It can be run again: what is done is kept in DIR/state.json.
//   node scripts/farm-packages.mjs DIR && node scripts/farm-bounties.mjs DIR
// API, RPC, KEYS (default ~/.config/lean-proof-market/devnet: seed-sponsor.json, seed-prover.json), REWARD (lamports
// of each bounty, default 0.01 SOL), PROGRAM (the program the bounties name; default devnet.json's lean_farms), SLOTS (default P1 … P7). Devnet only.
import { readFileSync, writeFileSync, existsSync, readdirSync, statSync } from 'node:fs';
import { randomBytes } from 'node:crypto';
import { homedir } from 'node:os';
import { join } from 'node:path';
import * as M from '../web/src/market.js';
import { rpcClient, buildTransaction, signer, sha256 } from '../server/chain.mjs';
import { tar } from '../server/test/tar.mjs';

const E = process.env, dir = process.argv[2];
if (!dir) { console.error('usage: node scripts/farm-bounties.mjs DIR (as scripts/farm-packages.mjs wrote it)'); process.exit(2); }
const dev = JSON.parse(readFileSync(new URL('../devnet.json', import.meta.url), 'utf8'));
if (dev.cluster !== 'devnet') throw new Error('devnet only');
const API = E.API || 'https://lpm-api-production.up.railway.app', rpc = rpcClient(E.RPC || dev.rpc);
const keys = E.KEYS || `${homedir()}/.config/lean-proof-market/devnet`;
const sponsor = signer(join(keys, 'seed-sponsor.json')), prover = signer(join(keys, 'seed-prover.json'));
const market = dev.programs.market, config = dev.market_config;
// the program the statements are about: PROGRAM, or the devnet farm program; it may be on mainnet (the packages'
// bounty.json says which cluster): the bounties are devnet's either way, and nothing is ever sent to mainnet
const program = E.PROGRAM || dev.programs.lean_farms;
const REWARD = BigInt(E.REWARD || 10_000_000), slots = (E.SLOTS || 'P1,P2,P3,P4,P5,P6,P7').split(',');
const stateFile = join(dir, 'state.json'), state = existsSync(stateFile) ? JSON.parse(readFileSync(stateFile, 'utf8')) : {};
const save = () => writeFileSync(stateFile, JSON.stringify(state, null, 1) + '\n');
const sleep = (ms) => new Promise((ok) => setTimeout(ok, ms));
const t0 = Date.now(), log = (...a) => console.log(`[${((Date.now() - t0) / 1000).toFixed(0).padStart(5)} s]`, ...a);
const get = async (p) => (await fetch(API + p, { signal: AbortSignal.timeout(30000) })).json();
const postGz = async (p, body, headers = {}) => { const r = await fetch(API + p, { method: 'POST', headers: { 'content-type': 'application/gzip', ...headers }, body, signal: AbortSignal.timeout(120000) }); return { status: r.status, json: await r.json().catch(() => ({})) }; };
const walk = (d, rel = '') => readdirSync(join(d, rel)).sort().flatMap((n) => (statSync(join(d, rel, n)).isDirectory() ? walk(d, join(rel, n)) : [join(rel, n)]));
const tarOf = (d) => tar(walk(d).map((p) => ({ path: p, data: readFileSync(join(d, p)) })));
async function send(what, ixs, payer, signers = []) {
  const { value } = await rpc.call('getLatestBlockhash', [{ commitment: 'confirmed' }]);
  const tx = buildTransaction(ixs, payer.publicKey, value.blockhash, [payer, ...signers]);
  const sig = await rpc.call('sendTransaction', [tx.bytes.toString('base64'), { encoding: 'base64', preflightCommitment: 'confirmed', maxRetries: 5 }]);
  for (let i = 0; i < 90; i++) {
    const st = (await rpc.call('getSignatureStatuses', [[sig]])).value[0];
    if (st?.err) throw new Error(`${what}: ${JSON.stringify(st.err)} (${sig})`);
    if (st && st.confirmationStatus !== 'processed') { log(`${what}: ${sig}`); return sig; }
    await sleep(1500);
  }
  throw new Error(`${what}: not confirmed (${sig})`);
}
async function until(what, f, seconds) {
  for (let i = 0; i < seconds / 5; i++) { const v = await f(); if (v) return v; await sleep(5000); }
  throw new Error(`timed out waiting for ${what}`);
}

const C = await get('/api/config');
if (C.market_program !== market || C.config !== config) throw new Error('the backend is not this deployment\'s');
const envHash = C.environments[0].env_hash;
log(`sponsor ${sponsor.publicKey}, prover ${prover.publicKey}, program ${program}, reward ${REWARD} lamports a slot`);

for (const slot of slots) {
  const s = (state[slot] ??= {});
  // 1. the statement package, uploaded and signed by the sponsor; the checker's preflight
  const gz = tarOf(join(dir, slot));
  if (!s.statement_hash) {
    const files = walk(join(dir, slot)).map((p) => ({ path: p, data: readFileSync(join(dir, slot, p)) }));
    const lines = files.map((f) => [Buffer.from(f.path), `${sha256(f.data).toString('hex')}  ${f.path}\n`]).sort((a, b) => Buffer.compare(a[0], b[0]));
    const hash = sha256(Buffer.from(lines.map((l) => l[1]).join(''))).toString('hex');
    const r = await postGz('/api/statements', gz, { 'x-wallet': sponsor.publicKey, 'x-signature': M.b58encode(sponsor.sign(M.uploadMessage(C.cluster, hash))) });
    if (r.status !== 200 || r.json.statement_hash !== hash) throw new Error(`${slot}: upload refused: ${JSON.stringify(r.json)}`);
    s.statement_hash = hash; save();
    log(`${slot}: statement ${hash} uploaded${r.json.waiting ? ` (${r.json.waiting})` : ''}`);
  }
  const st = await until(`the preflight of ${slot}`, async () => { const x = await get(`/api/statements/${s.statement_hash}`); return x.preflight && x; }, 3600);
  const pf = JSON.parse(st.preflight.record);
  log(`${slot}: preflight ${pf.result}${pf.reason ? ` (${pf.reason})` : ''}; flags ${JSON.stringify(pf.flags)}; standard ${pf.standard ?? 'none'} ${pf.slot ?? ''} level ${pf.level ?? '-'}; chain ${pf.chain_match}; adapter ${String(pf.adapter).slice(0, 16)}`);
  if (pf.result !== 'ok') throw new Error(`${slot}: the preflight refused the statement`);
  // 2. the bounty: SOL, names the farm program and the pinned build
  if (!s.bounty) {
    const b = signer(randomBytes(32)), now = await rpc.call('getBlockTime', [await rpc.call('getSlot', [{ commitment: 'confirmed' }])]);
    await send(`${slot}: Post`, [M.createAccount({ from: sponsor.publicKey, to: b.publicKey, space: M.BOUNTY_SIZE, owner: market }),
      M.post({ market, sponsor: sponsor.publicKey, bounty: b.publicKey, config, kind: M.SOL, expiry: now + 7 * 86400, programId: program, buildHash: st.build_hash, statementHash: s.statement_hash, envHash,
        refundTo: null, vault: null, vaultAuth: null, bump: 0 }),
      M.transfer({ from: sponsor.publicKey, to: b.publicKey, lamports: REWARD })], sponsor, [b]);
    s.bounty = b.publicKey; save();
  }
  // 3. the proof: committed by the prover, then revealed
  const arc = tarOf(join(dir, `${slot}-solution`));
  if (s.index == null) {
    const d = M.decodeBounty(Buffer.from((await rpc.call('getAccountInfo', [s.bounty, { encoding: 'base64', commitment: 'confirmed' }])).value.data[0], 'base64'), s.bounty);
    await send(`${slot}: Submit`, [M.submit({ market, prover: prover.publicKey, bounty: s.bounty, payee: prover.publicKey, commitment: M.commitment(s.bounty, prover.publicKey, sha256(arc)) })], prover);
    s.index = d.submissions; save();
  }
  if (!s.revealed) {
    const r = await until(`the backend to see ${slot}'s Submit`, async () => { const x = await postGz(`/api/submissions/${s.bounty}/${s.index}/archive`, arc); return x.status === 404 ? null : x; }, 240);
    if (r.status !== 200) throw new Error(`${slot}: reveal refused: ${JSON.stringify(r.json)}`);
    s.revealed = true; save();
    log(`${slot}: archive revealed (${arc.length} bytes)${r.json.waiting ? ` (${r.json.waiting})` : ''}`);
  }
}
// 4. the checker's verdicts
for (const slot of slots) {
  const s = state[slot];
  const v = await until(`the verdict of ${slot}`, async () => { const x = (await get(`/api/bounties/${s.bounty}`)).submission_list?.[s.index]; return x?.verdict && x; }, 7200);
  s.verdict = v.verdict.result; s.record = v.verdict.hash; save();
  log(`${slot}: ${v.verdict.result}${v.verdict.reason ? ` (${v.verdict.reason})` : ''}; record ${v.verdict.hash}; bounty ${s.bounty}`);
}
