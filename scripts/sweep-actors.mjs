#!/usr/bin/env node
// node scripts/sweep-actors.mjs ACTORS.json...   devnet only: the SOL of an end-to-end run's actors (the ACTORS file
// scripts/e2e.sh keeps for each run, WORK/actors-<time>.json) back to DEPLOYER, which pays the fees. For a run that
// stopped half way, and again later for what the crank refunds to its actors once their bounties have ended.
import { readFileSync } from 'node:fs';
import { homedir } from 'node:os';
import * as M from '../web/src/market.js';
import { rpcClient, buildTransaction, signer } from '../server/chain.mjs';

const rpc = rpcClient(process.env.RPC ?? 'https://api.devnet.solana.com');
if (!/devnet|127\.0\.0\.1|localhost/.test(process.env.RPC ?? 'devnet')) throw new Error('devnet or a local validator only');
const payer = signer(process.env.DEPLOYER ?? `${homedir()}/.config/lean-proof-market/devnet-deployer.json`);
let total = 0n;
for (const f of process.argv.slice(2)) {
  for (const [name, seed] of Object.entries(JSON.parse(readFileSync(f, 'utf8')))) {
    const k = signer(Buffer.from(seed));
    const l = BigInt((await rpc.call('getBalance', [k.publicKey, { commitment: 'confirmed' }])).value);
    if (l === 0n) continue;
    const { value } = await rpc.call('getLatestBlockhash', [{ commitment: 'confirmed' }]);
    const tx = buildTransaction([M.transfer({ from: k.publicKey, to: payer.publicKey, lamports: l })], payer.publicKey, value.blockhash, [payer, k]);
    await rpc.call('sendTransaction', [tx.bytes.toString('base64'), { encoding: 'base64', preflightCommitment: 'confirmed' }]);
    total += l;
    console.log(`${name}: ${l} lamports back`);
    await new Promise((r) => setTimeout(r, 1500));
  }
}
console.log(`swept ${total} lamports`);
