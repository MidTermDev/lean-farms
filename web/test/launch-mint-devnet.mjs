// The wizard's "Create a new token" on devnet itself: web/src/launchmint.js builds the transaction for each token
// program (Token-2022 with its own metadata; SPL Token with Metaplex's), a devnet wallet sends it, and then the page's
// own reads judge the result: readToken finds no problem (only the authority to revoke at Announce), the name reads
// back, and an Announce built by announceTx for that mint simulates without error on each venue. Nothing is
// announced. Sends devnet transactions only.
//   HELIUS_DEVNET_RPC_URL=… node web/test/launch-mint-devnet.mjs [payer keypair]
import { readFileSync } from 'node:fs';
import { Connection, Keypair, Transaction, TransactionInstruction, PublicKey, TransactionMessage, VersionedTransaction, AddressLookupTableAccount } from '@solana/web3.js';
import * as LM from '../src/launchmint.js';
import * as LV from '../src/launchverify.js';
import * as L from '../src/launch.js';

globalThis.window = globalThis.window || {};
await import('../config.js');
const config = window.LPM;
const url = process.env.HELIUS_DEVNET_RPC_URL || 'https://api.devnet.solana.com';
const conn = new Connection(url, 'confirmed');
const payer = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(process.argv[2] || '/home/ubuntu/.config/lean-launch/devnet/deployer.json'))));
const me = payer.publicKey.toBase58();
const read = async (addrs) => (await conn.getMultipleAccountsInfo(addrs.map((a) => new PublicKey(a)))).map((a) => a && { owner: a.owner.toBase58(), data: Uint8Array.from(a.data), lamports: a.lamports, executable: a.executable });
const toIx = (x) => new TransactionInstruction({ programId: new PublicKey(x.programId), keys: x.keys.map((k) => ({ ...k, pubkey: new PublicKey(k.pubkey) })), data: Buffer.from(x.data) });
const pin = await LV.deployed({ read, pin: LV.pinnedLaunches(config.launches, 'devnet') });
let failed = 0;
const check = (what, ok, detail = '') => { if (!ok) failed++; console.log(`${ok ? 'ok  ' : 'FAIL'}  ${what}${!ok && detail ? ` (${String(detail).slice(0, 400)})` : ''}`); };
const now = (await conn.getBlockTime(await conn.getSlot())) || Math.floor(Date.now() / 1000);

for (const program of ['2022', 'spl']) {
  const kp = Keypair.generate(), mint = kp.publicKey.toBase58(), supply = 1_000_000_000n * 10n ** 6n;
  const name = program === '2022' ? 'Lean Test 2022' : 'Lean Test SPL', symbol = program === '2022' ? 'LT22' : 'LTSPL';
  const t = LM.createToken({ launcher: me, mint, program, name, symbol, uri: 'https://proofs.leanclient.app/logo.svg', decimals: 6, supply, lock: true });
  const before = await conn.getBalance(payer.publicKey);
  const tx = new Transaction().add(...t.ixs.map(toIx));
  let sig;
  try { sig = await conn.sendTransaction(tx, [payer, kp]); await conn.confirmTransaction(sig, 'confirmed'); } catch (e) { check(`${program}: create sent`, false, e.message + ' ' + (e.logs || []).join(' | ')); continue; }
  const cost = before - (await conn.getBalance(payer.publicKey));
  check(`${program}: created ${mint} (${sig.slice(0, 12)}…, cost ${(cost / 1e9).toFixed(6)} SOL)`, true);
  const tok = await LV.readToken({ read, mint, launcher: me });
  let name2 = LV.selfName(tok.mint?.program ? (await read([mint]))[0].data : null);
  if (!name2 && program === 'spl') name2 = LM.metaplexName((await read([LM.metaplexAddress(mint)]))[0], mint);
  check(`${program}: the page reads it: ${tok.mint?.program}, ${tok.mint?.decimals} decimals, supply ${tok.mint?.supply}, held ${tok.held}, no problem`, tok.mint?.program === program && tok.mint.supply === supply && tok.held === supply && !tok.problems.length, tok.problems.join('; '));
  check(`${program}: no freeze authority; the mint authority is the wallet's, revoked by Announce (${tok.fixes.map((f) => f.what).join('; ')})`, !tok.mint.freezeAuthority && tok.mint.mintAuthority === me && tok.fixes.length === 1 && tok.fixes[0].kind === 0);
  check(`${program}: its name reads back: ${JSON.stringify(name2)}`, name2?.name === name && name2?.symbol === symbol);
  if (program === '2022') check(`2022: extensions ${tok.mint.extensions.join(', ')}`, tok.mint.extensions.every((e) => e === 'metadata pointer' || e === 'token metadata') && tok.mint.extensions.length === 2);
  if (program === 'spl') {
    const [ma] = await read([LM.metaplexAddress(mint)]), d = ma.data, v = new DataView(d.buffer);
    let o = 65; for (let i = 0; i < 3; i++) o += 4 + v.getUint32(o, true); // name, symbol, uri
    o += 2; const hasCreators = d[o]; o += 1; // seller fee, creators (none)
    check(`spl: the Metaplex account is Metaplex's, of this mint, no creators, not mutable`, ma.owner === LM.METAPLEX && hasCreators === 0 && d[o + 1] === 0, `creators ${hasCreators} mutable ${d[o + 1]}`);
  }
  // an Announce for this mint on each venue: simulated, not sent
  const start = now + pin.notice + 3600, end = start + 3 * 86400, solved = LV.solveTable(supply, 0n, 0n, 9500);
  const table = [[LV.PRESALE, solved.presale], [LV.POOL, solved.pool]];
  for (const p of pin.programs) {
    const lk = Keypair.generate();
    try {
      const a = await LV.announceTx({ read, pin, venue: p.venue, launcher: me, launch: lk.publicKey.toBase58(), mint, now,
        t: { quote: 0, start, end, soft: 10_000_000n, hard: 50_000_000n, bps: 9500, table, team: LV.NO_TEAM, protocol: null, burn: solved.burn,
          // the venue's usual pool and LP terms: Lean AMM burns the LP; CPMM locks it at the cluster's 0.25% tier; DAMM v2 locks it at 1%
          terms: p.venue === LV.AMM ? { lpLock: 2 } : { lpLock: 0, lpDest: me, ...(p.venue === LV.CPMM ? { config: LV.netOf("devnet").cpmmConfig } : { cliff: 10_000_000n }) } } });
      const { blockhash } = await conn.getLatestBlockhash();
      const vt = new VersionedTransaction(new TransactionMessage({ payerKey: payer.publicKey, recentBlockhash: blockhash, instructions: a.ixs.map(toIx) }).compileToLegacyMessage());
      vt.sign([payer, lk]);
      const sim = await conn.simulateTransaction(vt, { sigVerify: false });
      check(`${program}: Announce on ${LV.VENUES[p.venue]} simulates (${sim.value.unitsConsumed} CU)`, !sim.value.err, JSON.stringify(sim.value.err) + ' ' + (sim.value.logs || []).slice(-4).join(' | '));
    } catch (e) { check(`${program}: Announce on ${LV.VENUES[p.venue]}`, false, e.message); }
  }
}
console.log(failed ? `${failed} FAILED` : 'token creation on devnet ok');
process.exit(failed ? 1 : 0);
