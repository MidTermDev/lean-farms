// node scripts/devnet-setup.mjs            prints every step of the devnet setup, in order (DESIGN.md §7.6); runs nothing
// node scripts/devnet-setup.mjs <step>     runs one of the steps that have no CLI (pool, market, treasury) or `show`:
//                                          sends its transactions to devnet, signed with the key files the printed
//                                          commands made. It makes no key and deploys nothing.
// Keys live in KEYS (default ~/.config/lean-proof-market/devnet, outside the repository). The payer of every step is
// DEPLOYER (default the owner's funded devnet wallet, ~/.config/lean-proof-market/devnet-deployer.json). RPC: RPC
// (default https://api.devnet.solana.com). The same steps set up a local validator (scripts/e2e.sh local).
// Terms (environment): DELAY (60 s), GRACE (900 s), MAX_IN (lamports, 10,000,000), INTERVAL (60 s), POOL_SOL
// (lamports, 500,000,000), POOL_LEAN (base units, 57,500,000,000: the mainnet pool's price), MIN_SOL (lamports,
// 10,000,000) and MIN_LEAN (base units, 1,000,000): the least contribution, VAULT_TERM (604,800 s): a canonical vault's life.
// No dependencies: web/src/market.js builds the instructions; transactions are serialized here (legacy format).
import { readFileSync, existsSync } from 'fs';
import { createPrivateKey, sign } from 'crypto';
import { homedir } from 'os';
import { pathToFileURL } from 'url';
import * as M from '../web/src/market.js';

const RPC = process.env.RPC ?? 'https://api.devnet.solana.com';
const DEPLOYER = process.env.DEPLOYER ?? `${homedir()}/.config/lean-proof-market/devnet-deployer.json`;
const KEYS = process.env.KEYS ?? `${homedir()}/.config/lean-proof-market/devnet`;
const K = (n) => `${KEYS}/${n}.json`;
const ROLES = ['market', 'treasury', 'amm', 'mint', 'admin', 'checker', 'treasury-admin', 'buyback', 'market-config',
  'treasury-config', 'pool', 'lp-mint'];
// devnet terms: veto window 60 s, grace 15 min; buyback at most 0.01 SOL a minute; a pool at mainnet's price
const E = process.env, DELAY = Number(E.DELAY ?? 60), GRACE = Number(E.GRACE ?? 900), MAX_IN = Number(E.MAX_IN ?? 10_000_000);
const MIN_SOL = BigInt(E.MIN_SOL ?? 10_000_000), MIN_LEAN = BigInt(E.MIN_LEAN ?? 1_000_000), TERM = Number(E.VAULT_TERM ?? 604_800);
const INTERVAL = Number(E.INTERVAL ?? 60), POOL_SOL = BigInt(E.POOL_SOL ?? 500_000_000), POOL_LEAN = BigInt(E.POOL_LEAN ?? 57_500_000_000), FEE = 100;

// ---------------------------------------------------------------- keys, transactions, RPC

export function keypair(path) {
  const b = Uint8Array.from(JSON.parse(readFileSync(path, 'utf8')));
  const der = Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), b.subarray(0, 32)]);
  return { pubkey: M.b58encode(b.subarray(32, 64)), key: createPrivateKey({ key: der, format: 'der', type: 'pkcs8' }) };
}
const pub = (n) => keypair(K(n)).pubkey;
const cu16 = (n) => (n < 0x80 ? [n] : [(n & 0x7f) | 0x80, n >> 7]);

/** A legacy transaction: accounts ordered signer-writable, signer-readonly, writable, readonly; payer first. */
export function transaction(payer, ixs, blockhash, keypairs) {
  const metas = new Map([[payer.pubkey, { s: true, w: true }]]);
  const add = (k, s, w) => { const m = metas.get(k) ?? { s: false, w: false }; m.s ||= s; m.w ||= w; metas.set(k, m); };
  for (const i of ixs) { i.keys.forEach((k) => add(k.pubkey, k.isSigner, k.isWritable)); add(i.programId, false, false); }
  const keys = [...metas.entries()].sort((a, b) => (a[1].s ? 0 : 2) + (a[1].w ? 0 : 1) - ((b[1].s ? 0 : 2) + (b[1].w ? 0 : 1)));
  const at = new Map(keys.map(([k], i) => [k, i]));
  const signers = keys.filter(([, m]) => m.s).map(([k]) => k);
  const msg = [signers.length, keys.filter(([, m]) => m.s && !m.w).length, keys.filter(([, m]) => !m.s && !m.w).length,
    ...cu16(keys.length), ...keys.flatMap(([k]) => [...M.key(k)]), ...M.key(blockhash), ...cu16(ixs.length)];
  for (const i of ixs) msg.push(at.get(i.programId), ...cu16(i.keys.length), ...i.keys.map((k) => at.get(k.pubkey)),
    ...cu16(i.data.length), ...i.data);
  const m = Uint8Array.from(msg);
  const sigs = signers.map((k) => {
    const kp = [payer, ...keypairs].find((x) => x.pubkey === k);
    if (!kp) throw new Error(`no key file signs for ${k}`);
    return sign(null, m, kp.key);
  });
  return Buffer.concat([Buffer.from(cu16(sigs.length)), ...sigs, m]);
}

async function rpc(method, params) {
  const r = await fetch(RPC, { method: 'POST', headers: { 'content-type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) });
  const j = await r.json();
  if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`);
  return j.result;
}

async function send(what, ixs, keypairs) {
  const payer = keypair(DEPLOYER);
  const { value } = await rpc('getLatestBlockhash', [{ commitment: 'confirmed' }]);
  const tx = transaction(payer, ixs, value.blockhash, keypairs);
  const sig = await rpc('sendTransaction', [tx.toString('base64'), { encoding: 'base64', preflightCommitment: 'confirmed' }]);
  for (let i = 0; i < 60; i++) {
    const st = (await rpc('getSignatureStatuses', [[sig]])).value[0];
    if (st?.err) throw new Error(`${what}: ${JSON.stringify(st.err)} (${sig})`);
    if (st?.confirmationStatus === 'confirmed' || st?.confirmationStatus === 'finalized') { console.log(`${what}: ${sig}`); return; }
    await new Promise((r) => setTimeout(r, 1000));
  }
  throw new Error(`${what}: not confirmed (${sig})`);
}

async function exists(addr) { return (await rpc('getAccountInfo', [addr, { encoding: 'base64', commitment: 'confirmed' }])).value !== null; }

// ---------------------------------------------------------------- the steps without a CLI

/** The SOL / test $LEAN pool of the Lean AMM: opened with OpenPool at 1% fee, filled by the admin's first deposit. */
async function pool() {
  const D = keypair(DEPLOYER), A = keypair(K('admin')), P = keypair(K('pool')), L = keypair(K('lp-mint'));
  const amm = pub('amm'), mint = pub('mint');
  const [auth, bump] = M.findProgramAddress([new TextEncoder().encode('auth'), M.key(P.pubkey)], amm);
  const vaultA = M.ataAddress(auth, M.NATIVE_MINT, M.TOKEN), vaultB = M.ataAddress(auth, mint);
  const init = { programId: M.TOKEN, keys: [{ pubkey: L.pubkey, isSigner: false, isWritable: true }],
    data: Uint8Array.from([20, 9, ...M.key(auth), 0]) };
  await send('pool and LP mint accounts, vaults', [
    M.createAccount({ from: D.pubkey, to: P.pubkey, space: 256, owner: amm }),
    M.createAccount({ from: D.pubkey, to: L.pubkey, space: 82, owner: M.TOKEN }), init,
    M.createAta({ payer: D.pubkey, owner: auth, mint: M.NATIVE_MINT, tokenProgram: M.TOKEN }),
    M.createAta({ payer: D.pubkey, owner: auth, mint })], [P, L]);
  const open = { programId: amm, keys: [[P.pubkey, true, true], [auth, false, true], [M.NATIVE_MINT, false, false],
    [mint, false, false], [vaultA, false, false], [vaultB, false, false], [L.pubkey, false, false], [M.SYSTEM, false, false],
    [M.TOKEN, false, false], [M.TOKEN, false, false], [M.TOKEN_2022, false, false]].map(([pubkey, isSigner, isWritable]) =>
    ({ pubkey, isSigner, isWritable })), data: Uint8Array.from([0, bump, FEE & 255, FEE >> 8]) };
  await send('OpenPool', [open], [P]);
  const ua = M.ataAddress(A.pubkey, M.NATIVE_MINT, M.TOKEN), ub = M.ataAddress(A.pubkey, mint), ul = M.ataAddress(A.pubkey, L.pubkey, M.TOKEN);
  const u64 = (v) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(v), true); return [...b]; };
  const dep = { programId: amm, keys: [[A.pubkey, true, false], [P.pubkey, false, true], [auth, false, false],
    [M.NATIVE_MINT, false, false], [mint, false, false], [vaultA, false, true], [vaultB, false, true], [ua, false, true],
    [ub, false, true], [L.pubkey, false, true], [ul, false, true], [M.TOKEN, false, false], [M.TOKEN, false, false],
    [M.TOKEN_2022, false, false]].map(([pubkey, isSigner, isWritable]) => ({ pubkey, isSigner, isWritable })),
    data: Uint8Array.from([1, ...u64(POOL_SOL), ...u64(POOL_LEAN), ...u64(0)]) };
  await send('first deposit', [
    M.createAta({ payer: D.pubkey, owner: A.pubkey, mint: M.NATIVE_MINT, tokenProgram: M.TOKEN }),
    M.createAta({ payer: D.pubkey, owner: A.pubkey, mint: L.pubkey, tokenProgram: M.TOKEN }),
    M.transfer({ from: A.pubkey, to: ua, lamports: POOL_SOL }),
    { programId: M.TOKEN, keys: [{ pubkey: ua, isSigner: false, isWritable: true }], data: Uint8Array.of(17) }, dep], [A]);
}

/** Both configs in ONE transaction: the treasury config's account is made (so the fee vault holds its rent), the
 * market config is initialized naming it, and the treasury is initialized naming the market config. A market config
 * therefore never names a fee vault that is empty or a treasury that is not initialized (Release pays the fee into
 * it), and the treasury never counts a fee as its own rent. Refused unless the treasury's wSOL and $LEAN accounts
 * exist, the deployed market is the build expected (DEVNET_BUILD=0: the mainnet build), and DELAY is at least that
 * build's floor. */
async function configs() {
  const D = keypair(DEPLOYER), A = keypair(K('admin')), C = keypair(K('market-config')), TA = keypair(K('treasury-admin')), T = keypair(K('treasury-config'));
  const floor = E.DEVNET_BUILD === '0' ? 172800 : 30;
  if (DELAY < floor) throw new Error(`DELAY ${DELAY} is under the build's floor of ${floor} s: InitConfig would refuse it`);
  const [auth, bump] = M.treasuryAuth(T.pubkey, pub('treasury'));
  const wsol = M.ataAddress(auth, M.NATIVE_MINT, M.TOKEN), leanAcct = M.ataAddress(auth, pub('mint'));
  for (const [what, a] of [['the treasury\'s wSOL account', wsol], ['the treasury\'s $LEAN account', leanAcct], ['the market program', pub('market')], ['the treasury program', pub('treasury')], ['the pool', pub('pool')]])
    if (!(await exists(a))) throw new Error(`${what} (${a}) is not on chain: run the earlier steps first`);
  if (await exists(C.pubkey) || await exists(T.pubkey)) throw new Error('a config account exists already: both are made together, with fresh keys');
  const rentOf = async (n) => BigInt(await rpc('getMinimumBalanceForRentExemption', [n]));
  const max = (a, b) => (a > b ? a : b);
  await send('market config and treasury config (one transaction)', [
    M.createAccount({ from: D.pubkey, to: T.pubkey, space: M.TREASURY_SIZE, owner: pub('treasury'), lamports: max(await rentOf(M.TREASURY_SIZE), M.rent(M.TREASURY_SIZE)) }),
    M.createAccount({ from: D.pubkey, to: C.pubkey, space: M.CONFIG_SIZE, owner: pub('market'), lamports: max(await rentOf(M.CONFIG_SIZE), M.rent(M.CONFIG_SIZE)) }),
    M.initConfig({ market: pub('market'), admin: A.pubkey, config: C.pubkey, checker: pub('checker'),
      feeVault: T.pubkey, leanMint: pub('mint'), delay: DELAY, grace: GRACE, minSol: MIN_SOL, minLean: MIN_LEAN, term: TERM }),
    M.treasuryInit({ treasury: pub('treasury'), admin: TA.pubkey, tconfig: T.pubkey, auth, wsol, leanAcct, leanMint: pub('mint'),
      marketProgram: pub('market'), marketConfig: C.pubkey, ammProgram: pub('amm'), pool: pub('pool'),
      buybackAuthority: pub('buyback'), bump, maxIn: MAX_IN, interval: INTERVAL })], [A, C, TA, T]);
  // what was made is what was meant: the fee vault is the treasury's initialized config and holds its rent
  const data = async (a) => Buffer.from((await rpc('getAccountInfo', [a, { encoding: 'base64', commitment: 'confirmed' }])).value.data[0], 'base64');
  const c = M.decodeConfig(await data(C.pubkey)), t = M.decodeTreasury(await data(T.pubkey));
  if (!c || !t || c.feeVault !== T.pubkey || t.marketConfig !== C.pubkey || c.delay !== DELAY) throw new Error('the configs on chain are not the ones sent');
  console.log(`market config ${C.pubkey}: fee vault ${c.feeVault} (the treasury config, initialized), delay ${c.delay} s, canon_base ${c.canonBase}`);
}

/** The treasury's authority's wSOL and $LEAN accounts (before the configs). */
async function treasuryAccounts() {
  const D = keypair(DEPLOYER), T = keypair(K('treasury-config'));
  const [auth] = M.treasuryAuth(T.pubkey, pub('treasury'));
  await send('treasury wSOL and $LEAN accounts', [
    M.createAta({ payer: D.pubkey, owner: auth, mint: M.NATIVE_MINT, tokenProgram: M.TOKEN }),
    M.createAta({ payer: D.pubkey, owner: auth, mint: pub('mint') })], []);
}

/** The addresses the backend's /api/config and the app need, and whether each account exists. */
async function show() {
  const out = { cluster: 'devnet', market: pub('market'), treasury: pub('treasury'), amm: pub('amm'), leanMint: pub('mint'),
    marketConfig: pub('market-config'), treasuryConfig: pub('treasury-config'), pool: pub('pool'), checker: pub('checker'),
    admin: pub('admin'), treasuryAdmin: pub('treasury-admin'), buybackAuthority: pub('buyback'), delay: DELAY, grace: GRACE, minSol: String(MIN_SOL), minLean: String(MIN_LEAN), term: TERM };
  for (const k of ['marketConfig', 'treasuryConfig', 'pool']) out[`${k}Exists`] = await exists(out[k]);
  console.log(JSON.stringify(out, null, 1));
}

// ---------------------------------------------------------------- the plan

function plan() {
  const ready = ROLES.every((n) => existsSync(K(n)));
  const p = (n) => (existsSync(K(n)) ? pub(n) : `$(solana-keygen pubkey ${K(n)})`);
  const u = '-u devnet', d = `--keypair ${DEPLOYER}`;
  console.log(`# Devnet setup of the Lean Proof Market (DESIGN.md §7.6). Run from the repository root, in order.
# Tools: the Agave 4.x CLI (older ones refuse sBPF v3, which lean-svm emits) and spl-token; node 18+.
# Payer of every step: ${DEPLOYER} (about 1 SOL for programs and rents, plus the pool's SOL).
# After step 1, run this script again: the commands then show the addresses.

# 1. keys (gitignored), one per role, and program ids
mkdir -p ${KEYS} && chmod 700 ${KEYS}
for k in ${ROLES.join(' ')}; do solana-keygen new --no-bip39-passphrase -s -o ${KEYS}/$k.json; chmod 600 ${KEYS}/$k.json; done

# 2. SOL for the keys that sign: the admin deposits the pool's SOL; the others pay nothing
solana transfer ${p('admin')} ${Number(POOL_SOL) / 1e9 + 0.1} --allow-unfunded-recipient ${d} ${u}

# 3. the three programs (the AMM: mainnet's bytes, sha256 c4f6e7e8…, tests/programs/lean_amm.so)
# (build/*.so are committed; make rebuilds them byte for byte)
solana program deploy build/market-devnet.so --program-id ${K('market')} ${d} --upgrade-authority ${DEPLOYER} ${u}   # the devnet build: delay floor 30 s (mainnet: build/market.so, two days)
solana program deploy build/treasury.so --program-id ${K('treasury')} ${d} --upgrade-authority ${DEPLOYER} ${u}
solana program deploy tests/programs/lean_amm.so --program-id ${K('amm')} ${d} --upgrade-authority ${DEPLOYER} ${u}

# 4. test $LEAN: Token-2022, 6 decimals, metadata pointer and token metadata, no freeze authority; the admin keeps
#    the mint authority (the backend's devnet faucet mints with it) and gets 10,000,000 to fill the pool
spl-token create-token ${K('mint')} --program-id ${M.TOKEN_2022} --enable-metadata --decimals 6 --mint-authority ${p('admin')} --fee-payer ${DEPLOYER} ${u}
spl-token initialize-metadata ${p('mint')} "Lean Client (devnet)" LEAN https://proofs.leanclient.app/lean-devnet.json --mint-authority ${K('admin')} --fee-payer ${DEPLOYER} ${u}
spl-token create-account ${p('mint')} --owner ${p('admin')} --fee-payer ${DEPLOYER} ${u}
spl-token mint ${p('mint')} 10000000 ${ready ? M.ataAddress(pub('admin'), pub('mint')) : '<the admin\'s $LEAN account>'} --mint-authority ${K('admin')} --fee-payer ${DEPLOYER} ${u}

# 5. the steps with no CLI: the pool (${Number(POOL_SOL) / 1e9} SOL / ${Number(POOL_LEAN) / 1e6} test $LEAN, 1% fee), the market config (delay ${DELAY} s,
#    grace ${GRACE} s, least contribution ${MIN_SOL} lamports or ${MIN_LEAN} $LEAN units, canonical term ${TERM} s, fee vault = the treasury config), the treasury config (max_in ${MAX_IN}, interval ${INTERVAL} s)
node scripts/devnet-setup.mjs pool
node scripts/devnet-setup.mjs treasury-accounts
node scripts/devnet-setup.mjs configs

# 6. checks: the programs on chain are this commit's builds; the addresses for the backend (/api/config)
make onchain PROGRAM=${p('market')} SO=build/market-devnet.so URL=devnet
make onchain PROGRAM=${p('treasury')} SO=build/treasury.so URL=devnet
node scripts/devnet-setup.mjs show`);
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const steps = { pool, 'treasury-accounts': treasuryAccounts, configs, show };
  const step = process.argv[2];
  if (!step) plan();
  else if (steps[step]) await steps[step]();
  else { console.error(`unknown step ${step}: one of ${Object.keys(steps).join(', ')}`); process.exit(1); }
}
