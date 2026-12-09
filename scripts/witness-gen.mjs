// Generates the concrete data of the witness: keys, the PDA, and the input segments, as Lean source (Data.lean.inc).
import crypto from 'crypto';
import fs from 'fs';
const P = (1n << 255n) - 19n;
const D = 37095705934669439343138083508754565189542113879843219016388785533085940283555n;
function powMod(b, e) { let r = 1n, x = b % P, k = e; for (let i = 0; i < 256; i++) { if (k % 2n == 1n) r = r * x % P; x = x * x % P; k /= 2n; } return r; }
function onCurve(h) { let y = 0n; for (let i = 0; i < 32; i++) y += BigInt(h[i]) << (8n * BigInt(i)); y = y % (1n << 255n) % P;
  const yy = y * y % P; const w = (yy + P - 1n) % P * ((D * yy + 1n) % P) % P; return w == 0n || powMod(w, (P - 1n) / 2n) == 1n; }
const sha = (...bs) => { const h = crypto.createHash('sha256'); for (const b of bs) h.update(Buffer.from(b)); return [...h.digest()]; };
// deterministic keys: sha256 of a label, with a counter moved until the curve test says what is wanted
function key(label, want) { for (let i = 0; ; i++) { const k = sha(Buffer.from(label + ':' + i)); if (want === undefined || onCurve(k) === want) return k; } }
const pid = key('lean-farms witness program id');
const farm = key('witness farm', true), funder = key('witness funder', true);
const funderTok = key('witness funder token'), rewardVault = key('witness reward vault'), rewardMint = key('witness reward mint');
const stakeVault = key('witness stake vault'), stakeMint = key('witness stake mint');
const tokenProg = [6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169];
const loader = [2, 168, 246, 145, 78, 136, 161, 107, 189, 35, 149, 133, 95, 100, 4, 217, 180, 244, 86, 183, 130, 27, 176, 20, 87, 73, 66, 140, 0, 0, 0, 0]; // BPFLoader2111111111111111111111111111111111
const system = new Array(32).fill(0);
let bump = 255, auth;
for (; ; bump--) { auth = sha([0x66, 0x61, 0x72, 0x6d], farm, [bump], pid, Buffer.from('ProgramDerivedAddress')); if (!onCurve(auth)) break; }
const u64 = n => { const o = []; let x = BigInt(n); for (let i = 0; i < 8; i++) { o.push(Number(x & 255n)); x >>= 8n; } return o; };
const u32 = n => u64(n).slice(0, 4);
const zeros = n => new Array(n).fill(0);
const tokenAcc = (mint, owner, amount) => [...mint, ...owner, ...u64(amount), ...zeros(36), 1, ...zeros(56)];
const mintAcc = (supply, dec) => [...zeros(36), ...u64(supply), dec, 1, ...zeros(36)];
const rate = 5, start = 1000, end = 2000, slot = 1000, dec = 6;
const accounts = [
  { name: 'farm', key: farm, signer: 1, writable: 1, exec: 0, owner: pid, lamports: 1948800, data: zeros(152) },
  { name: 'funder', key: funder, signer: 1, writable: 0, exec: 0, owner: system, lamports: 1000000000, data: [] },
  { name: 'funderTok', key: funderTok, signer: 0, writable: 1, exec: 0, owner: tokenProg, lamports: 2039280, data: tokenAcc(rewardMint, funder, 1000000) },
  { name: 'rewardVault', key: rewardVault, signer: 0, writable: 1, exec: 0, owner: tokenProg, lamports: 2039280, data: tokenAcc(rewardMint, auth, 0) },
  { name: 'rewardMint', key: rewardMint, signer: 0, writable: 0, exec: 0, owner: tokenProg, lamports: 1461600, data: mintAcc(1000000, dec) },
  { name: 'auth', key: auth, signer: 0, writable: 0, exec: 0, owner: system, lamports: 0, data: [] },
  { name: 'tokenProg', key: tokenProg, signer: 0, writable: 0, exec: 1, owner: loader, lamports: 1141440, data: [] },
  { name: 'stakeVault', key: stakeVault, signer: 0, writable: 0, exec: 0, owner: tokenProg, lamports: 2039280, data: tokenAcc(stakeMint, auth, 0) },
];
const ix = [0, bump, ...u64(rate), ...u64(start), ...u64(end)];
const BASE = 0x400000000n;
const segs = [[0n, u64(accounts.length)]];
let cur = 8n; const entries = [];
for (const a of accounts) {
  entries.push(cur);
  segs.push([cur, [0xff, a.signer, a.writable, a.exec, 0, 0, 0, 0, ...a.key, ...a.owner, ...u64(a.lamports), ...u64(a.data.length), ...a.data]]);
  const stride = (BigInt(a.data.length) + 10343n) & ~7n;
  segs.push([cur + stride - 8n, zeros(8).map(() => 255)]);   // rent epoch: u64::MAX
  cur += stride;
}
segs.push([cur, [...u64(ix.length), ...ix, ...pid]]);
const L = bs => '[' + bs.join(', ') + ']';
const K = (n, bs) => `def ${n} : Key := ⟨#${L(bs)}⟩\n`;
let out = '';
out += K('pid', pid) + K('farmKey', farm) + K('funderKey', funder) + K('funderTokKey', funderTok) + K('rewardVaultKey', rewardVault) +
  K('rewardMintKey', rewardMint) + K('authKey', auth) + K('stakeVaultKey', stakeVault) + K('stakeMintKey', stakeMint) + K('loaderKey', loader) + K('systemKey', system);
out += `def bump : UInt8 := ${bump}\n`;
const DL = (n, bs) => `def ${n} : List UInt8 := ${L(bs)}\n`;
const budget = rate * (end - start);
const scale = ((1n << 64n) - 1n) / BigInt(budget);
const farm1 = [0x4c, 0x46, 0x41, 0x52, 0x4d, 0x30, 0x30, 0x31, ...u64(bump), ...stakeVault, ...rewardVault, ...u64(rate), ...u64(start), ...u64(end), ...u64(scale), ...u64(start), ...zeros(32)];
out += DL('funderTok0', accounts[2].data) + DL('rewardVault0', accounts[3].data) + DL('rewardMint0', accounts[4].data) + DL('stakeVault0', accounts[7].data);
out += DL('farm1', farm1) + DL('funderTok1', tokenAcc(rewardMint, funder, 1000000 - budget)) + DL('rewardVault1', tokenAcc(rewardMint, auth, budget));
out += 'def segments : List (Nat × Nat × List UInt8) := [\n' + segs.map(([o, bs]) => `  (${o}, ${bs.length}, ${L(bs)})`).join(',\n') + ']\n';
fs.writeFileSync('data.inc', out);
console.log(JSON.stringify({ bump, entries: entries.map(e => '0x' + (BASE + e).toString(16)), end: '0x' + (BASE + cur).toString(16), total: Number(cur) + 8 + ix.length + 32, onF: onCurve(farm), onU: onCurve(funder), onA: onCurve(auth) }));
