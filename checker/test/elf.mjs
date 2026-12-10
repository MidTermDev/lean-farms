// node test/elf.mjs [--write]
// The strict front check and decoding of a program's bytes (checker/elf.mjs) against Agave's own loader for sBPF v3
// (solana-sbpf 0.24.0, test/elf-oracle): for real programs and for thousands of mutated files, each file is
// refused by both, or both load the same instruction bytes, the same read-only bytes and the same entry.
//   real programs   the reference farm, the market, the treasury, the Lean AMM, the corpus's small programs
//                   (sBPF v3), and mainnet's p-token and Token-2022 builds (older versions: refused)
//   mutated files   every byte of the file header and of the program headers set to other values; header fields
//                   set to boundary values; files cut short and padded; a read-only segment put in (no real
//                   program here has one) and its header mutated the same way; version numbers 0 to 5
// The oracle is run when it is built (test/elf-oracle/target/release/elf-oracle, or ELF_ORACLE; `cargo build
// --release` there); its answers are also kept in test/fixtures/elf-oracle.txt (--write renews them), so the test
// runs without cargo. The files are made the same way every time (a counter-seeded generator).
// Then: trailing zeros (two paddings of one program decode alike, and the check is of the bytes as they are), the
// refusals the data-only path makes (another version, an unreadable file, an unmodelled system call), and the
// definition text against the shape the kit's generator writes.
import { readFileSync, writeFileSync, existsSync, mkdtempSync, rmSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { tmpdir } from 'node:os';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import * as Elf from '../elf.mjs';

const here = dirname(fileURLToPath(import.meta.url)), root = join(here, '..', '..');
const H = (b) => createHash('sha256').update(b).digest('hex');
let failed = 0, n = 0;
const ok = (name, cond, detail = '') => { n++; if (!cond) failed++; console.log(`${cond ? 'ok  ' : 'FAIL'} ${name}${cond ? '' : `   ${String(detail).slice(0, 600)}`}`); };

const v3 = ['farm/build/lean_farms.so', 'build/market.so', 'build/treasury.so', 'tests/programs/lean_amm.so', 'checker/corpus/statements/counter/program.so',
  'checker/corpus/statements/cpi/program.so', 'checker/corpus/statements/std-sem-bytecode/program.so'].map((f) => [f, readFileSync(join(root, f))]);
const older = ['farm/tests/fixtures/mainnet/ptoken.so', 'farm/tests/fixtures/mainnet/token2022.so'].map((f) => [f, readFileSync(join(root, f))]);

// ---- the files ----
const files = new Map(); // sha256 → { name, bytes }
const add = (name, bytes) => { const h = H(bytes); if (!files.has(h)) files.set(h, { name, bytes }); };
for (const [f, b] of [...v3, ...older]) add(f, b);
/** A program with a read-only segment, made from one without: a second program header, and `ro` before the code. */
function withRo(b, ro) {
  const textOff = Number(b.readBigUInt64LE(64 + 8)), textLen = Number(b.readBigUInt64LE(64 + 32));
  const out = Buffer.alloc(64 + 112 + ro.length + textLen);
  b.copy(out, 0, 0, 64); out.writeUInt16LE(2, 56);
  const ph = (o, flags, off, vaddr, size) => { out.writeUInt32LE(1, o); out.writeUInt32LE(flags, o + 4); out.writeBigUInt64LE(BigInt(off), o + 8); out.writeBigUInt64LE(vaddr, o + 16); out.writeBigUInt64LE(vaddr, o + 24); out.writeBigUInt64LE(BigInt(size), o + 32); out.writeBigUInt64LE(BigInt(size), o + 40); out.writeBigUInt64LE(8n, o + 48); };
  ph(64, 4, 176, 0n, ro.length); ph(120, 1, 176 + ro.length, 1n << 32n, textLen);
  ro.copy(out, 176); b.copy(out, 176 + ro.length, textOff, textOff + textLen);
  return out;
}
let seed = 1;
const rnd = () => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return seed; };
const bases = [v3[0], v3[1], v3[6]].map(([f, b]) => [f, b]);
bases.push(['farm with a read-only segment', withRo(v3[0][1], Buffer.from(Array.from({ length: 64 }, (_, i) => i * 7 & 255)))]);
bases.push(['small with a read-only segment', withRo(v3[6][1], Buffer.from('constants 16 b..'))]);
for (const [name, b] of bases) {
  add(name, b);
  const hdr = 64 + 56 * b.readUInt16LE(56), len = b.length;
  // every header byte, four other values
  for (let o = 0; o < hdr; o++) for (const v of [0, 0xff, (b[o] + 1) & 255, b[o] ^ 0x80]) if (v !== b[o]) { const m = Buffer.from(b); m[o] = v; add(`${name} byte ${o}=${v}`, m); }
  // fields at boundary values
  const text = 64 + 56 * (b.readUInt16LE(56) - 1);
  const u64s = [24, 32, 40, 64 + 8, 64 + 16, 64 + 24, 64 + 32, 64 + 40, 64 + 48, text + 8, text + 16, text + 24, text + 32, text + 40];
  const vals = [0n, 8n, BigInt(hdr), BigInt(hdr) + 8n, BigInt(len), BigInt(len) - 8n, BigInt(len) + 8n, BigInt(len) - BigInt(hdr), (1n << 32n), (1n << 32n) - 8n, (1n << 32n) + 8n, (1n << 32n) + 4n, (1n << 32n) + BigInt(len), (1n << 64n) - 8n, (1n << 64n) - 1n, 1n << 63n];
  for (const o of u64s) for (const v of vals) { const m = Buffer.from(b); m.writeBigUInt64LE(v, o); add(`${name} u64@${o}=${v}`, m); }
  for (const o of [16, 18, 52, 54, 56, 58, 60, 62]) for (const v of [0, 1, 2, 3, 56, 64, 247, 263, 0xffff]) { const m = Buffer.from(b); m.writeUInt16LE(v, o); add(`${name} u16@${o}=${v}`, m); }
  for (const v of [0, 1, 2, 4, 5, 0x103, 0xffffffff]) { const m = Buffer.from(b); m.writeUInt32LE(v, 48); add(`${name} e_flags=${v}`, m); }
  // cut short, padded, and both with random header damage
  for (const cut of [0, 1, 20, 63, 64, 65, 119, 120, 121, hdr - 1, hdr, hdr + 1, hdr + 7, hdr + 8, len - 9, len - 8, len - 7, len - 1]) if (cut >= 0 && cut < len) add(`${name} cut at ${cut}`, b.subarray(0, cut));
  for (const pad of [1, 7, 8, 300, 4096]) add(`${name} padded ${pad}`, Buffer.concat([b, Buffer.alloc(pad)]));
  for (let k = 0; k < 150; k++) { const m = Buffer.from(b); for (let j = 0; j < 1 + (rnd() % 3); j++) m[rnd() % hdr] = rnd() & 255; add(`${name} random ${k}`, rnd() % 4 === 0 ? Buffer.concat([m, Buffer.alloc(rnd() % 64)]) : m); }
  // the sizes moved together (a segment that still fits, or reaches past the end)
  for (const d of [-16, -8, 8, 16, 4096]) { const m = Buffer.from(b), s = m.readBigUInt64LE(text + 32) + BigInt(d); if (s >= 0n) { m.writeBigUInt64LE(s, text + 32); m.writeBigUInt64LE(s, text + 40); add(`${name} text size ${d}`, m); add(`${name} text size ${d} padded`, Buffer.concat([m, Buffer.alloc(8192)])); } }
}
for (const [f, b] of older) for (const v of [1, 2, 3, 4]) { const m = Buffer.from(b); m.writeUInt32LE(v, 48); add(`${f} e_flags=${v}`, m); }
add('20 bytes that are not a program', Buffer.from('not an ELF file.....'));
add('empty', Buffer.alloc(0));

// ---- the oracle: run now if it is built, and its kept answers ----
const mine = (b) => { const d = Elf.strictV3(b); return d.ok ? H(Buffer.concat([d.text, Buffer.from('|'), d.ro, Buffer.from(`|${d.entry}`)])).slice(0, 24) : '-'; };
const fixture = join(here, 'fixtures', 'elf-oracle.txt');
const bin = process.env.ELF_ORACLE || join(here, 'elf-oracle', 'target', 'release', 'elf-oracle');
let live = null;
if (existsSync(bin)) {
  const d = mkdtempSync(join(tmpdir(), 'lpm-elf-'));
  live = new Map();
  const all = [...files];
  for (let i = 0; i < all.length; i += 400) {
    const part = all.slice(i, i + 400).map(([h, f]) => { const p = join(d, h); writeFileSync(p, f.bytes); return p; });
    const r = spawnSync(bin, part, { encoding: 'utf8', maxBuffer: 64 << 20 });
    if (r.status !== 0) throw new Error(`the oracle failed: ${r.stderr.slice(0, 300)}`);
    for (const l of r.stdout.split('\n').filter(Boolean)) live.set(JSON.parse(l).sha256, l);
  }
  rmSync(d, { recursive: true, force: true });
}
// the oracle reports hashes of the text and the read-only bytes apart; our comparison key is made the same way here
const keyOfOracle = (line, bytes) => {
  const j = JSON.parse(line);
  if (!j.ok) return '-';
  // find the bytes it loaded by their hashes: they must be ours for the key to agree
  const d = Elf.strictV3(bytes);
  return d.ok && H(d.text) === j.text && H(d.ro) === j.ro && d.entry === j.entry && d.text.length === j.text_len && d.ro.length === j.ro_len ? mine(bytes) : `oracle:${j.text.slice(0, 8)}/${j.ro.slice(0, 8)}/${j.entry}`;
};
if (live && process.argv.includes('--write')) writeFileSync(fixture, [...files].map(([h, f]) => `${h.slice(0, 24)} ${JSON.parse(live.get(h)).ok ? `${JSON.parse(live.get(h)).text.slice(0, 16)}${JSON.parse(live.get(h)).ro.slice(0, 16)}:${JSON.parse(live.get(h)).entry}` : '-'}`).sort().join('\n') + '\n');
const kept = existsSync(fixture) ? new Map(readFileSync(fixture, 'utf8').split('\n').filter(Boolean).map((l) => l.split(' '))) : null;
const keptKey = (b) => { const d = Elf.strictV3(b); return d.ok ? `${H(d.text).slice(0, 16)}${H(d.ro).slice(0, 16)}:${d.entry}` : '-'; };

let differ = [], accepted = 0, missing = 0;
for (const [h, f] of files) {
  const m = mine(f.bytes);
  if (m !== '-') accepted++;
  if (live) { const o = keyOfOracle(live.get(h), f.bytes); if (o !== m) differ.push(`${f.name}: ours ${m}, solana-sbpf ${o} (${live.get(h).slice(70, 200)})`); }
  if (kept) { const k = kept.get(h.slice(0, 24)); if (k === undefined) missing++; else if (k !== keptKey(f.bytes)) differ.push(`${f.name}: ours ${keptKey(f.bytes)}, kept answer ${k}`); }
}
ok(`${files.size} files (${accepted} of them load): each is refused by both, or loads the same code, constants and entry${live ? ' [solana-sbpf run now]' : ''}${kept ? ' [kept answers]' : ''}`, (live || kept) && differ.length === 0 && missing === 0 && accepted > 20 && accepted < files.size / 2, differ.slice(0, 5).join(' || ') || `${missing} files without a kept answer`);
ok('the real sBPF v3 programs load; mainnet\'s older-version programs are refused as another version', v3.every(([, b]) => Elf.strictV3(b).ok) && older.every(([, b]) => { const d = Elf.strictV3(b); return !d.ok && d.version === 0; }));
{
  const d = Elf.strictV3(bases[3][1]);
  ok('a read-only segment is loaded as its own bytes, the code after it', d.ok && d.ro.length === 64 && d.ro[1] === 7 && d.text.equals(Elf.strictV3(v3[0][1]).text) && d.entry === Elf.strictV3(v3[0][1]).entry);
}

// ---- trailing zeros ----
{
  const b = v3[0][1], d0 = Elf.strictV3(b);
  const same = [1, 300, 4096].every((p) => { const d = Elf.strictV3(Buffer.concat([b, Buffer.alloc(p)])); return d.ok && d.text.equals(d0.text) && d.ro.equals(d0.ro) && d.entry === d0.entry; });
  ok('two paddings of one program (and no padding) decode to the same code, constants and entry', same);
  // a program whose last instruction ends in zero bytes: the copy with those zeros trimmed is not a file the loader
  // takes, so the check is of the bytes as they are on chain, never of a trimmed copy
  // (the program cut at the end of its code: what a loader needs of it, and it loads the same)
  const end = Number(b.readBigUInt64LE(64 + 8) + b.readBigUInt64LE(64 + 32)), c = Buffer.from(b.subarray(0, end)), dc = Elf.strictV3(c);
  let t = c.length; while (t > 0 && c[t - 1] === 0) t--;
  ok('the same bytes with their own trailing zeros trimmed are refused (a segment would reach past the end), not decoded otherwise', dc.ok && dc.text.equals(d0.text) && t < c.length && !Elf.strictV3(c.subarray(0, t)).ok, `${t} ${c.length}`);
  // a file that passes only because of the zeros after it decodes to those zeros: the decoding is of the bytes as read
  const m = Buffer.from(c), text = 64, s = m.readBigUInt64LE(text + 32) + 16n; m.writeBigUInt64LE(s, text + 32); m.writeBigUInt64LE(s, text + 40);
  const short = Elf.strictV3(m), long = Elf.strictV3(Buffer.concat([m, Buffer.alloc(64)]));
  ok('a segment that reaches into the padding: refused without the padding, and with it the zeros are part of the code', !short.ok && long.ok && long.text.length === d0.text.length + 16 && long.text.subarray(-16).every((x) => x === 0));
}

// ---- what the data-only path refuses ----
{
  const m = (b) => Elf.modelled(b);
  ok('a version 3 program whose system calls the model knows may carry a statement', m(v3[0][1]).ok && m(v3[6][1]).ok);
  ok('another version: refused, flagged NOT_SBPF_V3', !m(older[0][1]).ok && m(older[0][1]).flags.join() === 'NOT_SBPF_V3:0');
  ok('an unreadable file: refused, flagged BAD_ELF', !m(Buffer.from('junk')).ok && m(Buffer.from('junk')).flags.join() === 'BAD_ELF' && m(v3[0][1].subarray(0, 100)).flags.join() === 'BAD_ELF');
  const sys = readFileSync(join(root, 'checker/corpus/statements/syscall/program.so'));
  ok('a system call the model does not know: refused, flagged UNMODELLED_SYSCALL with the hash', Elf.strictV3(sys).ok ? !m(sys).ok && /^UNMODELLED_SYSCALL:0x[0-9a-f]+/.test(m(sys).flags.join()) : true, JSON.stringify(m(sys).flags));
}

// ---- the definition's text ----
{
  const d = Elf.strictV3(v3[6][1]), text = Elf.builtLean(d);
  ok('the definition is the words, the constants and the entry, as numerals', text.includes(`  code := #[\n    ${d.words.slice(0, 4).join(', ')}, \n    ${d.words[4]}`) && /\n {2}ro := ⟨#\[\]⟩\n {2}entry := \d+\n\nend Spec\.Built\n$/.test(text) && !/[^\x00-\x7f⟨⟩]/.test(text));
  ok('a generator\'s file is cut to its definition', Elf.defOf(text.replace('\nend Spec.Built\n', '\n@[simp] theorem prog_entry : prog.entry = 0 := rfl\n\nend Spec.Built\n').replace('program.so:', 'x.so:')) === text && Elf.defOf('def prog : Prog where\n  entry := -536867183\n') !== null);
}
console.log(`\n${n - failed} of ${n} passed`);
process.exit(failed ? 1 : 0);
