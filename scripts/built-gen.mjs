// node scripts/built-gen.mjs PROGRAM.so NAME OUTDIR
// The build as Lean definitions, in the form lean-amm uses for its 2,759 instructions (the kit's spec-gen writes a
// second table of the decoded instructions and has the kernel check the whole decoding at once, which for this
// build takes more than 40 GB):
//   OUTDIR/NAME.lean        `Spec.Built.NAME : Spec.Prog`, the instruction words, constants and entry, and the
//                           file's sha256 in a comment and as `NAME_sha256 : String`
//   OUTDIR/NAME_insns.lean  one lemma per instruction, `NAME.insns.getD k .bad = …`, each checked by the kernel
//                           against `Spec.decode` of the words (`Spec.insns_getD`), tagged for `simp`
// That the words are the file's is checked by a test, not by the kernel (`make check-built`: the file's sha256, this
// generator run again and compared, and the kit's own reader `Spec.ofElf` run on the file: scripts/CheckBuilt.lean).
// The decoding below is the kit's (scripts/spec-gen.mjs); it is not trusted: the kernel re-decodes each word.
import { readFileSync, writeFileSync } from 'fs';
import { createHash } from 'crypto';
const [file, name, out] = process.argv.slice(2);
const b = readFileSync(file);
const sha = createHash('sha256').update(b).digest('hex');
const u64 = (o) => b.readBigUInt64LE(o), u32 = (o) => b.readUInt32LE(o);
const headers = b.readUInt16LE(56);
const constants = u32(64 + 4) === 4 && headers >= 2;
const ch = constants ? 64 + 56 : 64;
const textOff = Number(u64(ch + 8)), count = Number(u64(ch + 32)) / 8;
const ro = constants ? b.subarray(Number(u64(64 + 8)), Number(u64(64 + 8)) + Number(u64(64 + 32))) : Buffer.alloc(0);
const words = [];
for (let i = 0; i < count; i++) words.push('0x' + u64(textOff + 8 * i).toString(16).padStart(16, '0'));
const M = (1n << 64n) - 1n;
const sext = (x, bits) => { const m = 1n << BigInt(bits - 1); return ((x ^ m) - m) & M; };
const hex = (x) => '0x' + x.toString(16);
const W = words.map(BigInt);
const src = (opc, s, imm) => (opc & 8n) ? `.reg ${s}` : `.imm ${hex(imm)}`;
const decode = (pc) => {
  const w = W[pc], opc = w & 0xffn, dst = (w >> 8n) & 15n, s = (w >> 12n) & 15n;
  const off = sext((w >> 16n) & 0xffffn, 16), imm32 = w >> 32n, imm = sext(imm32, 32);
  const cls = opc & 7n, op = opc & 0xf0n, target = (BigInt(pc + 1) + off) & M;
  const bad = op === 0n || op === 0x80n || op === 0x90n || op > 0xd0n;
  if (dst > 10n || s > 10n) return '.bad';
  if (cls === 6n) return bad ? '.bad' : `.jmp false ${hex(op)} ${dst} (${src(opc, s, imm)}) ${target}`;
  if (cls === 7n || cls === 4n) return (opc === 0xdcn || opc === 0xd4n || op > 0xc0n) ? '.bad' : `.alu ${cls === 7n} ${hex(op)} ${dst} (${src(opc, s, imm)})`;
  if (cls === 5n) {
    if (opc === 0x05n) return `.ja ${target}`;
    if (opc === 0x95n) return '.exit';
    if (opc === 0x85n && s === 1n) return `.call ${(BigInt(pc + 1) + imm) & M}`;
    if (opc === 0x85n && s === 0n) return `.syscall ${hex(imm32)}`;
    return bad ? '.bad' : `.jmp true ${hex(op)} ${dst} (${src(opc, s, imm)}) ${target}`;
  }
  if (opc === 0x18n) return `.lddw ${dst} ${hex(imm32 | (((W[pc + 1] ?? 0n) >> 32n) << 32n))}`;
  if (cls === 1n || cls === 2n || cls === 3n) {
    const width = opc & 0x18n, size = width === 0x18n ? 8 : width === 0n ? 4 : width === 8n ? 2 : 1;
    if ((opc & 0xe0n) !== 0x60n) return '.bad';
    if (cls === 1n) return `.load ${size} ${dst} ${s} ${hex(off)}`;
    return `.store ${size} ${dst} (${cls === 2n ? `.imm ${hex(imm)}` : `.reg ${s}`}) ${hex(off)}`;
  }
  return '.bad';
};
const insns = W.map((_, i) => decode(i));
const entry = Number((u64(24) - 0x100000000n) / 8n);
const mod = out.replace(/\/$/, '').replaceAll('/', '.');
const base = file.split('/').pop();

writeFileSync(`${out}/${name}.lean`, `import Spec.Sbpf

/-! ${base} (sha256 ${sha}, ${b.length} bytes): its ${count} instruction words, its constants and its entry
(scripts/built-gen.mjs; \`make check-built\` checks them against the file). \`${name}_insns.lean\` decodes them one
at a time. -/

namespace Spec.Built

def ${name} : Prog where
  code := #[${words.map((w, i) => (i % 4 === 0 ? '\n    ' : '') + w).join(', ')}]
  ro := ⟨#[${[...ro].join(', ')}]⟩
  entry := ${entry}

@[simp] theorem ${name}_entry : ${name}.entry = ${entry} := rfl

/-- The sha256 of the file these words were read from (checked against the file by \`make check-built\`). -/
def ${name}_sha256 : String := "${sha}"

end Spec.Built
`);

writeFileSync(`${out}/${name}_insns.lean`, `import Spec.Insns
import ${mod}.${name}

/-! Each instruction of ${base}, decoded one at a time for \`simp\` (scripts/built-gen.mjs; the kernel decodes each
word with \`Spec.decode\`, the generator's own decoding is only the right-hand side it has to agree with). -/

namespace Spec.Built

theorem ${name}_size : ${name}.code.size = ${count} := by decide +kernel

${insns.map((x, i) => `@[simp high] theorem ${name}_${i} : ${name}.insns.getD ${i} .bad = ${x} := by
  rw [insns_getD _ (by rw [${name}_size]; decide)]; decide +kernel`).join('\n')}

end Spec.Built
`);

// the decoded list, for other scripts (one instruction a line)
writeFileSync(`${out}/${name}.insns.txt`, insns.map((x, i) => `${i}: ${x}`).join('\n') + '\n');
console.log(`${base}: sha256 ${sha}, ${count} instructions, entry ${entry}, ${ro.length} bytes of constants`);
