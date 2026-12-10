// The strict front check of a program's bytes, and their decoding (DESIGN.md §3.12 "The decoder"). A record of the
// data-only path says "the slot holds of the program at this address", so the instructions the statement is about
// must be the ones the chain executes. The kit's generator (spec-gen.mjs) and `sbpfScan` read fixed offsets and
// check nothing; this module refuses every file that the chain's own loader for sBPF v3 would not load exactly so,
// and decodes the rest itself. Node, no dependencies.
//
// The rules are those of the strict ELF parser that Agave runs for sBPF v3 and later
// (solana-sbpf 0.24.0, src/elf.rs: `Executable::load` → `load_with_strict_parser`; the comments below name its
// conditions), which the Lean client's loader states the same way (leanClient lib/Solana/SbpfBase.lean,
// `loadStrict`). Where the two differ this module takes the stricter: Agave's parser wants e_machine EM_BPF (247)
// and the whole identification block, `loadStrict` also takes 263 and reads less of the header.
// test/elf.mjs compares this module with solana-sbpf itself (test/elf-oracle) on real programs and mutated files:
// each file is refused by both, or gives the same instruction bytes, read-only bytes and entry.
//
// Trailing zeros. An account holds a program followed by zeros. Every condition below is on header fields and on
// "this range lies inside the file", so if a file passes, the same file with more or fewer zeros after it either
// passes with the SAME ranges and bytes (the ranges lie inside both, and both are the same bytes up to the shorter
// length) or does not pass at all. A decoding is therefore a function of the bytes with trailing zeros trimmed,
// GIVEN that the check passed on the bytes as they are on chain: which is why the check is always run on the bytes
// as read, never on a trimmed copy (a file's last instruction word may itself end in zeros), while the decoding may
// be kept by the trimmed digest.
import { fileURLToPath } from 'node:url';
import { readFileSync } from 'node:fs';

const EHDR = 64, PHDR = 56, INSN = 8, PT_LOAD = 1, PF_X = 1, PF_R = 4, EM_BPF = 247;
const MM_RODATA_START = 0n, MM_BYTECODE_START = 1n << 32n, MM_REGION_SIZE = 1n << 32n;
// the system calls the kit's sBPF model knows (Murmur3 of their names: common.mjs sbpfScan's list)
export const MODELLED = new Set([0x207559bd, 0x5c2a3178, 0x52ba5096, 0x7ef088ca, 0x717cc4a3, 0x3770fb22, 0x5fdcde31, 0x11f49d86, 0xd56b5fe9, 0xa22b9c85]);

/** { ok: true, version: 3, text: Buffer, ro: Buffer, entry: pc, words: [hex], unmodelled: [hex hashes] } for a file
 * the strict sBPF v3 loader loads, with exactly what it loads; { ok: false, reason, version? } for any other. */
export function strictV3(b) {
  const no = (reason, extra = {}) => ({ ok: false, reason, ...extra });
  if (!Buffer.isBuffer(b)) b = Buffer.from(b);
  // Elf64::parse_file_header: the 64 header bytes are there
  if (b.length < EHDR) return no('shorter than an ELF header');
  const u16 = (o) => b.readUInt16LE(o), u32 = (o) => b.readUInt32LE(o), u64 = (o) => b.readBigUInt64LE(o);
  // get_sbpf_version: e_flags names the version; the kit's model is of version 3 only (load: enabled versions)
  const version = u32(48);
  if (b.readUInt32BE(0) !== 0x7f454c46) return no('not an ELF file (magic)');
  if (version !== 3) return no(`sBPF version ${version} (e_flags): the model is of version 3 only`, { version });
  const phnum = u16(56), tableEnd = EHDR + PHDR * phnum;
  // load_with_strict_parser, the file header: ei_class ELFCLASS64, ei_data ELFDATA2LSB, ei_version EV_CURRENT,
  // ei_osabi ELFOSABI_NONE, ei_abiversion 0, ei_pad zeros, e_machine EM_BPF, e_version EV_CURRENT, e_phoff = 64,
  // e_ehsize = 64, e_phentsize = 56, e_phnum ≠ 0, the program header table inside the file
  if (b[4] !== 2 || b[5] !== 1 || b[6] !== 1 || b[7] !== 0 || b[8] !== 0 || !b.subarray(9, 16).every((x) => x === 0)) return no('file header: identification block', { version });
  if (u16(18) !== EM_BPF || u32(20) !== 1 || u64(32) !== BigInt(EHDR) || u16(52) !== EHDR || u16(54) !== PHDR || phnum === 0 || tableEnd > b.length) return no('file header: machine, version or program header table', { version });
  // the expected program headers: read-only data (PF_R at address 0), optional, then bytecode (PF_X at 2^32)
  const hasRo = u32(EHDR + 4) === PF_R;
  if (hasRo && phnum < 2) return no('file header: a read-only segment and no bytecode segment', { version });
  const want = hasRo ? [[PF_R, MM_RODATA_START], [PF_X, MM_BYTECODE_START]] : [[PF_X, MM_BYTECODE_START]];
  let expected = BigInt(tableEnd);
  const len = BigInt(b.length), seg = [];
  for (let k = 0; k < want.length; k++) {
    const h = EHDR + PHDR * k, [flags, vaddr] = want[k];
    const offset = u64(h + 8), filesz = u64(h + 32), memsz = u64(h + 40);
    // p_type PT_LOAD, p_flags, p_offset = the end of what came before, inside the file, a multiple of 8;
    // p_vaddr = p_paddr = the region's start; p_filesz = p_memsz, inside the file, a multiple of 8, under 2^32
    if (u32(h) !== PT_LOAD || u32(h + 4) !== flags || offset !== expected || offset >= len || offset % BigInt(INSN) !== 0n || u64(h + 16) !== vaddr || u64(h + 24) !== vaddr
      || filesz !== memsz || filesz > len - offset || filesz % BigInt(INSN) !== 0n || memsz >= MM_REGION_SIZE) return no(`program header ${k}`, { version });
    expected += filesz;
    seg.push([Number(offset), Number(filesz)]);
  }
  const [textOff, textLen] = seg.at(-1), [roOff, roLen] = hasRo ? seg[0] : [tableEnd, 0];
  // the entry: e_entry + 7 inside the bytecode segment's addresses, e_entry a multiple of 8
  const entryAddr = u64(24);
  if (!(entryAddr + 7n >= MM_BYTECODE_START && entryAddr + 7n < MM_BYTECODE_START + BigInt(textLen)) || entryAddr % BigInt(INSN) !== 0n) return no('entry point outside the bytecode', { version });
  const text = b.subarray(textOff, textOff + textLen), ro = b.subarray(roOff, roOff + roLen);
  const words = [], unmodelled = new Set();
  for (let i = 0; i < textLen; i += INSN) {
    words.push('0x' + text.readBigUInt64LE(i).toString(16).padStart(16, '0'));
    // a call whose source register field is 0 is a system call, named by the hash in its immediate
    if (text[i] === 0x85 && (text[i + 1] >> 4) === 0 && !MODELLED.has(text.readUInt32LE(i + 4))) unmodelled.add('0x' + text.readUInt32LE(i + 4).toString(16));
  }
  return { ok: true, version, text: Buffer.from(text), ro: Buffer.from(ro), entry: Number((entryAddr - MM_BYTECODE_START) / BigInt(INSN)), words, unmodelled: [...unmodelled] };
}

/** May a statement of the data-only path be about these bytes? The strict check, and nothing the model lacks.
 * { ok, reason, flags: the preflight's flags for it, decode } */
export function modelled(bytes) {
  const d = strictV3(bytes);
  if (!d.ok) return { ok: false, reason: `not a program the model describes: ${d.reason}`, flags: [d.version != null && d.version !== 3 ? `NOT_SBPF_V3:${d.version}` : 'BAD_ELF'], decode: null };
  if (!d.words.length) return { ok: false, reason: 'not a program the model describes: no instructions', flags: ['BAD_ELF'], decode: null };
  if (d.unmodelled.length) return { ok: false, reason: `the program makes system calls the model does not know (${d.unmodelled.join(', ')})`, flags: [`UNMODELLED_SYSCALL:${d.unmodelled.join(',')}`], decode: d };
  return { ok: true, reason: '', flags: [], decode: d };
}

/** The decoding as a Lean definition: `Spec.Built.NAME`, the text the kit's generator writes for the definition
 * itself (scripts/spec-gen.mjs, up to its `entry` field; its lemmas about the definition are a prover's). Written
 * here from the strict decoding, so that what the checker elaborates never depends on a reader that checks nothing;
 * test/elf.mjs holds the two texts equal on every program both take. */
export function builtLean(d, name = 'prog') {
  return `import Spec.Sbpf

/-! program.so: the build the theorems about \`${name}\` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def ${name} : Prog where
  code := #[${d.words.map((w, i) => (i % 4 === 0 ? '\n    ' : '') + w).join(', ')}]
  ro := ⟨#[${[...d.ro].join(', ')}]⟩
  entry := ${d.entry}

end Spec.Built
`;
}
/** The definition's part of a file the kit's generator wrote (for the comparison with `builtLean`): its lines up
 * to the `entry` field, the file name in its comment made the same. */
export const defOf = (generated) => { const m = /^[\s\S]*?\n {2}entry := -?\d+\n/.exec(generated); return m ? m[0].replace(/^\/-! .*?: the build/m, '/-! program.so: the build') + '\nend Spec.Built\n' : null; };

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  // node elf.mjs FILE...: one JSON line per file, as test/elf-oracle prints for solana-sbpf
  const { createHash } = await import('node:crypto');
  const h = (x) => createHash('sha256').update(x).digest('hex');
  for (const f of process.argv.slice(2)) { const b = readFileSync(f), d = strictV3(b); console.log(JSON.stringify(d.ok ? { sha256: h(b), ok: true, text: h(d.text), text_len: d.text.length, ro: h(d.ro), ro_len: d.ro.length, entry: d.entry } : { sha256: h(b), ok: false, reason: d.reason })); }
}
