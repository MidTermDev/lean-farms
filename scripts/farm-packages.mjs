#!/usr/bin/env node
// The reference farm's seven statements as statement packages, and the proof of each as a submission archive
// (DESIGN.md §9.10): what anyone listing a farm would upload, made from the files in farm/ without changing a
// definition.
//   node scripts/farm-packages.mjs OUT [PROGRAM_ID]     → OUT/P1 … P7 (packages), OUT/P1-solution … (archives)
//
// A package (the statement, by the sponsor):
//   Bounty.lean                       def Bounty.Target : Prop := FarmSafety.Pn (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter
//   Bounty/FarmSafety.lean, Bounty/FarmSafety/{Chain,Standard}.lean   the standard, as pinned (checker/standards/farm-safety-v1.1)
//   Bounty/LeanFarms/Program.lean     farm/LeanFarms/Program.lean, byte for byte: the source the statement is about
//   Bounty/LeanFarms/Adapter.lean     the adapter and the two functions it reads, each cut out of the farm's files
//                                     unchanged (accrueSpec, earnedSpec: farm/LeanFarms/Arith.lean; adapter: Model.lean)
//   program.so                        farm/build/lean_farms.so: the build this source compiles to. The statement is
//                                     about the SOURCE (ofSource); the build is pinned so that the page can say
//                                     whether the program on chain is that build. Nothing here proves the build.
// The four files other than Bounty.lean are the same in the seven packages: one adapter hash.
// An archive (the proof, by the prover): Solution.lean (`theorem Solution.target : Bounty.Target := LeanFarms.pN`)
// and Solution/*.lean, the farm's proof files with their imports renamed (LeanFarms.X → Solution.X) and the
// definitions that moved into the package cut out.
import { readFileSync, writeFileSync, mkdirSync, rmSync, readdirSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const [out, program = JSON.parse(readFileSync(join(root, 'devnet.json'), 'utf8')).programs.lean_farms] = process.argv.slice(2);
if (!out) { console.error('usage: node scripts/farm-packages.mjs OUT [PROGRAM_ID]'); process.exit(2); }
const rd = (...p) => readFileSync(join(root, ...p), 'utf8');
const put = (f, data) => { mkdirSync(dirname(f), { recursive: true }); writeFileSync(f, data); };

/** A declaration cut out of a file: from its doc comment to the blank line that ends it. Returns [block, rest]. */
function cut(src, start, name) {
  const a = src.indexOf(start);
  if (a < 0) throw new Error(`${name}: not found`);
  let b = src.indexOf('\n\n', a);
  b = b < 0 ? src.length : b + 2;
  return [src.slice(a, b), src.slice(0, a) + src.slice(b)];
}
const arith = rd('farm/LeanFarms/Arith.lean'), model = rd('farm/LeanFarms/Model.lean');
const [accrue, arith1] = cut(arith, '/-- The schedule brought up to slot `now`: the new `(last, acc, carry)`. -/\ndef accrueSpec', 'accrueSpec');
const [earned, arith2] = cut(arith1, (arith1.match(/(\/--(?:(?!-\/)[\s\S])*-\/\n)?def earnedSpec/) || [])[0] ?? 'def earnedSpec', 'earnedSpec');
const [adapter, model1] = cut(model, "/-- The farm's records, for the standard:", 'adapter');
if (!/^def adapter : Adapter where$/m.test(adapter)) throw new Error('adapter: the block cut from Model.lean is not the definition');

const adapterFile = `import Bounty.FarmSafety.Standard
import Bounty.LeanFarms.Program

/-!
The reference farm's adapter for the Farm Safety Standard v1.1: where the farm keeps its records, and what a position
is owed. Each definition below is cut, unchanged, out of the farm's files (\`accrueSpec\` and \`earnedSpec\` from
farm/LeanFarms/Arith.lean, \`adapter\` from farm/LeanFarms/Model.lean): they are what the statement reads, so they
are part of the statement.
-/

namespace LeanFarms

open LeanSVM Kit FarmSafety

${accrue}${earned}${adapter.trimEnd()}

end LeanFarms
`;

const std = join(root, 'checker/standards/farm-safety-v1.1');
const walk = (d, rel = '') => readdirSync(join(d, rel), { withFileTypes: true }).flatMap((e) => e.isDirectory() ? walk(d, join(rel, e.name)) : [join(rel, e.name)]);
const slots = JSON.parse(rd('checker/standards.json'))['farm-safety-v1.1'].slots;
const envName = JSON.parse(rd('checker/envs.json'))[0].name;

// the proof files, as an archive carries them
const proofFiles = {};
for (const n of readdirSync(join(root, 'farm/LeanFarms')).filter((f) => f.endsWith('.lean') && f !== 'Program.lean' && f !== 'Sanity.lean')) {
  let s = n === 'Arith.lean' ? 'import Bounty.LeanFarms.Adapter\n\n' + arith2 : n === 'Model.lean' ? model1 : rd('farm/LeanFarms', n);
  s = s.replace(/^import LeanFarms\.Program$/m, 'import Bounty.LeanFarms.Adapter').replace(/^import FarmSafety$/m, 'import Bounty.FarmSafety')
    .replace(/^import LeanFarms\./gm, 'import Solution.');
  proofFiles[n] = s;
}
/** The files a proof needs: `top` and what it imports, transitively. */
function closure(top) {
  const seen = new Set(), go = (n) => { if (seen.has(n)) return; seen.add(n); for (const m of proofFiles[n].matchAll(/^import Solution\.(\w+)$/gm)) go(m[1] + '.lean'); };
  go(top + '.lean');
  return [...seen].sort();
}

rmSync(out, { recursive: true, force: true });
for (const [slot, s] of Object.entries(slots)) {
  const n = slot.slice(1), dir = join(out, slot);
  for (const f of walk(std)) put(join(dir, f), readFileSync(join(std, f)));
  put(join(dir, 'Bounty/LeanFarms/Program.lean'), readFileSync(join(root, 'farm/LeanFarms/Program.lean')));
  put(join(dir, 'Bounty/LeanFarms/Adapter.lean'), adapterFile);
  put(join(dir, 'program.so'), readFileSync(join(root, 'farm/build/lean_farms.so')));
  put(join(dir, 'bounty.json'), JSON.stringify({ version: 1, env: envName, cluster: 'devnet', program, verify: null, campaign: 'Farm Safety Standard v1.1' }) + '\n');
  put(join(dir, 'Bounty.lean'), `import Bounty.FarmSafety
import Bounty.LeanFarms.Adapter

/-- Slot ${slot} of the Farm Safety Standard v1.1 (${s.title}), of the SOURCE of the Lean Farms reference farm
(\`LeanFarms.entrypoint\`, Bounty/LeanFarms/Program.lean) with the farm's adapter (Bounty/LeanFarms/Adapter.lean).
A statement about the Lean source: it says nothing of the compiled program by itself. -/
def Bounty.Target : Prop := FarmSafety.${slot} (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter
`);
  put(join(dir, 'README.md'), `# Lean Farms reference farm, source level: ${slot} ${s.title}

Slot ${slot} of the Farm Safety Standard v1.1, stated of the **Lean source** of the reference farm:

    FarmSafety.${slot} (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter

${s.text}

This is a source-level statement. \`program.so\` is the build that source compiles to (${readFileSync(join(root, 'farm/build/lean_farms.so')).length} bytes), pinned so
that the directory can compare it with the program on chain; that the build does what the source says is tested, not
proven, and this statement does not claim it. The standard's files (\`Bounty/FarmSafety*\`) are the pinned ones; what
they assume and what they leave out is in farm/standard/README.md of https://github.com/MidTermDev/lean-farms.
`);
  const top = slot === 'P4' ? 'Exit' : 'Safety', sol = join(out, `${slot}-solution`);
  for (const f of closure(top)) put(join(sol, 'Solution', f), proofFiles[f]);
  put(join(sol, 'Solution.lean'), `import Bounty\nimport Solution.${top}\n\ntheorem Solution.target : Bounty.Target := LeanFarms.p${n}\n`);
}
console.log(`${Object.keys(slots).length} packages and their proofs in ${out} (program ${program})`);
