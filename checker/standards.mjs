// Standard statements (DESIGN.md §9.4): a statement is an instance of a standard's slot only if
//   (a) the package carries the standard's files, each byte for byte the pinned one (standards.json: path → sha256)
//       and nothing else under the standard's folder, and
//   (b) `Bounty.Target` is, as elaborated, an application of the slot's constant, declared by one of those pinned
//       files, to a program that is the generated `Spec.Built.prog` (the pinned build: level "bytecode") or, under
//       a standard that says so, a Lean source (level "source", which never counts towards the top tier).
// (a) is decided here on the package's bytes; (b) by checker code inside the sandbox (inside/Standard.lean), from
// the built library (which module declares a constant) and again from the export the kernels accepted (names).
// A package that only names itself after the standard gets no slot. Node, no dependencies.
//
// CLI: node standards.mjs pin ID DIR        pins DIR's .lean files as standard ID (DESIGN.md §9.4 "Pinning")
//      node standards.mjs carried PACKAGE   which standards a package (a .tar.gz or a folder) carries, file-wise
import { readFileSync, writeFileSync, mkdirSync, rmSync, existsSync } from 'node:fs';
import { join, basename, dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import * as C from './common.mjs';

export const configFile = () => process.env.LPM_STANDARDS || join(C.HERE, 'standards.json');
export const load = () => JSON.parse(readFileSync(configFile(), 'utf8'));
// a standard's files: its folder, and the root file beside it (Bounty/FarmSafety/…, Bounty/FarmSafety.lean)
const under = (dir, p) => p.startsWith(dir + '/') || p === dir + '.lean';
/** A package path as a module name's components: Bounty/A/B.lean → ["Bounty","A","B"]. */
const moduleOf = (p) => p.replace(/\.lean$/, '').split('/');
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

/** { named: [id], carried: [id] }: the standards whose folder the package has files in, and those of them whose
 * pinned files it carries exactly (every pinned file, identical; no other file in the folder). A standard with
 * no pinned file is carried by nothing. */
export function candidates(files, cfg = load()) {
  const named = [], carried = [];
  for (const [id, s] of Object.entries(cfg)) {
    const mine = files.filter((f) => under(s.dir, f.path));
    if (!mine.length) continue;
    named.push(id);
    const pinned = Object.entries(s.files || {});
    if (pinned.length && mine.length === pinned.length && pinned.every(([p, h]) => { const f = mine.find((x) => x.path === p); return f && C.hex(C.sha256(f.data)) === h; })) carried.push(id);
  }
  return { named, carried };
}

const argSame = (a, b) => same(a?.const ?? null, b?.const ?? null) && !a?.app === !b?.app &&
  (!a?.app || (same(a.app.head, b.app.head) && a.app.args?.length === b.app.args?.length && a.app.args.every((x, i) => same(x.const, b.app.args[i].const))));
const pinnedModule = (s, m) => Object.keys(s.files).some((p) => same(moduleOf(p), m));

/** { slot, level } when the statement is an instance of a slot of standard `s`, or null. `built` is
 * inside/Standard.lean's report from the built library, `exported` its report from the kernel-checked export;
 * `pinsBuild`: the package has a program.so (so `Spec.Built.prog` is the generated definition of module
 * Bounty.Built). The level says what the slot is applied to, and only "bytecode" can count towards the top tier:
 *   a standard whose slots take the program itself (no `build.of`): "bytecode" when the package pins a build (the
 *     build argument must then be the generated `Spec.Built.prog`), "model" otherwise;
 *   a standard whose slots take a semantics (`build.of`, `build.source`, both declared by its pinned files):
 *     "bytecode" when the argument is `of` applied to the generated `Spec.Built.prog` and to nothing else, and the
 *     package pins the build; "source" when it is `source` applied to one term (a Lean entrypoint: the statement
 *     is then about that source, whatever build the package pins beside it); anything else is no slot. */
export function slotOf(s, built, exported, pinsBuild) {
  if (!built?.head || !exported?.head || !same(built.head, exported.head)) return null;
  const slot = Object.entries(s.slots).find(([, v]) => same(v.const.split('.'), built.head))?.[0];
  if (!slot) return null;
  // declared by a pinned file, not by some other module that took the name
  if (!pinnedModule(s, built.head_module)) return null;
  if (!Array.isArray(built.args) || !Array.isArray(exported.args) || built.args.length !== exported.args.length) return null;
  if (s.arity != null && built.args.length !== s.arity) return null;
  if (!built.args.every((a, i) => argSame(a, exported.args[i]))) return null;
  const a = built.args[s.build.arg], want = s.build.const.split('.');
  const isBuild = (x) => !!x && same(x.const, want) && same(x.module, ['Bounty', 'Built']);
  if (!s.build.of) {
    if (pinsBuild && !isBuild(a)) return null;
    return { slot, level: pinsBuild ? 'bytecode' : 'model' };
  }
  const app = a?.app;
  if (!app || !Array.isArray(app.args) || app.args.length !== 1 || !pinnedModule(s, app.head_module)) return null;
  if (same(app.head, s.build.of.split('.'))) return pinsBuild && isBuild(app.args[0]) ? { slot, level: 'bytecode' } : null;
  if (s.build.source && same(app.head, s.build.source.split('.'))) return { slot, level: 'source' };
  return null;
}

/** The hash of a standard statement's instantiation, its "adapter" (which account is the vault, how a position is
 * read: everything the protocol supplies around the standard's own definition): sha256 over the slot's arguments
 * other than the build (each the name of a constant and the module that declares it) and the package's Lean files
 * that are neither the standard's nor generated. Two statements with the same hash apply their slots to the same
 * named constants, defined by the same files: the same adapter. Bounty.lean, which differs from slot to slot (it
 * names the slot), is left out when every argument is a constant declared in another file; an argument written in
 * place, or declared by Bounty.lean itself, puts Bounty.lean in, and the hash is then that statement's alone.
 * Under a standard whose slots take a semantics, the program argument is left out when it is the build, and at
 * source level it is the entrypoint's constant (named, with its module, like the other arguments). */
export function adapterHash(s, files, built, pinsBuild, level = null) {
  const args = built.args.flatMap((a, i) => i !== s.build.arg ? [a] : s.build.of ? (level === 'source' ? [a.app.args[0]] : []) : pinsBuild ? [] : [a]);
  const inPlace = args.some((a) => !a.const || !a.module || same(a.module, ['Bounty']));
  const mine = files.filter((f) => f.path.endsWith('.lean') && !(f.path in s.files) && f.path !== 'Bounty/Built.lean' && (inPlace || f.path !== 'Bounty.lean'))
    .map((f) => [f.path, C.hex(C.sha256(f.data))]).sort((a, b) => Buffer.compare(Buffer.from(a[0]), Buffer.from(b[0])));
  return C.hex(C.sha256(Buffer.from(JSON.stringify({ args: args.map((a) => [a.const, a.module]), files: mine }))));
}

// ---- CLI ----
if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [cmd, a, b] = process.argv.slice(2);
  try {
    if (cmd === 'carried') { const r = candidates(C.readPackage(a)); console.log(JSON.stringify(r)); process.exit(r.carried.length ? 0 : 1); }
    else if (cmd === 'pin' && a && b) {
      const cfg = load(), s = cfg[a] ?? C.fail(`no standard ${a} in ${configFile()}`);
      const root = basename(resolve(b)), prefix = `Bounty/${root}`;
      if (!/^[A-Za-z0-9_]+$/.test(root)) C.fail(`folder name ${root}: letters, digits, _`);
      // the files as a package carries them: Bounty/<Root>/…, importing each other as Bounty.<Root>.…
      const esc = root.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
      // (the folder's files, and the root file beside the folder if there is one: DIR.lean → Bounty/<Root>.lean)
      const src = C.dirFiles(resolve(b)).filter((f) => f.path.endsWith('.lean')).map((f) => ({ path: `${prefix}/${f.path}`, data: f.data }));
      if (existsSync(resolve(b) + '.lean')) src.push({ path: `${prefix}.lean`, data: readFileSync(resolve(b) + '.lean') });
      const files = src.map((f) => ({ path: f.path,
        data: Buffer.from(f.data.toString('utf8').replace(new RegExp(`^(\\s*(?:public\\s+)?import\\s+)${esc}(?=[.\\s]|$)`, 'gm'), `$1Bounty.${root}`)) }));
      if (!files.length) C.fail(`no .lean file in ${b}`);
      for (const f of files) if (!/^Bounty(\/[A-Za-z0-9_]+)*\.lean$/.test(f.path)) C.fail(`${f.path}: not a path a package may hold`);
      const errs = C.lintFiles(files);
      if (errs.length) C.fail(`the statement lint (DESIGN.md §3.2) refuses these files; a package carrying them would be refused:\n  ${errs.join('\n  ')}`);
      // closed under imports: a pinned file imports the environment's modules and pinned files only
      const mods = new Set(files.map((f) => moduleOf(f.path).join('.')));
      for (const f of files) for (const m of f.data.toString('utf8').matchAll(/^\s*import\s+(Bounty[^\s]*)/gm))
        if (!mods.has(m[1])) C.fail(`${f.path} imports ${m[1]}, which is not one of the pinned files`);
      const dest = join(C.HERE, 'standards', a);
      rmSync(dest, { recursive: true, force: true });
      for (const f of files) { mkdirSync(dirname(join(dest, f.path)), { recursive: true }); writeFileSync(join(dest, f.path), f.data); }
      s.dir = prefix;
      s.files = Object.fromEntries(files.map((f) => [f.path, C.hex(C.sha256(f.data))]).sort());
      writeFileSync(configFile(), JSON.stringify(cfg, null, 1) + '\n');
      console.log(`pinned ${files.length} files of ${a} (copies, as a package carries them, in ${dest}):`);
      for (const [p, h] of Object.entries(s.files)) console.log(`  ${h}  ${p}`);
      console.log(`slots: ${Object.entries(s.slots).map(([k, v]) => `${k} = ${v.const}`).join(', ')}; build argument ${s.build.arg} = ${s.build.of ? `${s.build.of} ${s.build.const} (bytecode) or ${s.build.source} … (source level)` : s.build.const}` + (s.arity != null ? `; ${s.arity} arguments` : ''));
      console.log('check that these names and the build argument are the standard\'s, then commit standards.json and standards/.');
    } else { console.error('usage: node standards.mjs pin ID DIR | carried PACKAGE'); process.exit(2); }
  } catch (e) { console.error(`error: ${e.message}`); process.exit(1); }
}
