// node test/bind.mjs
// The binding program (inside/bind.mjs, DESIGN.md §3.12) on real exports and on crafted ones: no Docker, no Lean,
// no network. The fixtures (test/fixtures, made by fixtures/gen.sh in the checker environment) are exports of the
// stand-in standard demo-sem-v0, whose slot S1 is provable of a build: an honest proof, attacks a Lean build can
// produce (src/Cases), and here, by editing records, attacks no Lean build produces. Every attack must be refused
// or get no slot, for the reason expected; the honest ones must bind. Exit 1 on any difference.
import { readFileSync, writeFileSync, mkdtempSync, rmSync, openSync, closeSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { tmpdir } from 'node:os';
import { gunzipSync, gzipSync } from 'node:zlib';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';
import * as B from '../inside/bind.mjs';
import { craft } from './craft.mjs';

const here = dirname(fileURLToPath(import.meta.url)), fx = join(here, 'fixtures'), tmp = mkdtempSync(join(tmpdir(), 'lpm-bind-'));
const std = JSON.parse(readFileSync(join(here, '..', 'corpus', 'standards.json'), 'utf8'))['demo-sem-v0'];
std.adapter = 'DemoSem.Adapter';
let failed = 0, n = 0;
const ok = (name, cond, detail = '') => { n++; if (!cond) failed++; console.log(`${cond ? 'ok  ' : 'FAIL'} ${name}${cond ? '' : `   ${detail}`}`); };

// ---- tables: the small trusted table (a fixture), and the build's, made here from our export of the decoding ----
writeFileSync(join(tmp, 'trusted.table'), gunzipSync(readFileSync(join(fx, 'demo-trusted.table.gz'))));
const trusted = B.loadTable(join(tmp, 'trusted.table'));
const builtText = B.tableOf(await B.read(join(fx, 'demo-built.ndjson.gz')), trusted);
writeFileSync(join(tmp, 'built.table'), builtText);
const built = B.loadTable(join(tmp, 'built.table'));
// (against a standard's whole-environment table it holds Spec.Built.prog alone: test/data.mjs; this small table lacks two core names)
ok('the build\'s table holds the decoding, and what the trusted table has is left out', built.map.size <= 3 && built.map.has(B.nameHashOf(['Spec', 'Built', 'prog']).toString('latin1')) && !built.map.has(B.nameHashOf(['Nat']).toString('latin1')), `${built.map.size} entries`);

/** Bind a file: { ok, reason, ... } as the CLI prints it. */
async function bind(file, { allowSource = false, withBuilt = true, norm = null, maxBytes } = {}) {
  let fd = null;
  try {
    if (norm) fd = openSync(norm, 'w');
    const x = await B.read(file, { norm: fd, ...(maxBytes && { maxBytes }) });
    return { ok: true, reason: '', ...B.bind(x, { trusted, built: withBuilt ? built : null, std, allowSource }), norm_sha256: x.normSha256 };
  } catch (e) { if (e.constructor.name !== 'Refuse') throw e; return { ok: false, reason: e.message }; } finally { if (fd !== null) closeSync(fd); }
}
const refused = async (name, file, why, opt) => { const r = await bind(file, opt); ok(`refused: ${name}`, !r.ok && why.test(r.reason), r.ok ? `BOUND slot ${r.slot}` : r.reason); };
const fixture = (c) => join(fx, `${c}.ndjson.gz`);

// ---- the honest proof ----
const honestNorm = join(tmp, 'honest.norm');
const honest = await bind(fixture('demo-proof'), { norm: honestNorm });
ok('honest: bound to S1 of the bytes, through Bounty.Target', honest.ok && honest.slot === 'S1' && honest.level === 'bytecode' && honest.via === 'Bounty.Target' && honest.program === 'Spec.Built.prog', JSON.stringify(honest).slice(0, 300));
const plain = gunzipSync(readFileSync(fixture('demo-proof')));
ok('honest: the normal form is the exporter\'s own bytes', readFileSync(honestNorm).equals(plain));
ok('honest: the adapter is rendered from the kernel term', /def Demo\.adapter : DemoSem\.Adapter :=\n {2}DemoSem\.Adapter\.mk /.test(honest.adapter_text) && honest.adapter_term === 'Demo.adapter', honest.adapter_text);
{
  const x = await B.read(fixture('demo-adapter'));
  const a = B.bindAdapter(x, 'Demo.adapter', { trusted, std });
  ok('a sponsor\'s export of the adapter alone has the same adapter hash', a.adapter === honest.adapter, `${a.adapter} ${honest.adapter}`);
  let r = ''; try { B.bindAdapter(x, 'DemoSem.Adapter', { trusted, std }); } catch (e) { r = e.message; }
  ok('refused: a constant that is not an adapter, as the adapter', /is not a definition|does not have the type/.test(r), r);
}
for (const [c, check, what] of [
  ['case-Direct', (r) => r.ok && r.slot === 'S1' && r.via === 'direct' && r.adapter === honest.adapter, 'the theorem\'s type is the slot itself: bound, the same adapter'],
  ['case-Inline', (r) => r.ok && r.slot === 'S1' && r.adapter !== honest.adapter && r.adapter_declarations.length === 0, 'the adapter written in place: bound, a hash of its own'],
  ['case-ImplementedBy', (r) => r.ok && r.adapter !== honest.adapter && r.adapter_declarations.some((d) => d.name === 'Demo.slow') && !r.adapter_declarations.some((d) => d.name === 'Demo.fast'), 'implemented_by: bound; the hash covers the definition the kernel sees, not the replacement'],
]) { const r = await bind(fixture(c)); ok(`honest: ${what}`, check(r), JSON.stringify(r).slice(0, 400)); }

// ---- attacks a Lean build can produce (fixtures/src/Cases) ----
await refused('sorry', fixture('case-Sorry'), /an axiom other than propext, Classical\.choice and Quot\.sound: sorryAx/);
await refused('the statement as an axiom', fixture('case-Axiom'), /an axiom other than .*Demo\.cheat/);
await refused('native_decide', fixture('case-Native'), /an axiom other than|native evaluation/);
await refused('a slot of the same last names in another namespace', fixture('case-Shadow'), /head, Fake\.DemoSem\.S1, is not a slot/);
await refused('a one-component name that reads like the slot\'s', fixture('case-Quoted'), /head, «DemoSem\.S1», is not a slot/);
await refused('the slot inside a larger statement', fixture('case-Wrap'), /head, Or, is not a slot/);
await refused('ofBuild of a program of the prover\'s own', fixture('case-FakeBuild'), /the program is not DemoSem\.ofBuild Spec\.Built\.prog/);
await refused('a function of the prover\'s own in ofBuild\'s place', fixture('case-OwnOf'), /the program is not the standard's ofBuild/);
await refused('a statement about a Lean source', fixture('case-Source'), /ofSource.*bytes on chain only/);
{ const r = await bind(fixture('case-Source'), { allowSource: true }); ok('under the test flag a source statement binds, at source level', r.ok && r.level === 'source' && r.slot === 'S1', JSON.stringify(r).slice(0, 200)); }
await refused('an adapter that reads an opaque constant', fixture('case-OpaqueAdapter'), /the adapter depends on an opaque constant.*Demo\.hidden/);
await refused('an adapter that reads a partial function', fixture('case-PartialAdapter'), /the adapter depends on an opaque constant.*Demo\.loop/);
await refused('a theorem with a universe parameter', fixture('case-Universe'), /Solution\.target has universe parameters/);
await refused('no trusted decoding of the program given', fixture('demo-proof'), /no trusted decoding/, { withBuilt: false });

// ---- attacks no Lean build produces: records edited by hand ----
// The honest export edited as records (test/craft.mjs): a declaration is changed where it stands, new names and
// expressions are written before their first use, as the exporter writes them, so that what an edit did not
// touch stays well formed.
function edit(fn, base = plain) {
  return craft(base, (m) => fn({
    decl: (_kind, name) => m.decl(name).d, take: (_kind, name) => m.drop(name).d, drop: (_kind, name) => { m.drop(name); }, block: (name) => m.decl(name).block,
    add: (o) => { m.decls.push(o); }, name: (d) => m.name(d), idx: (d) => m.find(d), expr: (o) => m.expr(o), level: (o) => m.level(o), at: (i) => m.exprs[i], line: (name) => m.decl(name).line, rename: (x, y) => m.rename(x, y),
  }));
}
// The honest export edited as lines: for files that are not well formed. `fn(lines, n)`: the parsed lines in the
// file's order (to change, remove, or add to), and how many names, levels and expressions there are.
function lineEdit(fn) {
  const L = plain.toString('utf8').split('\n').filter(Boolean).map((l) => JSON.parse(l));
  fn(L, { names: L.filter((x) => 'in' in x).length, levels: L.filter((x) => 'il' in x).length, exprs: L.filter((x) => 'ie' in x).length });
  return L.map((o) => (typeof o === 'string' ? o : JSON.stringify(o))).join('\n') + '\n';
}
let k = 0;
const file = (text) => { const f = join(tmp, `c${k++}.ndjson`); writeFileSync(f, text); return f; };
const crafted = async (name, why, fn, opt) => refused(name, file(typeof fn === 'function' ? edit(fn) : fn), why, opt);
const thm = (E) => E.decl('thm', 'Solution.target'), target = (E) => E.decl('def', 'Bounty.Target');
const anyProp = (E) => E.expr({ sort: 0 });

ok('an edit that changes nothing still binds (the editing tool itself)', (await bind(file(edit(() => {})))).ok);

// declarations with the same name but other bodies; omitted and repeated declarations
await crafted('the slot redefined (same name, another body)', /DemoSem\.S1 is not the pinned environment's declaration/, (E) => { const d = E.decl('def', 'DemoSem.S1'); d.value = d.type; });
await crafted('ofBuild redefined', /DemoSem\.ofBuild is not the pinned environment's declaration/, (E) => { const d = E.decl('def', 'DemoSem.ofBuild'); d.hints = 'abbrev'; });
await crafted('the decoding redefined (another program under the build\'s name)', /Spec\.Built\.prog is not the pinned build's declaration/, (E) => { const d = E.decl('def', 'Spec.Built.prog'); d.value = E.expr({ app: { fn: d.value, arg: d.value } }); });
await crafted('a core definition redefined (Nat.add)', /Nat\.add is not the pinned environment's declaration/, (E) => { const d = E.decl('def', 'Nat.add'); d.value = d.type; });
await crafted('a core inductive type with another flag (Nat as not recursive)', /Nat is not the pinned environment's declaration/, (E) => { E.block('Nat').types[0].isRec = false; });
await crafted('a core inductive type with its constructors in another order', /not self-contained: Nat/, (E) => { E.block('Nat').types[0].ctors.reverse(); });
await crafted('a core constructor with another type', /Nat\.zero is not the pinned environment's declaration/, (E) => { const b = E.block('Nat'); b.ctors[0].type = b.ctors[1].type; });
await crafted('a recursor with another rule', /Nat\.rec is not the pinned environment's declaration/, (E) => { const b = E.block('Nat'); b.recs[0].rules.reverse(); });
await crafted('propext with another type', /propext is not the pinned environment's declaration|an axiom other/, (E) => { E.add({ axiom: { isUnsafe: false, levelParams: [], name: E.name('propext'), type: anyProp(E) } }); });
await crafted('a new axiom', /an axiom other than .*Demo\.evil/, (E) => { E.add({ axiom: { isUnsafe: false, levelParams: [], name: E.name('Demo.evil'), type: anyProp(E) } }); });
await crafted('the theorem as an axiom', /an axiom other than .*Solution\.target/, (E) => { const t = E.take('thm', 'Solution.target'); E.add({ axiom: { isUnsafe: false, levelParams: [], name: t.name, type: t.type } }); });
await crafted('a declaration left out (the standard\'s ofBuild)', /(not declared in the export|used before it is declared): DemoSem\.ofBuild/, (E) => E.drop('def', 'DemoSem.ofBuild'));
await crafted('a declaration left out (a core type)', /(not declared in the export|used before it is declared): Nat/, (E) => E.drop('inductive', 'Nat'));
await crafted('a declaration given twice', /declared twice: Demo\.adapter/, (E) => { const d = E.decl('def', 'Demo.adapter'); E.add({ def: { ...d } }); });
await crafted('a constructor declared again as a definition', /declared twice: Nat\.zero/, (E) => { E.add({ def: { all: [E.idx('Nat.zero')], hints: 'abbrev', levelParams: [], name: E.idx('Nat.zero'), safety: 'safe', type: anyProp(E), value: anyProp(E) } }); });

{
  // a file that is consistent in itself, so that a kernel alone accepts it: the slot's own name, declared by the
  // stranger as `True`, and a trivial proof. (Made from the Shadow case: its namespace `Fake` is taken away, so
  // that `Fake.DemoSem.S1` is `DemoSem.S1`.) Only the comparison with the trusted table stops it.
  const shadow = gunzipSync(readFileSync(fixture('case-Shadow')));
  const t = edit((E) => E.rename('Fake.DemoSem.S1', 'DemoSem.S1'), shadow);
  await refused('the slot\'s name declared by the stranger as True, with a trivial proof (a file a kernel alone accepts)', file(t), /DemoSem\.S1 is not the pinned environment's declaration/);
}
// inductive blocks whose lists name something outside the block (a replay builds the kernel's declaration from them)
await crafted('an inductive type that lists a pinned type as a member of its block', /an inductive block that is not self-contained: DemoSem\.Adapter/, (E) => { E.block('DemoSem.Adapter').types[0].all.push(E.idx('Nat')); });
await crafted('an inductive type whose constructor list names a record that is not its constructor (the theorem)', /an inductive block that is not self-contained/, (E) => { E.block('DemoSem.Adapter').types[0].ctors.push(E.idx('Solution.target')); });
await crafted('a constructor that names a type of another block', /a constructor of a type outside its block|not self-contained/, (E) => { E.block('DemoSem.Adapter').ctors[0].induct = E.idx('Nat'); });
await crafted('a recursor that lists types outside its block', /a recursor of types outside its block|is not the pinned/, (E) => { const b = E.block('DemoSem.Adapter'); if (!b.recs.length) throw new Error('no recursor in the fixture'); b.recs[0].all = [E.idx('Nat')]; });

// a record that misdescribes its declaration (rule 14): on the proof with types of its own (fixtures/src/Cases/OwnTypes)
{
  const own = gunzipSync(readFileSync(fixture('case-OwnTypes')));
  ok('honest: a proof that declares a structure and a recursive type of its own binds', (await bind(file(edit(() => {}, own)))).ok);
  const mis = async (name, why, fn) => refused(name, file(edit(fn, own)), why);
  const T = (E) => E.block('Demo.Tree'), type = (E) => T(E).types[0], ctor = (E, n) => T(E).ctors.find((c) => c.name === E.idx(n)), rec = (E) => T(E).recs[0];
  await mis('a type declared reflexive that is not (neither kernel reads the flag)', /misdescribes its declaration: Demo\.Tree: declared reflexive/, (E) => { type(E).isReflexive = true; });
  await mis('a recursive type declared not recursive', /Demo\.Tree: declared not recursive/, (E) => { type(E).isRec = false; });
  await mis('a type declared with an index it does not have', /declared with 1 indices, its type has 0/, (E) => { type(E).numIndices = 1; });
  await mis('a type declared with a nested occurrence it does not have', /declared with 1 nested occurrences/, (E) => { type(E).numNested = 1; });
  await mis('a type declared with a parameter it does not have', /indices|parameters/, (E) => { type(E).numParams = 1; });
  await mis('a constructor declared with a field more', /Demo\.Tree\.node: declared with 0 parameters and 3 fields/, (E) => { ctor(E, 'Demo.Tree.node').numFields = 3; });
  await mis('two constructors with their indices exchanged', /declared as constructor 1, which it is not/, (E) => { ctor(E, 'Demo.Tree.leaf').cidx = 1; ctor(E, 'Demo.Tree.node').cidx = 0; });
  await mis('a recursor declared with K', /Demo\.Tree\.rec: declared with K/, (E) => { rec(E).k = true; });
  await mis('a recursor with a motive more', /counts of parameters, indices, motives or minor premises/, (E) => { rec(E).numMotives = 2; });
  await mis('a recursor with a minor premise more', /counts of parameters/, (E) => { rec(E).numMinors = 3; });
  await mis('a recursor rule with a field more', /its rules are not one a constructor/, (E) => { rec(E).rules[1].nfields = 3; });
  await mis('a recursor with a rule left out', /its rules are not one a constructor/, (E) => { rec(E).rules.pop(); });
  await mis('a recursor under another name than T.rec', /not T\.rec for a type T of its block|used before it is declared: Demo\.Tree\.rec/, (E) => { rec(E).name = E.name('Demo.Tree.recOn2'); });
  await mis('a constructor with other universe parameters than its type', /other universe parameters than its type|do not share/, (E) => { ctor(E, 'Demo.Tree.leaf').levelParams = [E.name('u')]; });
  await mis('a definition whose block list does not hold its own name', /its block list does not hold its own name/, (E) => { E.decl('def', 'Demo.Tree.size').all = [E.idx('Nat.add')]; });
}
// unsafe, partial, opaque, quotients, names a kernel treats specially
await crafted('an unsafe definition', /not safe \(unsafe\)/, (E) => { E.decl('def', 'Demo.adapter').safety = 'unsafe'; });
await crafted('a partial definition', /not safe \(partial\)/, (E) => { E.decl('def', 'Demo.adapter').safety = 'partial'; });
await crafted('an unsafe inductive type', /an unsafe declaration/, (E) => { E.block('DemoSem.Adapter').types[0].isUnsafe = true; });
await crafted('an unsafe opaque constant', /an unsafe declaration/, (E) => { const p = anyProp(E); E.add({ opaque: { all: [], isUnsafe: true, levelParams: [], name: E.name('Demo.o'), type: p, value: p } }); });
await crafted('a quotient declaration of the stranger\'s', /a quotient declaration that is not the pinned one/, (E) => { E.add({ quot: { kind: 'type', levelParams: [], name: E.name('Demo.Q'), type: anyProp(E) } }); });
await crafted('a name some kernel treats specially and the environment does not declare (String.data)', /declares String\.data, a name a kernel gives a meaning/, (E) => { const p = anyProp(E); E.add({ def: { all: [], hints: 'abbrev', levelParams: [], name: E.name('String.data'), safety: 'safe', type: p, value: p } }); });
await crafted('Lean.reduceBool declared (native evaluation)', /depends on Lean\.reduceBool/, (E) => { const p = anyProp(E); E.add({ def: { all: [], hints: 'abbrev', levelParams: [], name: E.name('Lean.reduceBool'), safety: 'safe', type: p, value: p } }); });
await crafted('the adapter made opaque', /the adapter depends on an opaque constant/, (E) => { const l = E.line('Demo.adapter'), d = l.def; delete l.def; l.opaque = { all: d.all, isUnsafe: false, levelParams: [], name: d.name, type: d.type, value: d.value }; });

// the theorem and the statement's shape
await crafted('no Solution.target', /no declaration Solution\.target/, (E) => E.drop('thm', 'Solution.target'));
await crafted('Solution.target as a definition', /Solution\.target is not a theorem/, (E) => { const t = E.take('thm', 'Solution.target'); E.add({ def: { all: t.all, hints: 'abbrev', levelParams: [], name: t.name, safety: 'safe', type: t.type, value: t.value } }); });
await crafted('Solution.target as an opaque constant', /Solution\.target is not a theorem/, (E) => { const t = E.take('thm', 'Solution.target'); E.add({ opaque: { all: t.all, isUnsafe: false, levelParams: [], name: t.name, type: t.type, value: t.value } }); });
await crafted('the theorem under a one-component name «Solution.target»', /no declaration Solution\.target/, (E) => { const t = thm(E); t.name = E.name(['Solution.target']); t.all = [t.name]; });
await crafted('a theorem of another proposition (True) under the name', /not a slot applied|not a slot of the standard/, (E) => { const t = thm(E); t.type = E.expr({ const: { name: E.name('True'), us: [] } }); });
await crafted('Bounty.Target as an opaque constant', /Bounty\.Target is not a definition/, (E) => { const l = E.line('Bounty.Target'), d = l.def; delete l.def; l.opaque = { all: d.all, isUnsafe: false, levelParams: [], name: d.name, type: d.type, value: d.value }; });
await crafted('Bounty.Target with a universe parameter', /Bounty\.Target is not a definition without universe parameters/, (E) => { target(E).levelParams = [E.name('u')]; });
await crafted('the slot applied to one argument', /not a slot applied to a program and an adapter/, (E) => { const d = target(E); const app = E.at(d.value).app; d.value = app.fn; });
await crafted('the slot applied to three arguments', /is not a slot of the standard|not a slot applied/, (E) => { const d = target(E); const app = E.at(d.value).app; d.value = E.expr({ app: { fn: d.value, arg: app.arg } }); });
await crafted('the slot\'s constant with a universe level', /the slot is not the pinned standard's constant/, (E) => {
  const d = target(E), app = E.at(d.value).app, app2 = E.at(app.fn).app, head = E.at(app2.fn).const;
  const h = E.expr({ const: { name: head.name, us: [0] } }); d.value = E.expr({ app: { fn: E.expr({ app: { fn: h, arg: app2.arg } }), arg: app.arg } });
});
await crafted('ofBuild applied to the build and to something more', /the program is not/, (E) => {
  const d = target(E), app = E.at(d.value).app, app2 = E.at(app.fn).app;
  d.value = E.expr({ app: { fn: E.expr({ app: { fn: app2.fn, arg: E.expr({ app: { fn: app2.arg, arg: app.arg } }) } }), arg: app.arg } });
});
await crafted('a statement with a loose bound variable', /loose bound variable/, (E) => { const d = target(E), app = E.at(d.value).app; d.value = E.expr({ app: { fn: app.fn, arg: E.expr({ bvar: 0 }) } }); });
await crafted('a pinned name used as Bounty.Target', /is not a slot|Bounty\.Target is a pinned name|not a slot applied/, (E) => { thm(E).type = E.expr({ const: { name: E.idx('DemoSem.Adapter'), us: [] } }); });
{
  // the adapter's hash follows the adapter's content: another body under the same name is another adapter
  const r = await bind(file(edit((E) => { const d = E.decl('def', 'Demo.adapter'); d.hints = 'abbrev'; })));
  ok('another body under the adapter\'s name is another adapter hash', r.ok && r.adapter !== honest.adapter, JSON.stringify(r).slice(0, 200));
}

// malformed files, and files made to exhaust or to confuse a reader
const text = plain.toString('utf8'), first = text.indexOf('\n') + 1;
const bs = String.fromCharCode(92);
await crafted('empty', /empty/, '');
await crafted('not JSON', /line 2: not JSON/, text.slice(0, first) + '{"in":1,"str":{"pre":0,"str":"Nat"}\n');
await crafted('the last line does not end', /the last line does not end/, text.slice(0, -1));
await crafted('no meta record', /the first line is not the export's meta record/, text.slice(first));
await crafted('another format version', /export format/, text.replace('"format":{"version":"3.1.0"}', '"format":{"version":"4.0.0"}'));
await crafted('another toolchain', /another toolchain than the pinned one/, text.replace('"version":"4.36.0"', '"version":"4.37.0"'));
await crafted('an unknown record', /unknown record/, text + '{"instance":{"name":1}}\n');
await crafted('an mdata record', /expression: unknown kind \(mdata\)/, lineEdit((L, n) => { L.push({ ie: n.exprs, mdata: { data: {}, expr: 0 } }); }));
await crafted('a record with a key too many', /name: \{pre, str\}/, lineEdit((L) => { L.find((x) => x.in === 1).str.extra = 1; }));
await crafted('a record with a key missing', /thm: \{all, levelParams, name, type, value\}/, lineEdit((L) => { delete L.findLast((x) => x.thm).thm.all; }));
await crafted('a name written twice (Lean\'s reader takes it, nanoda\'s does not)', /a name: written twice/, lineEdit((L, n) => { const o = L.find((x) => x.in === 3); L.push({ in: n.names + 1, ...(o.str ? { str: o.str } : { num: o.num }) }); }));
await crafted('a universe level written twice', /a level: written twice/, lineEdit((L, n) => { L.push({ il: n.levels + 1, succ: 0 }); }));
await crafted('an expression written twice (Lean\'s reader takes it, nanoda\'s does not)', /an expression written twice \(records 0 and \d+\)/, lineEdit((L, n) => { const { ie, ...r } = L.find((x) => x.ie === 0); void ie; L.push({ ...r, ie: n.exprs }); }));
await crafted('an expression written twice up to the name of its binder', /an expression written twice/, lineEdit((L, n) => { const o = L.find((x) => x.lam); L.push({ ie: n.exprs, lam: { ...o.lam, name: 1, binderInfo: 'implicit' } }); }));
await crafted('a declaration written after one that uses it (Lean\'s replay sorts them, nanoda checks in the file\'s order)', /used before it is declared: Bounty\.Target/, lineEdit((L) => { const i = L.findIndex((x) => x.def && L.some((y) => y.const?.name === x.def.name && L.findLast((z) => z.thm).thm.type === y.ie)); L.push(L.splice(i, 1)[0]); }));
await crafted('an index as a string', /name index 1: expected 1|name index/, text.replace('{"in":1,', '{"in":"1",'));
await crafted('an index left out (not dense)', /expression index \d+: expected \d+/, lineEdit((L) => { L.splice(L.findIndex((o) => o.ie === 7), 1); }));
await crafted('a record that names a later one', /no such expression/, lineEdit((L) => { L.find((x) => x.app).app.arg = 99999999; }));
await crafted('a negative index', /no such expression|a number/, lineEdit((L) => { L.find((x) => x.app).app.arg = -1; }));
await crafted('a fractional index', /no such expression/, lineEdit((L) => { L.find((x) => x.app).app.arg = 0.5; }));
await crafted('a number beyond exact integers', /bvar: a number/, lineEdit((L, n) => { L.push({ bvar: 2 ** 60, ie: n.exprs }); }));
await crafted('a numeral that is not decimal digits', /natVal: a decimal numeral/, lineEdit((L, n) => { L.push({ ie: n.exprs, natVal: '0x10' }); }));
await crafted('a numeral of a million digits', /natVal: a decimal numeral/, lineEdit((L, n) => { L.push({ ie: n.exprs, natVal: '9'.repeat(1e6) }); }));
await crafted('a let marked non-dependent', /letE/, lineEdit((L, n) => { L.push({ ie: n.exprs, letE: { body: 0, name: 1, nondep: true, type: 0, value: 0 } }); }));
await crafted('an unknown binder kind', /lam/, lineEdit((L, n) => { L.push({ ie: n.exprs, lam: { binderInfo: 'auto', body: 0, name: 1, type: 0 } }); }));
await crafted('a lone surrogate in a name', /name: \{pre, str\}/, text + `{"in":999999,"str":{"pre":0,"str":"${bs}ud800"}}\n`.replace('999999', String(text.split('\n').filter((l) => l.startsWith('{"in"')).length + 1)));
await crafted('bytes that are not UTF-8', /not UTF-8/, Buffer.concat([Buffer.from(text.slice(0, first)), Buffer.from([0x7b, 0x22, 0xff, 0xfe, 0x22, 0x7d, 0x0a])]));
await crafted('a line nested ten thousand deep', /not JSON|not an object|unknown record/, text + '['.repeat(10000) + ']'.repeat(10000) + '\n');
await crafted('a line longer than the limit', /a line is too long/, text + '{"ie":1,"strVal":"' + 'a'.repeat(B.LIMITS.line + 10) + '"}\n');
await crafted('larger than the size limit', /larger than 100000 bytes/, text, { maxBytes: 100000 });
{
  // a gzip that unpacks to far more than the limit is stopped at the limit, not unpacked whole
  const bomb = join(tmp, 'bomb.gz'); writeFileSync(bomb, gzipSync(Buffer.concat([Buffer.from(text.slice(0, first)), Buffer.alloc(64 << 20, 0x20)])));
  const t0 = Date.now(), r = await bind(bomb, { maxBytes: 1 << 20 });
  ok('refused: a gzip that unpacks beyond the limit', !r.ok && /larger than|too long/.test(r.reason) && Date.now() - t0 < 5000, r.reason);
  const cut = join(tmp, 'cut.gz'); writeFileSync(cut, readFileSync(fixture('demo-proof')).subarray(0, 30000));
  const r2 = await bind(cut);
  ok('refused: a gzip cut short', !r2.ok && /not a gzip file that ends|does not end|not JSON/.test(r2.reason), r2.reason);
}

// what two readers could read differently is read one way here, and the kernels are given our spelling of it
{
  // a key given twice: JSON.parse keeps the last; the normal form has it once
  const dup = text.replace('{"in":1,"str":{"pre":0,"str":"Nat"}}', '{"in":7,"in":1,"str":{"pre":0,"str":"Evil","str":"Nat"}}');
  const nf = join(tmp, 'dup.norm'), r = await bind(file(dup), { norm: nf });
  ok('a key given twice is read one way, and the normal form carries one spelling', dup !== text && r.ok && readFileSync(nf).equals(plain), r.reason);
  // numbers spelled otherwise (1.0, 1e0), spaces, escapes: the same content, the same normal form
  const odd = text.replace('{"il":1,"succ":0}', '{ "il" : 1.0 , "succ" : 0e0 }').replace('"str":"Nat"', `"str":"${bs}u004eat"`);
  const nf2 = join(tmp, 'odd.norm'), r2 = await bind(file(odd), { norm: nf2 });
  ok('other spellings of the same records give the same normal form', odd !== text && r2.ok && readFileSync(nf2).equals(plain) && r2.adapter === honest.adapter, r2.reason);
  // the binder's own CLI, on the gzip, with the tables as files
  writeFileSync(join(tmp, 'standards.json'), JSON.stringify({ 'demo-sem-v0': std }));
  const run = (args) => spawnSync(process.execPath, [join(here, '..', 'inside', 'bind.mjs'), ...args], { encoding: 'utf8' });
  const c = run(['check', fixture('demo-proof'), '--trusted', join(tmp, 'trusted.table'), '--built', join(tmp, 'built.table'), '--standards', join(tmp, 'standards.json'), '--standard', 'demo-sem-v0', '--norm', join(tmp, 'cli.norm')]);
  const j = c.status === 0 ? JSON.parse(c.stdout) : {};
  ok('the CLI binds the honest upload and names the tables it used', j.ok === true && j.slot === 'S1' && j.trusted === trusted.sha256 && j.built === built.sha256 && j.adapter === honest.adapter && readFileSync(join(tmp, 'cli.norm')).equals(plain), c.stdout + c.stderr);
  const c2 = run(['check', fixture('case-Sorry'), '--trusted', join(tmp, 'trusted.table'), '--built', join(tmp, 'built.table'), '--standards', join(tmp, 'standards.json'), '--standard', 'demo-sem-v0']);
  ok('the CLI exits 1 with the reason on a refusal', c2.status === 1 && JSON.parse(c2.stdout).ok === false && /sorryAx/.test(JSON.parse(c2.stdout).reason), c2.stdout + c2.stderr);
  const c3 = run(['table', fixture('case-Sorry'), '--trusted', join(tmp, 'trusted.table'), '--out', join(tmp, 'x.table')]);
  ok('a table is made of what the trusted table lacks', c3.status === 0 && JSON.parse(c3.stdout).entries > 0, c3.stdout + c3.stderr);
}
// names are compared by their components
ok('a name is hashed by its components', !B.nameHashOf(['DemoSem.S1']).equals(B.nameHashOf(['DemoSem', 'S1'])) && !B.nameHashOf(['a', 1]).equals(B.nameHashOf(['a', '1'])));

rmSync(tmp, { recursive: true, force: true });
console.log(`\n${n - failed} of ${n} passed`);
process.exit(failed ? 1 : 0);
