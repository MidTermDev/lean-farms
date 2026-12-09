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
// The honest export as records; an edit moves the declarations it touches behind the new primitive records, so
// that indices stay dense and every record still names only what came before it.
function edit(fn, base = plain) {
  const lines = base.toString('utf8').split('\n').filter(Boolean).map((l) => JSON.parse(l));
  const names = [[]], nameIdx = new Map([['', 0]]);
  let nl = 1, ne = 0;
  for (const o of lines) {
    if ('in' in o) { const d = o.str ?? o.num, comp = [...names[d.pre], d.str ?? d.i]; names[o.in] = comp; nameIdx.set(JSON.stringify(comp), o.in); }
    if ('il' in o) nl++; if ('ie' in o) ne++;
  }
  const added = [], moved = [];
  const E = {
    lines,
    name(dotted) {
      const comp = Array.isArray(dotted) ? dotted : dotted.split('.');
      let pre = 0;
      for (let i = 0; i < comp.length; i++) {
        const k = JSON.stringify(comp.slice(0, i + 1));
        if (!nameIdx.has(k)) { const idx = names.length; names.push(comp.slice(0, i + 1)); nameIdx.set(k, idx); added.push(typeof comp[i] === 'number' ? { in: idx, num: { i: comp[i], pre } } : { in: idx, str: { pre, str: comp[i] } }); }
        pre = nameIdx.get(k);
      }
      return pre;
    },
    expr(o) { added.push({ ...o, ie: ne }); return ne++; },
    level(o) { added.push({ ...o, il: nl }); return nl++; },
    decl(kind, name) { const i = lines.findIndex((o) => kind in o && o[kind].name === nameIdx.get(JSON.stringify(name.split('.')))); if (i < 0) throw new Error(`no ${kind} ${name}`); const [o] = lines.splice(i, 1); moved.push(o); return o[kind]; },
    take(kind, name) { const i = lines.findIndex((o) => kind in o && o[kind].name === nameIdx.get(JSON.stringify(name.split('.')))); if (i < 0) throw new Error(`no ${kind} ${name}`); return lines.splice(i, 1)[0][kind]; },
    drop(kind, name) { const i = lines.findIndex((o) => kind in o && o[kind].name === nameIdx.get(JSON.stringify(name.split('.')))); if (i < 0) throw new Error(`no ${kind} ${name}`); lines.splice(i, 1); },
    block(name) { const id = nameIdx.get(JSON.stringify(name.split('.'))); const i = lines.findIndex((o) => o.inductive?.types.some((t) => t.name === id)); if (i < 0) throw new Error(`no inductive ${name}`); const [o] = lines.splice(i, 1); moved.push(o); return o.inductive; },
    add(o) { moved.push(o); },
    idx: (dotted) => nameIdx.get(JSON.stringify(dotted.split('.'))),
    raw: [], // lines of text put at the end as they are
  };
  fn(E);
  return [...lines, ...added, ...moved].map((o) => JSON.stringify(o)).join('\n') + '\n' + E.raw.map((l) => l + '\n').join('');
}
let k = 0;
const file = (text) => { const f = join(tmp, `c${k++}.ndjson`); writeFileSync(f, text); return f; };
const crafted = async (name, why, fn, opt) => refused(name, file(typeof fn === 'function' ? edit(fn) : fn), why, opt);
const thm = (E) => E.decl('thm', 'Solution.target'), target = (E) => E.decl('def', 'Bounty.Target');
const anyProp = (E) => E.expr({ sort: 0 });

ok('an edit that changes nothing still binds (the editing tool itself)', (await bind(file(edit(() => {})))).ok);

// declarations with the same name but other bodies; omitted and repeated declarations
await crafted('the slot redefined (same name, another body)', /DemoSem\.S1 is not the pinned environment's declaration/, (E) => { const d = E.decl('def', 'DemoSem.S1'); d.value = E.decl('def', 'DemoSem.ofBuild').value; });
await crafted('ofBuild redefined', /DemoSem\.ofBuild is not the pinned environment's declaration/, (E) => { const d = E.decl('def', 'DemoSem.ofBuild'); d.hints = 'abbrev'; });
await crafted('the decoding redefined (another program under the build\'s name)', /Spec\.Built\.prog is not the pinned build's declaration/, (E) => { const d = E.decl('def', 'Spec.Built.prog'); d.value = E.expr({ app: { fn: d.value, arg: d.value } }); });
await crafted('a core definition redefined (Nat.add)', /Nat\.add is not the pinned environment's declaration/, (E) => { const d = E.decl('def', 'Nat.add'); d.value = E.decl('def', 'DemoSem.S1').value; });
await crafted('a core inductive type with another flag (Nat as not recursive)', /Nat is not the pinned environment's declaration/, (E) => { E.block('Nat').types[0].isRec = false; });
await crafted('a core inductive type with its constructors in another order', /not self-contained: Nat/, (E) => { E.block('Nat').types[0].ctors.reverse(); });
await crafted('a core constructor with another type', /Nat\.zero is not the pinned environment's declaration/, (E) => { const b = E.block('Nat'); b.ctors[0].type = b.ctors[1].type; });
await crafted('a recursor with another rule', /Nat\.rec is not the pinned environment's declaration/, (E) => { const b = E.block('Nat'); b.recs[0].rules.reverse(); });
await crafted('propext with another type', /propext is not the pinned environment's declaration|an axiom other/, (E) => { E.add({ axiom: { isUnsafe: false, levelParams: [], name: E.name('propext'), type: anyProp(E) } }); });
await crafted('a new axiom', /an axiom other than .*Demo\.evil/, (E) => { E.add({ axiom: { isUnsafe: false, levelParams: [], name: E.name('Demo.evil'), type: anyProp(E) } }); });
await crafted('the theorem as an axiom', /an axiom other than .*Solution\.target/, (E) => { const t = E.take('thm', 'Solution.target'); E.add({ axiom: { isUnsafe: false, levelParams: [], name: t.name, type: t.type } }); });
await crafted('a declaration left out (the standard\'s ofBuild)', /not declared in the export: DemoSem\.ofBuild/, (E) => E.drop('def', 'DemoSem.ofBuild'));
await crafted('a declaration left out (a core type)', /not declared in the export: Nat/, (E) => { const i = E.lines.findIndex((o) => o.inductive?.types.some((t) => t.name === E.idx('Nat'))); E.lines.splice(i, 1); });
await crafted('a declaration given twice', /declared twice: Demo\.adapter/, (E) => { const d = E.decl('def', 'Demo.adapter'); E.add({ def: { ...d } }); });
await crafted('a constructor declared again as a definition', /declared twice: Nat\.zero/, (E) => { E.add({ def: { all: [E.idx('Nat.zero')], hints: 'abbrev', levelParams: [], name: E.idx('Nat.zero'), safety: 'safe', type: anyProp(E), value: anyProp(E) } }); });

{
  // a file that is consistent in itself, so that a kernel alone accepts it: the slot's own name, declared by the
  // stranger as `True`, and a trivial proof. (Made from the Shadow case: its namespace `Fake` is taken away, so
  // that `Fake.DemoSem.S1` is `DemoSem.S1`.) Only the comparison with the trusted table stops it.
  const shadow = gunzipSync(readFileSync(fixture('case-Shadow')));
  const t = edit((E) => { const real = E.lines.find((o) => o.str?.str === 'DemoSem' && o.str.pre === 0), fake = E.lines.find((o) => o.str?.str === 'Fake' && o.str.pre === 0), ds = E.lines.find((o) => o.str?.str === 'DemoSem' && o.str.pre === fake.in);
    E.lines.find((o) => o.str?.str === 'S1' && o.str.pre === ds.in).str.pre = real.in; }, shadow);
  await refused('the slot\'s name declared by the stranger as True, with a trivial proof (a file a kernel alone accepts)', file(t), /DemoSem\.S1 is not the pinned environment's declaration/);
}
// inductive blocks whose lists name something outside the block (a replay builds the kernel's declaration from them)
await crafted('an inductive type that lists a pinned type as a member of its block', /an inductive block that is not self-contained: DemoSem\.Adapter/, (E) => { E.block('DemoSem.Adapter').types[0].all.push(E.idx('Nat')); });
await crafted('an inductive type whose constructor list names a record that is not its constructor (the theorem)', /an inductive block that is not self-contained/, (E) => { E.block('DemoSem.Adapter').types[0].ctors.push(E.idx('Solution.target')); });
await crafted('a constructor that names a type of another block', /a constructor of a type outside its block|not self-contained/, (E) => { E.block('DemoSem.Adapter').ctors[0].induct = E.idx('Nat'); });
await crafted('a recursor that lists types outside its block', /a recursor of types outside its block|is not the pinned/, (E) => { const b = E.block('DemoSem.Adapter'); if (!b.recs.length) throw new Error('no recursor in the fixture'); b.recs[0].all = [E.idx('Nat')]; });

// unsafe, partial, opaque, quotients, names a kernel treats specially
await crafted('an unsafe definition', /not safe \(unsafe\)/, (E) => { E.decl('def', 'Demo.adapter').safety = 'unsafe'; });
await crafted('a partial definition', /not safe \(partial\)/, (E) => { E.decl('def', 'Demo.adapter').safety = 'partial'; });
await crafted('an unsafe inductive type', /an unsafe declaration/, (E) => { E.block('DemoSem.Adapter').types[0].isUnsafe = true; });
await crafted('an unsafe opaque constant', /an unsafe declaration/, (E) => { const p = anyProp(E); E.add({ opaque: { all: [], isUnsafe: true, levelParams: [], name: E.name('Demo.o'), type: p, value: p } }); });
await crafted('a quotient declaration of the stranger\'s', /a quotient declaration that is not the pinned one/, (E) => { E.add({ quot: { kind: 'type', levelParams: [], name: E.name('Demo.Q'), type: anyProp(E) } }); });
await crafted('a name some kernel treats specially and the environment does not declare (String.data)', /declares String\.data, a name a kernel gives a meaning/, (E) => { const p = anyProp(E); E.add({ def: { all: [], hints: 'abbrev', levelParams: [], name: E.name('String.data'), safety: 'safe', type: p, value: p } }); });
await crafted('Lean.reduceBool declared (native evaluation)', /depends on Lean\.reduceBool/, (E) => { const p = anyProp(E); E.add({ def: { all: [], hints: 'abbrev', levelParams: [], name: E.name('Lean.reduceBool'), safety: 'safe', type: p, value: p } }); });
await crafted('the adapter made opaque', /the adapter depends on an opaque constant/, (E) => { const d = E.take('def', 'Demo.adapter'); E.add({ opaque: { all: d.all, isUnsafe: false, levelParams: [], name: d.name, type: d.type, value: d.value } }); });

// the theorem and the statement's shape
await crafted('no Solution.target', /no declaration Solution\.target/, (E) => E.drop('thm', 'Solution.target'));
await crafted('Solution.target as a definition', /Solution\.target is not a theorem/, (E) => { const t = E.take('thm', 'Solution.target'); E.add({ def: { all: t.all, hints: 'abbrev', levelParams: [], name: t.name, safety: 'safe', type: t.type, value: t.value } }); });
await crafted('Solution.target as an opaque constant', /Solution\.target is not a theorem/, (E) => { const t = E.take('thm', 'Solution.target'); E.add({ opaque: { all: t.all, isUnsafe: false, levelParams: [], name: t.name, type: t.type, value: t.value } }); });
await crafted('the theorem under a one-component name «Solution.target»', /no declaration Solution\.target/, (E) => { thm(E).name = E.name(['Solution.target']); });
await crafted('a theorem of another proposition (True) under the name', /not a slot applied|not a slot of the standard/, (E) => { const t = thm(E); t.type = E.expr({ const: { name: E.name('True'), us: [] } }); });
await crafted('Bounty.Target as an opaque constant', /Bounty\.Target is not a definition/, (E) => { const d = E.take('def', 'Bounty.Target'); E.add({ opaque: { all: d.all, isUnsafe: false, levelParams: [], name: d.name, type: d.type, value: d.value } }); });
await crafted('Bounty.Target with a universe parameter', /Bounty\.Target is not a definition without universe parameters/, (E) => { target(E).levelParams = [E.name('u')]; });
await crafted('the slot applied to one argument', /not a slot applied to a program and an adapter/, (E) => { const d = target(E); const app = E.lines.find((o) => o.ie === d.value).app; d.value = app.fn; });
await crafted('the slot applied to three arguments', /is not a slot of the standard|not a slot applied/, (E) => { const d = target(E); const app = E.lines.find((o) => o.ie === d.value).app; d.value = E.expr({ app: { fn: d.value, arg: app.arg } }); });
await crafted('the slot\'s constant with a universe level', /the slot is not the pinned standard's constant/, (E) => {
  const d = target(E), app = E.lines.find((o) => o.ie === d.value).app, app2 = E.lines.find((o) => o.ie === app.fn).app, head = E.lines.find((o) => o.ie === app2.fn).const;
  const h = E.expr({ const: { name: head.name, us: [0] } }); d.value = E.expr({ app: { fn: E.expr({ app: { fn: h, arg: app2.arg } }), arg: app.arg } });
});
await crafted('ofBuild applied to the build and to something more', /the program is not/, (E) => {
  const d = target(E), app = E.lines.find((o) => o.ie === d.value).app, app2 = E.lines.find((o) => o.ie === app.fn).app;
  d.value = E.expr({ app: { fn: E.expr({ app: { fn: app2.fn, arg: E.expr({ app: { fn: app2.arg, arg: app.arg } }) } }), arg: app.arg } });
});
await crafted('a statement with a loose bound variable', /loose bound variable/, (E) => { const d = target(E), app = E.lines.find((o) => o.ie === d.value).app; d.value = E.expr({ app: { fn: app.fn, arg: E.expr({ bvar: 0 }) } }); });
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
await crafted('an mdata record', /expression: unknown kind \(mdata\)/, edit((E) => { E.expr({ mdata: { data: {}, expr: 0 } }); }));
await crafted('a record with a key too many', /name: \{pre, str\}/, edit((E) => { const o = E.lines.find((x) => x.in === 1); o.str.extra = 1; }));
await crafted('a record with a key missing', /thm: \{all, levelParams, name, type, value\}/, edit((E) => { delete thm(E).all; }));
await crafted('a name written twice (Lean\'s reader takes it, nanoda\'s does not)', /a name: written twice/, edit((E) => { const o = E.lines.find((x) => x.in === 3); E.raw.push(JSON.stringify({ in: E.lines.filter((x) => 'in' in x).length + 1, ...(o.str ? { str: o.str } : { num: o.num }) })); }));
await crafted('a universe level written twice', /a level: written twice/, edit((E) => { E.raw.push(JSON.stringify({ il: E.lines.filter((x) => 'il' in x).length + 1, succ: 0 })); }));
await crafted('an index as a string', /name index 1: expected 1|name index/, text.replace('{"in":1,', '{"in":"1",'));
await crafted('an index left out (not dense)', /expression index \d+: expected \d+/, edit((E) => { const i = E.lines.findIndex((o) => o.ie === 7); E.lines.splice(i, 1); }));
await crafted('a record that names a later one', /no such expression/, edit((E) => { const o = E.lines.find((x) => x.app); o.app.arg = 99999999; }));
await crafted('a negative index', /no such expression|a number/, edit((E) => { const o = E.lines.find((x) => x.app); o.app.arg = -1; }));
await crafted('a fractional index', /no such expression/, edit((E) => { const o = E.lines.find((x) => x.app); o.app.arg = 0.5; }));
await crafted('a number beyond exact integers', /bvar: a number/, edit((E) => { E.expr({ bvar: 2 ** 60 }); }));
await crafted('a numeral that is not decimal digits', /natVal: a decimal numeral/, edit((E) => { E.expr({ natVal: '0x10' }); }));
await crafted('a numeral of a million digits', /natVal: a decimal numeral/, edit((E) => { E.expr({ natVal: '9'.repeat(1e6) }); }));
await crafted('a let marked non-dependent', /letE/, edit((E) => { E.expr({ letE: { body: 0, name: 1, nondep: true, type: 0, value: 0 } }); }));
await crafted('an unknown binder kind', /lam/, edit((E) => { E.expr({ lam: { binderInfo: 'auto', body: 0, name: 1, type: 0 } }); }));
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
