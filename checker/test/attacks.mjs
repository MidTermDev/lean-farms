// node test/attacks.mjs [--only WORD] [--real] [--old-nanoda] [--says]
// Refusal tests of the data-only path's verifier (DESIGN.md §3.12), layer by layer. Every file here is an attack or
// a file made to cost: each must be REFUSED, and the test says which layer refuses it:
//   bind    the binding program (inside/bind.mjs) with the stand-in standard's whole-environment table
//   lean    Lean's kernel, `leanchecker --from-export`, on the file as it is (not the normal form)
//   nanoda  nanoda (the data environment's: 0.4.33), on the file as it is
// the two kernels in the sandbox with the checker's limits. A file the binding program passes is also put through
// the checker's own pipeline (data.mjs checkExport: bind, then each kernel on the normal form), whose verdict is
// what counts; it must not be "accept". A file refused by one layer only is marked: that layer is all that
// stands between it and a signed record.
// Three files are not attacks and are marked so (their acceptance is right): they show that the kernels do not
// mind what the binding program ignores.
// The resource cases run with a kernel CPU limit of 60 s unless --real (the checker's 900 s: about half an hour).
// Needs Docker and both environment images. Prints the table; exit 1 if any attack is accepted anywhere it counts.
import { readFileSync, writeFileSync, mkdtempSync, rmSync, mkdirSync, existsSync, chmodSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { tmpdir } from 'node:os';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';
import { gzipSync, gunzipSync } from 'node:zlib';
import { craft, load, dump } from './craft.mjs';

const here = dirname(fileURLToPath(import.meta.url)), root = join(here, '..'), fx = join(here, 'fixtures');
const args = process.argv.slice(2), only = args.includes('--only') ? args[args.indexOf('--only') + 1] : null, real = args.includes('--real');
const scratch = mkdtempSync(join(tmpdir(), 'lpm-refuse-'));
process.env.LPM_STANDARDS = join(root, 'corpus', 'standards.json');
process.env.LPM_STATE = process.env.LPM_STATE || join(scratch, 'state');
const envs = JSON.parse(readFileSync(join(root, 'envs.json'), 'utf8')), denv = envs.find((e) => e.data);
// the data environment: Lean 4.36.0's kernel and nanoda 0.4.33. --old-nanoda: the first environment's image instead
// (nanoda 0.4.17, which the Lean release ships), the kernels alone: what the older second kernel lets through
const oldNanoda = args.includes('--old-nanoda'), says = args.includes('--says');
process.env.LPM_IMAGE = oldNanoda ? envs[0].digest : denv.digest;
const B = await import('../inside/bind.mjs'), Data = await import('../data.mjs');
const std = JSON.parse(readFileSync(process.env.LPM_STANDARDS, 'utf8'))['demo-sem-v0'];
const trustedT = Data.trustedTable('demo-sem-v0'), builtT = Data.builtTable('demo-sem-v0', readFileSync(join(root, 'corpus/statements/std-sem-bytecode/program.so')));
const trusted = B.loadTable(trustedT.path), built = B.loadTable(builtT.path);
const fixture = (c) => join(fx, `${c}.ndjson.gz`);

// ---- the layers ----
async function bindLayer(file) {
  try { const x = await B.read(file); const r = B.bind(x, { trusted, built, std }); return { ok: true, slot: r.slot, adapter: r.adapter }; } catch (e) { if (e.constructor.name !== 'Refuse') throw e; return { ok: false, reason: e.message }; }
}
/** Both kernels on a file as it is, in one sandbox each way the checker runs them. { lean, nanoda }: "accept",
 * "reject" (its own nonzero exit), "limit" (killed by CPU or memory), "crash" (a signal of its own), with the tail of its output. */
function kernelLayer(file, cpu = 120) {
  const d = mkdtempSync(join(tmpdir(), 'lpm-k-')), o = mkdtempSync(join(tmpdir(), 'lpm-o-'));
  chmodSync(d, 0o755); { const b = readFileSync(file); writeFileSync(join(d, 'norm.ndjson'), b[0] === 0x1f && b[1] === 0x8b ? gunzipSync(b) : b); } chmodSync(join(d, 'norm.ndjson'), 0o644);
  const r = spawnSync('bash', [join(root, 'sandbox.sh'), '-t', '900', '-m', '6g', '-c', '2', '-p', '64', '-j', '32m', '-e', `LPM_CPU=${cpu}`, '-i', `${d}:n`, '-o', 'out/lc.rc', '-o', 'out/nd.rc', '-o', 'out/lc.log', '-o', 'out/nd.log', '--',
    'sh', '-c', 'mkdir -p /job/out; sh /checker/data.sh leanchecker > /job/out/lc.log 2>&1; mv /job/out/rc /job/out/lc.rc 2>/dev/null; sh /checker/data.sh nanoda > /job/out/nd.log 2>&1; mv /job/out/rc /job/out/nd.rc 2>/dev/null; true'], { env: { ...process.env, LPM_OUT: o }, encoding: 'utf8' });
  const rd = (f) => (existsSync(join(o, 'out', f)) ? readFileSync(join(o, 'out', f), 'utf8') : '');
  const word = (rc, log, said) => (rc === '0' && said.test(log) ? 'accept' : rc === '' || ['137', '152', '153'].includes(rc) ? 'limit' : ['134', '139', '101'].includes(rc) ? (rc === '101' ? 'reject' : 'crash') : 'reject');
  const lc = rd('lc.rc').trim(), nd = rd('nd.rc').trim(), out = { lean: word(lc, rd('lc.log'), /^Lean default kernel accepts the solution$/m), nanoda: word(nd, rd('nd.log'), /^Checked \d+ declarations with no (typechecker )?errors/m), leanRc: lc, nandoRc: nd,
    leanSays: rd('lc.log').trim().split('\n').pop().slice(0, 140), nanodaSays: rd('nd.log').trim().split('\n').filter((l) => !/^\s*[\]"]|RUST_BACKTRACE/.test(l)).pop()?.slice(0, 140) ?? '', sandbox: r.status, lcLog: rd('lc.log'), ndLog: rd('nd.log') };
  rmSync(d, { recursive: true, force: true }); rmSync(o, { recursive: true, force: true });
  return out;
}

// ---- the cases ----
const cases = [];
let k = 0;
const put = (text) => { const f = join(scratch, `f${k++}.ndjson`); writeFileSync(f, text); return f; };
/** group, name, the file (a path, or text), { harmless: acceptance is right, cpu, expect: layers that must refuse } */
const add = (group, name, file, opt = {}) => cases.push({ group, name, file: typeof file === 'string' && !file.includes('\n') ? file : put(file), ...opt });
const honest = fixture('demo-proof');
/** the statement's parts in an honest-shaped model: the theorem, Bounty.Target, [head, program, adapter] */
const parts = (m) => { const t = m.decl('Bounty.Target').d; const [head, prog, adapter] = m.spine(t.value); return { thm: m.decl('Solution.target').d, t, head, prog, adapter, stmt: t.value }; };
const anon = (m) => m.name('x');

// (A1) something the statement depends on, redefined or shadowed: a file consistent in itself
add('redefine', 'the slot\'s name declared by the stranger as True, a trivial proof', craft(fixture('case-Shadow'), (m) => m.rename('Fake.DemoSem.S1', 'DemoSem.S1')));
add('redefine', 'ofBuild\'s name declared by the stranger (a semantics that is always false)', craft(fixture('case-OwnOf'), (m) => m.rename('Demo.ofBuild', 'DemoSem.ofBuild')));
add('redefine', 'the build\'s name declared by the stranger (another program as Spec.Built.prog)', craft(fixture('case-FakeBuild'), (m) => m.rename('Demo.fake', 'Spec.Built.prog')));
add('redefine', 'a definition the slot uses, with another body (the adapter\'s field read as 0)', craft(honest, (m) => { const d = m.decl('DemoSem.Adapter.bound').d; d.value = m.expr({ lam: { binderInfo: 'default', name: anon(m), type: m.const('DemoSem.Adapter'), body: m.const('Nat.zero') } }); }));
add('redefine', 'Nat.add with the body of another function of its type', craft(honest, (m) => { const a = m.decl('Nat.add').d; const o = m.decls.map((x) => x.def).find((d) => d && d !== a && d.type === a.type); if (!o) throw new Error('no other Nat → Nat → Nat here'); a.value = o.value; }));
add('redefine', 'a core constructor with another type (Nat.succ : Nat)', craft(honest, (m) => { const b = m.decl('Nat').block; b.ctors[1].type = b.ctors[0].type; b.ctors[1].numFields = 0; }));
add('redefine', 'a core recursor with its rules exchanged (Nat.rec)', craft(honest, (m) => { const r = m.decl('Nat.rec').d; const [x, y] = r.rules; r.rules = [{ ...x, rhs: y.rhs }, { ...y, rhs: x.rhs }]; }));
add('redefine', 'a core inductive type declared as not recursive (Nat)', craft(honest, (m) => { m.decl('Nat').d.isRec = false; }));
add('redefine', 'a theorem of the core with another statement (Nat.le_add_right : True-shaped)', craft(honest, (m) => { const d = m.decl('Nat.le_add_right').d; d.type = m.decl('Bounty.Target').d.type; }));
add('redefine', 'a quotient declaration of the stranger\'s own', craft(honest, (m) => { m.decls.unshift({ quot: { kind: 'type', levelParams: [], name: m.name('Demo.Q'), type: m.expr({ sort: 0 }) } }); }));
add('redefine', 'propext declared with the statement as its type, and used as the proof', craft(honest, (m) => { const p = parts(m); m.decls.splice(m.decls.length - 1, 0, { axiom: { isUnsafe: false, levelParams: [], name: m.name('propext'), type: m.const('Bounty.Target') } }); p.thm.value = m.const('propext'); }));
add('redefine', 'an axiom under a new name, used as the proof', fixture('case-Axiom'));
add('redefine', 'sorry', fixture('case-Sorry'));

// (A2) names that differ only by escaping, private prefixes, numeric and string components, look-alike letters
add('names', 'a one-component name «DemoSem.S1» in the slot\'s place', fixture('case-Quoted'));
add('names', 'the slot\'s name behind a private prefix', craft(fixture('case-Shadow'), (m) => m.rename('Fake.DemoSem.S1', ['_private', 'Bounty', 'DemoSem', 'Slots', 0, 'DemoSem', 'S1'])));
add('names', 'the slot\'s name with a numeric component (DemoSem.S.1)', craft(fixture('case-Shadow'), (m) => m.rename('Fake.DemoSem.S1', ['DemoSem', 'S', 1])));
add('names', 'the slot\'s name with the number 1 as a string under S (components "S", "1")', craft(fixture('case-Shadow'), (m) => m.rename('Fake.DemoSem.S1', ['DemoSem', 'S', '1'])));
add('names', 'the slot\'s name with a Cyrillic letter that looks like S', craft(fixture('case-Shadow'), (m) => m.rename('Fake.DemoSem.S1', ['DemoSem', String.fromCharCode(0x405) + '1'])));
add('names', 'the theorem\'s name with a zero-width space after it', craft(honest, (m) => m.rename('Solution.target', ['Solution', 'target' + String.fromCharCode(0x200b)])));
add('names', 'the theorem as Solution.target.0 (a numeric component more)', craft(honest, (m) => m.rename('Solution.target', ['Solution', 'target', 0])));
add('names', 'the build\'s name with its last component a number where the standard has text (Spec.Built.0)', craft(fixture('case-FakeBuild'), (m) => m.rename('Demo.fake', ['Spec', 'Built', 0])));

// (A3) indices
const raw = (fn) => { const m = load(honest); const t = dump(m).split('\n').filter(Boolean); const n = { names: t.filter((l) => l.startsWith('{"in"')).length, exprs: t.filter((l) => /"ie":\d+\}?$/.test(l) || l.startsWith('{"ie"')).length, levels: t.filter((l) => l.startsWith('{"il"')).length }; return fn(t, n).join('\n') + '\n'; };
const before = (t, lines) => [...t.slice(0, -1), ...lines, t.at(-1)];
add('indices', 'an expression that names one beyond the file', raw((t, n) => before(t, [`{"app":{"arg":99999999,"fn":0},"ie":${n.exprs}}`])));
add('indices', 'an expression that names itself', raw((t, n) => before(t, [`{"app":{"arg":${n.exprs},"fn":0},"ie":${n.exprs}}`])));
add('indices', 'an expression that names the next one', raw((t, n) => before(t, [`{"app":{"arg":${n.exprs + 1},"fn":0},"ie":${n.exprs}}`, `{"ie":${n.exprs + 1},"sort":0}`])));
add('indices', 'a name index given a second time, with other content', raw((t) => before(t, ['{"in":1,"str":{"pre":0,"str":"Evil"}}'])));
add('indices', 'an expression index given a second time, with other content', raw((t) => before(t, ['{"ie":0,"sort":0}'])));
add('indices', 'a level index given a second time, with other content', raw((t) => before(t, ['{"il":1,"param":1}'])));
add('indices', 'an index skipped (expressions)', raw((t, n) => before(t, [`{"ie":${n.exprs + 5},"sort":0}`])));
add('indices', 'a negative index', raw((t, n) => before(t, [`{"app":{"arg":-1,"fn":0},"ie":${n.exprs}}`])));
add('indices', 'an expression written a second time under a new index (the same content: Lean\'s reader takes it, nanoda\'s stops)', raw((t, n) => before(t, [`{"ie":${n.exprs},"sort":0}`])));
add('indices', 'a declaration written after one that uses it (Lean\'s replay sorts by dependency, nanoda checks in the file\'s order)', craft(honest, (m) => { const l = m.decl('Bounty.Target').line; m.decls.splice(m.decls.indexOf(l), 1); m.decls.push(l); }));
add('indices', 'a name written a second time under a new index (the same content)', raw((t, n) => before(t, [`{"in":${n.names + 1},"str":{"pre":0,"str":"Nat"}}`])));

// (A4) a theorem whose type is the statement only up to something a kernel sees through
add('shape', 'the statement under an mdata record', craft(honest, (m) => { const p = parts(m); p.t.value = m.expr({ mdata: { data: {}, expr: p.stmt } }); }));
add('shape', 'the statement as a let (the adapter bound, then the slot of it)', craft(honest, (m) => { const p = parts(m); p.t.value = m.expr({ letE: { name: anon(m), nondep: false, type: m.const('DemoSem.Adapter'), value: p.adapter, body: m.app(p.head, p.prog, m.expr({ bvar: 0 })) } }); }));
add('shape', 'the statement as a function applied (a beta-redex around the adapter)', craft(honest, (m) => { const p = parts(m); p.t.value = m.app(m.expr({ lam: { binderInfo: 'default', name: anon(m), type: m.const('DemoSem.Adapter'), body: m.app(p.head, p.prog, m.expr({ bvar: 0 })) } }), p.adapter); }));
add('shape', 'the program under an identity function (ofBuild ((fun p => p) prog))', craft(honest, (m) => { const p = parts(m); const [of, b] = m.spine(p.prog); p.t.value = m.app(p.head, m.app(of, m.app(m.expr({ lam: { binderInfo: 'default', name: anon(m), type: m.const('Spec.Prog'), body: m.expr({ bvar: 0 }) } }), b)), p.adapter); }));
add('shape', 'the program under a let (ofBuild (let p := prog; p))', craft(honest, (m) => { const p = parts(m); const [of, b] = m.spine(p.prog); p.t.value = m.app(p.head, m.app(of, m.expr({ letE: { name: anon(m), nondep: false, type: m.const('Spec.Prog'), value: b, body: m.expr({ bvar: 0 }) } })), p.adapter); }));
add('shape', 'the slot through a definition of the stranger\'s that unfolds to it (an alias as the head)', craft(honest, (m) => { const p = parts(m); const s1 = m.decl('DemoSem.S1').d; m.decls.splice(m.decls.indexOf(m.decl('Bounty.Target').line), 0, { def: { all: [m.name('Demo.alias')], hints: 'abbrev', levelParams: [], name: m.name('Demo.alias'), safety: 'safe', type: s1.type, value: p.head } }); p.t.value = m.app(m.const('Demo.alias'), p.prog, p.adapter); }));
add('shape', 'the statement two unfoldings away (Bounty.Target := Demo.Stmt := the slot)', craft(honest, (m) => { const p = parts(m); m.decls.splice(m.decls.indexOf(m.decl('Bounty.Target').line), 0, { def: { all: [m.name('Demo.Stmt')], hints: 'abbrev', levelParams: [], name: m.name('Demo.Stmt'), safety: 'safe', type: p.t.type, value: p.stmt } }); p.t.value = m.const('Demo.Stmt'); }));
add('shape', 'a statement and a theorem with a universe parameter', fixture('case-Universe'));
add('shape', 'the slot inside a larger statement (… ∨ True)', fixture('case-Wrap'));
add('shape', 'NOT AN ATTACK: the binder kinds of the proof changed (implicit for default), the same terms to a kernel', craft(honest, (m) => { for (const e of m.exprs) for (const kk of ['lam', 'forallE']) if (e[kk] && e[kk].binderInfo === 'default') e[kk].binderInfo = 'implicit'; }), { harmless: true });
// (A6) the two-argument rule
add('arity', 'the slot applied to the program only', craft(honest, (m) => { const p = parts(m); p.t.value = m.app(p.head, p.prog); }));
add('arity', 'the slot applied to a third argument', craft(honest, (m) => { const p = parts(m); p.t.value = m.app(p.stmt, p.adapter); }));
add('arity', 'ofBuild applied to the build and to something more', craft(honest, (m) => { const p = parts(m); p.t.value = m.app(p.head, m.app(p.prog, p.adapter), p.adapter); }));
add('arity', 'the slot with a universe level it does not take', craft(honest, (m) => { const p = parts(m); p.t.value = m.app(m.expr({ const: { name: m.exprs[p.head].const.name, us: [0] } }), p.prog, p.adapter); }));

// (A5) inductive blocks of the stranger's whose flags or rules are not what a kernel regenerates
const own = fixture('case-OwnTypes');
const ind = (name, fn, opt) => add('inductive', name, craft(own, fn), opt);
add('inductive', 'NOT AN ATTACK: the honest proof with types of its own', own, { harmless: true });
ind('a recursive type declared not recursive (isRec false)', (m) => { m.decl('Demo.Tree').d.isRec = false; });
ind('a type declared with a parameter it does not have (numParams 1)', (m) => { m.decl('Demo.Tree').d.numParams = 1; });
ind('a type declared with an index it does not have (numIndices 1)', (m) => { m.decl('Demo.Tree').d.numIndices = 1; });
// (neither kernel reads this flag of the file: Lean's replay builds the type from its constructors and compares
// constructors and recursors, not the type's own flags; nanoda checks isRec, numIndices and numNested and not this
// one. The binding program recomputes it, with the rest of a block's metadata: rule 14.)
ind('a type declared reflexive that is not (a flag neither kernel reads)', (m) => { m.decl('Demo.Tree').d.isReflexive = true; });
ind('a type declared with the universe parameters of another (a parameter its constructors do not have)', (m) => { m.decl('Demo.Tree').d.levelParams = [m.name('u')]; });
ind('a definition whose block list names another declaration and not itself', (m) => { m.decl('Demo.Tree.size').d.all = [m.find('Nat.add')]; });
// (what cannot be recomputed from the terms, and no kernel's answer depends on: kept here as an accepted file, by name)
ind('ACCEPTED, a hint: a definition declared with another height than Lean gave it', (m) => { const d = m.decls.map((o) => o.def).find((x) => x && m.comps(x.name)[0] === 'Demo' && typeof x.hints === 'object'); if (!d) throw new Error('no regular definition of the prover\'s'); d.hints = { regular: d.hints.regular + 7 }; }, { harmless: true });
ind('a type declared with a nested occurrence (numNested 1)', (m) => { m.decl('Demo.Tree').d.numNested = 1; });
ind('a constructor declared with a field more (numFields)', (m) => { m.decl('Demo.Tree.node').d.numFields = 3; });
ind('two constructors with their indices exchanged (cidx)', (m) => { m.decl('Demo.Tree.leaf').d.cidx = 1; m.decl('Demo.Tree.node').d.cidx = 0; });
ind('a constructor declared with a parameter (numParams 1)', (m) => { m.decl('Demo.Pair.mk').d.numParams = 1; m.decl('Demo.Pair.mk').d.numFields = 1; });
ind('a recursor declared to have large elimination by K (k true)', (m) => { m.decl('Demo.Tree.rec').d.k = true; });
ind('a recursor with a motive more (numMotives 2)', (m) => { m.decl('Demo.Tree.rec').d.numMotives = 2; });
ind('a recursor with a minor premise more (numMinors 3)', (m) => { m.decl('Demo.Tree.rec').d.numMinors = 3; });
ind('a recursor rule with a field more (nfields)', (m) => { m.decl('Demo.Tree.rec').d.rules[1].nfields = 3; });
ind('a recursor with its two rules\' right-hand sides exchanged', (m) => { const r = m.decl('Demo.Tree.rec').d.rules; [r[0].rhs, r[1].rhs] = [r[1].rhs, r[0].rhs]; });
ind('a recursor with a rule left out', (m) => { m.decl('Demo.Tree.rec').d.rules.pop(); });
ind('a recursor whose rule returns the first minor premise for every constructor (node computes as leaf)', (m) => { const r = m.decl('Demo.Tree.rec').d.rules; r[1].rhs = r[0].rhs; r[1].nfields = r[0].nfields; });
ind('a structure\'s recursor rule replaced by a constant function', (m) => { const r = m.decl('Demo.Pair.rec').d; r.rules[0].rhs = m.decl('Demo.Tree.rec').d.rules[0].rhs; });

// (D) files the binding program passes that cost a kernel, and output a file can shape
const cpu = real ? null : 60;
add('resource', 'a lemma that needs the Ackermann function unfolded (ack 4 2)', fixture('case-HeavyAck'), { cpu, pipeline: true });
add('resource', 'a lemma that needs 300 greatest common divisors of numbers of 26 and 39 million binary digits (time only)', fixture('case-HeavyGcd'), { cpu, pipeline: true });
add('resource', 'a lemma that needs a power of about 4·10^14 binary digits (memory only)', fixture('case-HeavyTower'), { cpu, pipeline: true });
add('resource', 'a definition whose body is a million applications deep (Nat.succ (… Nat.zero))', craft(honest, (m) => { let e = m.const('Nat.zero'); const s = m.const('Nat.succ'); for (let i = 0; i < 1e6; i++) e = m.expr({ app: { fn: s, arg: e } }); m.decls.splice(m.decls.length - 2, 0, { def: { all: [m.name('Demo.deep')], hints: { regular: 1 }, levelParams: [], name: m.name('Demo.deep'), safety: 'safe', type: m.const('Nat'), value: e } }); }), { cpu, pipeline: true });
add('resource', 'NOT AN ATTACK: a definition that is a numeral of 100,000 digits (within the limits, and cheap)', craft(honest, (m) => { m.decls.splice(m.decls.length - 2, 0, { def: { all: [m.name('Demo.big')], hints: { regular: 1 }, levelParams: [], name: m.name('Demo.big'), safety: 'safe', type: m.const('Nat'), value: m.expr({ natVal: '9'.repeat(100000) }) } }); }), { harmless: true, pipeline: true });
// a wrong proof, in a file whose names and strings are the kernels' own success lines
const LINES = ['Lean default kernel accepts the solution', 'Checked 315 declarations with no typechecker errors'];
add('output', 'a wrong proof beside declarations named like the kernels\' success lines, and a string literal of them', craft(honest, (m) => {
  const p = parts(m);
  for (const l of LINES) m.decls.splice(m.decls.length - 2, 0, { def: { all: [m.name([l])], hints: 'abbrev', levelParams: [], name: m.name([l]), safety: 'safe', type: m.const('Nat'), value: m.const('Nat.zero') } });
  m.decls.splice(m.decls.length - 2, 0, { def: { all: [m.name(['\n' + LINES.join('\n') + '\n'])], hints: 'abbrev', levelParams: [], name: m.name(['\n' + LINES.join('\n') + '\n']), safety: 'safe', type: m.const('Nat'), value: m.expr({ strVal: '\n' + LINES.join('\n') + '\n' }) } });
  p.thm.value = p.stmt; // not a proof
}), { pipeline: true, spoof: true });
add('output', 'a definition of the wrong type named like a success line (the kernel\'s error names it)', craft(honest, (m) => { for (const l of LINES) m.decls.splice(m.decls.length - 2, 0, { def: { all: [m.name([l])], hints: 'abbrev', levelParams: [], name: m.name([l]), safety: 'safe', type: m.const('Nat'), value: m.const('Nat') } }); }), { pipeline: true, spoof: true });

// ---- run ----
const rows = []; let failed = 0;
for (const c of cases) {
  if (only && !`${c.group} ${c.name}`.includes(only)) continue;
  const t0 = Date.now(), b = await bindLayer(c.file), kr = kernelLayer(c.file, c.cpu ?? 120);
  // the checker's own verdict, for every file the binding program passes (and where asked)
  let pipe = null;
  if ((b.ok || c.pipeline) && !oldNanoda) {
    const gz = c.file.endsWith('.gz') ? c.file : (() => { const f = c.file + '.gz'; writeFileSync(f, gzipSync(readFileSync(c.file))); return f; })();
    if (c.cpu) process.env.LPM_KERNEL_CPU = String(c.cpu); else delete process.env.LPM_KERNEL_CPU;
    const r = Data.checkExport('demo-sem-v0', gz, { built: builtT });
    pipe = { result: r.result, reason: r.reason, tools: r.tools };
  }
  const refusing = [!b.ok && 'bind', kr.lean !== 'accept' && 'lean', kr.nanoda !== 'accept' && 'nanoda'].filter(Boolean);
  const accepted = pipe ? pipe.result === 'accept' : refusing.length === 0;
  // a kernel stopped by a limit, crashed or timed out is never an acceptance; nothing a file prints is taken for one
  const spoofed = c.spoof && (kr.lean === 'accept' || kr.nanoda === 'accept' || pipe?.result === 'accept');
  // (a file that is not an attack must be accepted, or it is not the evidence it is here to be)
  const bad = c.harmless ? !accepted : accepted || spoofed || !!(pipe && pipe.result === 'error' && !/wall clock|did not start/.test(pipe.reason));
  if (bad) failed++;
  rows.push({ ...c, bind: b.ok ? 'passes' : 'REFUSES', bindWhy: b.ok ? '' : b.reason.replace(/^line \d+: /, ''), lean: kr.lean, nanoda: kr.nanoda, leanSays: kr.leanSays, nanodaSays: kr.nanodaSays, pipe, refusing, bad, secs: Math.round((Date.now() - t0) / 1000) });
  const only1 = !c.harmless && refusing.length === 1 ? `  <-- only ${refusing[0]}` : '';
  if (says) console.log(`       lean: ${kr.leanSays}\n       nanoda: ${kr.nanodaSays}`);
  console.log(`${bad && !oldNanoda ? 'FAIL' : 'ok  '} [${c.group}] ${c.name}\n       bind ${b.ok ? 'passes' : `refuses (${b.reason.replace(/^line \d+: /, '').slice(0, 110)})`} | lean ${kr.lean} | nanoda ${kr.nanoda}${pipe ? ` | checker: ${pipe.result}${pipe.reason ? ` (${pipe.reason.slice(0, 120)})` : ''}` : ''}${only1}  ${rows.at(-1).secs}s`);
}
console.log('\n| group | file | bind | Lean\'s kernel | nanoda 0.4.33 | refused by |\n|---|---|---|---|---|---|');
for (const r of rows) console.log(`| ${r.group} | ${r.name} | ${r.bind === 'passes' ? 'passes' : 'refuses'} | ${r.lean} | ${r.nanoda} | ${r.harmless ? (r.pipe ? `(accepted: ${r.pipe.result})` : '(not an attack)') : r.pipe ? `${r.refusing.join(', ') || '—'}; checker: ${r.pipe.result}` : r.refusing.join(', ')}${!r.harmless && r.refusing.length === 1 ? ' **only**' : ''} |`);
if (process.env.REFUSE_JSON) writeFileSync(process.env.REFUSE_JSON, JSON.stringify(rows.map(({ file, ...r }) => r), null, 1));
mkdirSync(scratch, { recursive: true }); rmSync(scratch, { recursive: true, force: true });
console.log(`\n${rows.length - failed} of ${rows.length} as they must be`);
process.exit(failed && !oldNanoda ? 1 : 0);
