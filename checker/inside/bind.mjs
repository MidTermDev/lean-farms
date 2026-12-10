#!/usr/bin/env node
// The binding program of the data-only path (DESIGN.md §3.12): reads a `lean4export` file as DATA, never as code.
// Nothing here elaborates, imports or runs anything the file names. Node 18+, no dependencies; the same file runs
// in the checker's sandbox and on a prover's machine (scripts/lf-prove.mjs).
//
//   node bind.mjs table  EXPORT --out TABLE [--trusted T]      a table of our OWN export: every declaration's name
//                                                              hash and structural hash (with --trusted: only the
//                                                              declarations that table lacks, the others must agree)
//   node bind.mjs check  EXPORT --trusted TABLE --standards FILE --standard ID [--built TABLE] [--norm OUT]
//                        [--allow-source] [--max-bytes N]      strict read, normal form, the binding rules; prints
//                                                              one JSON object; exit 0 iff a slot is bound
//   node bind.mjs adapter EXPORT NAME --trusted TABLE --standards FILE --standard ID   the hash and the rendering
//                                                              of an adapter constant (what a sponsor fixes)
// EXPORT may be gzip (.gz by content). Exit codes: 0 bound / written, 1 refused (the reason is in the JSON), 2 usage.
//
// What "identical" means everywhere below: equal structural hashes. An expression's hash is over its kernel term up
// to the names and kinds of binders (which `lean4export` itself does not keep apart: it gives one index to terms
// that differ only there), a declaration's hash is over every field of its record with expressions, levels and
// names by their hashes. Names are hashed component by component, so `«A.B»` is not `A.B`.
import { createReadStream, createWriteStream, readFileSync, writeSync, fsyncSync, openSync, closeSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { createGunzip } from 'node:zlib';

export const VERSION = 'bind-1';
export const AXIOMS = [['propext'], ['Classical', 'choice'], ['Quot', 'sound']];
// names some kernel gives a meaning of its own (arithmetic on literals, string literals, eager reduction, native
// reduction). The pinned environment declares most of them, and then the table decides; one it does not declare may
// not be declared by a stranger, and the two that ask a kernel to run compiled code may not be mentioned at all.
// (Every name nanoda 0.4.17's binary carries for its extensions is on this list and in the pinned table of
// farm-safety-v1.4; Lean 4.36's library no longer carries Lean.reduceBool or Lean.reduceNat.)
const SPECIAL = ['Nat', 'Nat.zero', 'Nat.succ', 'Nat.add', 'Nat.sub', 'Nat.mul', 'Nat.div', 'Nat.mod', 'Nat.gcd', 'Nat.beq', 'Nat.ble', 'Nat.land', 'Nat.lor',
  'Nat.xor', 'Nat.shiftLeft', 'Nat.shiftRight', 'Nat.pow', 'Nat.log2', 'Nat.pred', 'Nat.dec_eq', 'Nat.decEq', 'Nat.decLe', 'Nat.decLt', 'Bool', 'Bool.true', 'Bool.false',
  'String', 'String.mk', 'String.ofList', 'String.ofByteArray', 'String.toList', 'String.data', 'Char', 'Char.mk', 'Char.ofNat', 'Char.ofNatAux', 'List', 'List.nil', 'List.cons',
  'ByteArray', 'ByteArray.mk', 'Array', 'Array.mk', 'UInt8', 'UInt8.ofNat', 'UInt32', 'UInt32.ofNat', 'BitVec', 'BitVec.ofNat', 'Fin', 'Fin.mk', 'OfNat', 'OfNat.ofNat', 'instOfNatNat',
  'Int', 'Int.ofNat', 'Int.negSucc', 'Int.add', 'Int.sub', 'Int.mul', 'Int.neg', 'Int.div', 'Int.mod', 'Int.emod', 'Int.ediv', 'Int.natAbs',
  'Eq', 'Eq.refl', 'Eq.rec', 'HEq', 'HEq.refl', 'Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind', 'Quot.sound', 'propext', 'Classical.choice', 'Nonempty', 'Acc', 'Acc.rec', 'WellFounded',
  'Decidable', 'Decidable.isTrue', 'Decidable.isFalse', 'Decidable.decide', 'True', 'False', 'And', 'Or', 'Not', 'Iff', 'PUnit', 'Unit', 'Prod', 'Sigma', 'Subtype',
  'Lean.reduceBool', 'Lean.reduceNat', 'Lean.ofReduceBool', 'Lean.ofReduceNat', 'Lean.trustCompiler', 'sorryAx', 'lcProof', 'lcUnreachable', 'lcErased', 'lcAny', 'eagerReduce'];
const NATIVE = ['Lean.reduceBool', 'Lean.reduceNat'];
export const LIMITS = { bytes: 256 << 20, line: 4 << 20, names: 2e6, levels: 1e6, exprs: 24e6, decls: 2e6, digits: 100000, render: 48 << 10, renderDepth: 160, adapterDecls: 2000 };

class Refuse extends Error {}
const refuse = (m) => { throw new Refuse(m); };
const sha = (...parts) => { const h = createHash('sha256'); for (const p of parts) h.update(p); return h.digest(); };
const T = (n) => Buffer.from([n]);
const TAG = Object.fromEntries(['anon', 'str', 'num', 'zero', 'succ', 'max', 'imax', 'param', 'bvar', 'sort', 'const', 'app', 'lam', 'forallE', 'letE', 'proj', 'natVal', 'strVal'].map((k, i) => [k, T(i)]));
const isIdx = (x) => Number.isSafeInteger(x) && x >= 0;
const wellFormed = (s) => typeof s === 'string' && !/[\uD800-\uDFFF]/u.test(s);
const keysAre = (o, keys) => { if (o === null || typeof o !== 'object' || Array.isArray(o)) return false; const k = Object.keys(o); return k.length === keys.length && keys.every((x) => Object.prototype.hasOwnProperty.call(o, x)); };
const BINFO = ['default', 'implicit', 'strictImplicit', 'instImplicit'];
const K = { bvar: 1, sort: 2, const: 3, app: 4, lam: 5, forallE: 6, letE: 7, proj: 8, natVal: 9, strVal: 10 };

/** The hash of a name given as its components (strings, or numbers). */
export function nameHashOf(components) {
  let h = sha(TAG.anon);
  for (const c of components) h = typeof c === 'number' ? sha(TAG.num, h, String(c)) : sha(TAG.str, h, Buffer.from(c, 'utf8'));
  return h;
}
const key = (h) => h.toString('latin1');
const dotted = (s) => String(s).split('.');

/** A grown store of fixed-width hashes and integer columns. */
class Store {
  constructor(cols) { this.n = 0; this.cap = 1 << 16; this.h = Buffer.alloc(32 * this.cap); this.c = cols.map(() => new Int32Array(this.cap)); }
  grow() { this.cap *= 2; const h = Buffer.alloc(32 * this.cap); this.h.copy(h, 0, 0, 32 * this.n); this.h = h; this.c = this.c.map((a) => { const b = new Int32Array(this.cap); b.set(a.subarray(0, this.n)); return b; }); }
  push(hash, ...vals) { if (this.n === this.cap) this.grow(); hash.copy(this.h, 32 * this.n); for (let i = 0; i < vals.length; i++) this.c[i][this.n] = vals[i]; return this.n++; }
  hash(i) { return this.h.subarray(32 * i, 32 * i + 32); }
}

/** Reads an export strictly, line by line (a stream: the file is never in memory whole). Every line must be one of
 * the format's records with exactly its keys and types; indices are dense and in order (names from 1, levels from
 * 1, expressions from 0), so a record can only name what came before it; a name is declared at most once. Refuses
 * anything else. When `norm` is a file descriptor, writes the same content there in normal form (our own
 * serialization: one spelling for every record), which is what the kernels are given.
 * Returns the tables: { meta, names, levels, exprs, decls: Map(name key → decl), order, used (names mentioned as
 * constants or as members of a block), normSha256, lines, bytes }. */
export async function read(path, { norm = null, maxBytes = LIMITS.bytes, maxLine = LIMITS.line } = {}) {
  const names = new Store(['pre']); const nameText = [null];
  names.push(sha(TAG.anon), -1);
  const levels = new Store([]); levels.push(sha(TAG.zero));
  // exprs: kind, a, b, c (children or payload), loose (1 + the largest loose bound variable, 0: closed)
  const exprs = new Store(['kind', 'a', 'b', 'c', 'loose']); const lits = new Map();
  const decls = new Map(), order = [], used = new Uint8Array(1 << 16); let usedArr = used;
  const use = (n) => { if (n >= usedArr.length) { const b = new Uint8Array(Math.max(usedArr.length * 2, n + 1)); b.set(usedArr); usedArr = b; } usedArr[n] = 1; };
  // a name and a level are written once (the exporter keeps a table of them; nanoda's reader refuses a second
  // record of the same name, Lean's takes it: here it is refused, so that the two are never asked)
  const once = new Set(), first = (h, what) => { const k = key(h); if (once.has(k)) refuse(`${what}: written twice`); once.add(k); return h; };
  const nh = createHash('sha256'); const out = []; let outLen = 0;
  const emit = (s) => { nh.update(s); nh.update('\n'); if (norm !== null) { out.push(s, '\n'); outLen += s.length + 1; if (outLen > 1 << 20) flush(); } };
  const flush = () => { if (out.length) { writeSync(norm, out.join('')); out.length = 0; outLen = 0; } };
  const nm = (i, what) => (isIdx(i) && i < names.n ? i : refuse(`${what}: no such name ${i}`));
  const realName = (i, what) => (nm(i, what) > 0 ? i : refuse(`${what}: the anonymous name`));
  const lv = (i, what) => (isIdx(i) && i < levels.n ? i : refuse(`${what}: no such level ${i}`));
  const ex = (i, what) => (isIdx(i) && i < exprs.n ? i : refuse(`${what}: no such expression ${i}`));
  const loose = (i) => exprs.c[4][i];
  const nameList = (a, what) => { if (!Array.isArray(a) || a.length > 4096) refuse(`${what}: a list of names`); return a.map((i) => realName(i, what)); };
  const num = (x, what, max = 2 ** 31 - 1) => (isIdx(x) && x <= max ? x : refuse(`${what}: a number from 0 to ${max}`));
  const bool = (x, what) => (typeof x === 'boolean' ? x : refuse(`${what}: true or false`));
  const hx = (h) => h.toString('hex');
  const declare = (d) => {
    const k = key(names.hash(d.name));
    if (decls.has(k)) refuse(`declared twice: ${show(d.name)}`);
    if (decls.size >= LIMITS.decls) refuse('too many declarations');
    decls.set(k, d); order.push(d); declared.add(d.name);
  };
  // Declarations come in dependency order, as the exporter writes them: when a declaration record ends, every
  // constant its expressions (and those written since the record before it) mention is declared, by an earlier
  // record or by this one (a type and its constructors and recursors mention each other inside one record).
  // nanoda checks a file in the order it is written and stops on a use before the declaration; Lean's replay
  // sorts by dependency itself: here such a file is refused, so that the two are never asked.
  const declared = new Set(), pending = new Set();
  const mention = (n) => { use(n); if (!declared.has(n)) pending.add(n); };
  const inOrder = () => { for (const n of pending) { if (declared.has(n)) pending.delete(n); else refuse(`used before it is declared: ${show(n)}`); } };
  const show = (i) => nameString(names, nameText, i);
  const safeDecl = (o, what) => { if (bool(o.isUnsafe, `${what}.isUnsafe`)) refuse(`an unsafe declaration: ${show(o.name)}`); };
  // one declaration record: checks, hash, normal form of its fields (returned as a JSON fragment)
  const levelParams = (a, what) => nameList(a, `${what}.levelParams`);
  const hNames = (a) => a.map((i) => hx(names.hash(i)));
  const declHash = (fields) => sha('D', JSON.stringify(fields));

  let lineNo = 0, bytes = 0, meta = null;
  const line = (text) => {
    lineNo++;
    let o;
    try { o = JSON.parse(text); } catch { refuse('not JSON'); }
    if (o === null || typeof o !== 'object' || Array.isArray(o)) refuse('not an object');
    if (lineNo === 1) {
      if (!keysAre(o, ['meta']) || !keysAre(o.meta, ['exporter', 'format', 'lean']) || !keysAre(o.meta.exporter, ['name', 'version']) || !keysAre(o.meta.format, ['version']) || !keysAre(o.meta.lean, ['githash', 'version'])
        || ![o.meta.exporter.name, o.meta.exporter.version, o.meta.format.version, o.meta.lean.githash, o.meta.lean.version].every((s) => typeof s === 'string' && /^[A-Za-z0-9._+-]{1,64}$/.test(s))) refuse('the first line is not the export\'s meta record');
      meta = `{"meta":{"exporter":{"name":${JSON.stringify(o.meta.exporter.name)},"version":${JSON.stringify(o.meta.exporter.version)}},"format":{"version":${JSON.stringify(o.meta.format.version)}},"lean":{"githash":${JSON.stringify(o.meta.lean.githash)},"version":${JSON.stringify(o.meta.lean.version)}}}}`;
      if (o.meta.format.version !== '3.1.0') refuse(`export format ${o.meta.format.version}: this reader knows 3.1.0`);
      return emit(meta);
    }
    const ks = Object.keys(o);
    if (ks.length === 2 && 'in' in o) {
      if (o.in !== names.n) refuse(`name index ${o.in}: expected ${names.n}`);
      if (names.n >= LIMITS.names) refuse('too many names');
      if ('str' in o) {
        const d = o.str;
        if (!keysAre(d, ['pre', 'str']) || !wellFormed(d.str) || d.str.length > 4096) refuse('name: {pre, str}');
        nm(d.pre, 'name'); names.push(first(sha(TAG.str, names.hash(d.pre), Buffer.from(d.str, 'utf8')), 'a name'), d.pre); nameText.push(d.str);
        return emit(`{"in":${o.in},"str":{"pre":${d.pre},"str":${JSON.stringify(d.str)}}}`);
      }
      if ('num' in o) {
        const d = o.num;
        if (!keysAre(d, ['i', 'pre']) || !isIdx(d.i)) refuse('name: {pre, i}');
        nm(d.pre, 'name'); names.push(first(sha(TAG.num, names.hash(d.pre), String(d.i)), 'a name'), d.pre); nameText.push(d.i);
        return emit(`{"in":${o.in},"num":{"i":${d.i},"pre":${d.pre}}}`);
      }
      refuse('name: str or num');
    }
    if (ks.length === 2 && 'il' in o) {
      if (o.il !== levels.n) refuse(`level index ${o.il}: expected ${levels.n}`);
      if (levels.n >= LIMITS.levels) refuse('too many levels');
      if ('succ' in o) { lv(o.succ, 'succ'); levels.push(first(sha(TAG.succ, levels.hash(o.succ)), 'a level')); return emit(`{"il":${o.il},"succ":${o.succ}}`); }
      for (const k of ['max', 'imax']) if (k in o) {
        const a = o[k];
        if (!Array.isArray(a) || a.length !== 2) refuse(`${k}: two levels`);
        lv(a[0], k); lv(a[1], k); levels.push(first(sha(TAG[k], levels.hash(a[0]), levels.hash(a[1])), 'a level'));
        return emit(`{"il":${o.il},"${k}":[${a[0]},${a[1]}]}`);
      }
      if ('param' in o) { realName(o.param, 'param'); levels.push(first(sha(TAG.param, names.hash(o.param)), 'a level')); return emit(`{"il":${o.il},"param":${o.param}}`); }
      refuse('level: succ, max, imax or param');
    }
    if (ks.length === 2 && 'ie' in o) {
      const i = o.ie;
      if (i !== exprs.n) refuse(`expression index ${i}: expected ${exprs.n}`);
      if (exprs.n >= LIMITS.exprs) refuse('too many expressions');
      if ('app' in o) {
        const d = o.app; if (!keysAre(d, ['arg', 'fn'])) refuse('app: {fn, arg}');
        ex(d.fn, 'app'); ex(d.arg, 'app');
        exprs.push(sha(TAG.app, exprs.hash(d.fn), exprs.hash(d.arg)), K.app, d.fn, d.arg, 0, Math.max(loose(d.fn), loose(d.arg)));
        return emit(`{"app":{"arg":${d.arg},"fn":${d.fn}},"ie":${i}}`);
      }
      if ('bvar' in o) { num(o.bvar, 'bvar', 2 ** 30); exprs.push(sha(TAG.bvar, String(o.bvar)), K.bvar, o.bvar, 0, 0, o.bvar + 1); return emit(`{"bvar":${o.bvar},"ie":${i}}`); }
      if ('const' in o) {
        const d = o.const; if (!keysAre(d, ['name', 'us']) || !Array.isArray(d.us) || d.us.length > 256) refuse('const: {name, us}');
        realName(d.name, 'const'); d.us.forEach((u) => lv(u, 'const'));
        mention(d.name);
        exprs.push(sha(TAG.const, names.hash(d.name), ...d.us.map((u) => levels.hash(u))), K.const, d.name, d.us.length, 0, 0);
        return emit(`{"const":{"name":${d.name},"us":[${d.us.join(',')}]},"ie":${i}}`);
      }
      for (const k of ['lam', 'forallE']) if (k in o) {
        const d = o[k]; if (!keysAre(d, ['binderInfo', 'body', 'name', 'type']) || !BINFO.includes(d.binderInfo)) refuse(`${k}: {name, type, body, binderInfo}`);
        nm(d.name, k); ex(d.type, k); ex(d.body, k);
        exprs.push(sha(TAG[k], exprs.hash(d.type), exprs.hash(d.body)), K[k], d.type, d.body, d.name, Math.max(loose(d.type), loose(d.body) - 1, 0));
        return k === 'lam' ? emit(`{"ie":${i},"lam":{"binderInfo":"${d.binderInfo}","body":${d.body},"name":${d.name},"type":${d.type}}}`)
          : emit(`{"forallE":{"binderInfo":"${d.binderInfo}","body":${d.body},"name":${d.name},"type":${d.type}},"ie":${i}}`);
      }
      if ('letE' in o) {
        const d = o.letE; if (!keysAre(d, ['body', 'name', 'nondep', 'type', 'value']) || d.nondep !== false) refuse('letE: {name, type, value, body, nondep: false}');
        nm(d.name, 'letE'); ex(d.type, 'letE'); ex(d.value, 'letE'); ex(d.body, 'letE');
        // (the value's index is kept beside the table: three children do not fit the columns)
        lits.set(i, d.value);
        exprs.push(sha(TAG.letE, exprs.hash(d.type), exprs.hash(d.value), exprs.hash(d.body)), K.letE, d.type, d.body, d.name, Math.max(loose(d.type), loose(d.value), loose(d.body) - 1, 0));
        return emit(`{"ie":${i},"letE":{"body":${d.body},"name":${d.name},"nondep":false,"type":${d.type},"value":${d.value}}}`);
      }
      if ('proj' in o) {
        const d = o.proj; if (!keysAre(d, ['idx', 'struct', 'typeName'])) refuse('proj: {typeName, idx, struct}');
        realName(d.typeName, 'proj'); num(d.idx, 'proj.idx'); ex(d.struct, 'proj'); mention(d.typeName);
        exprs.push(sha(TAG.proj, names.hash(d.typeName), exprs.hash(d.struct), String(d.idx)), K.proj, d.typeName, d.struct, d.idx, loose(d.struct));
        return emit(`{"ie":${i},"proj":{"idx":${d.idx},"struct":${d.struct},"typeName":${d.typeName}}}`);
      }
      if ('sort' in o) { lv(o.sort, 'sort'); exprs.push(sha(TAG.sort, levels.hash(o.sort)), K.sort, o.sort, 0, 0, 0); return emit(`{"ie":${i},"sort":${o.sort}}`); }
      if ('natVal' in o) {
        if (typeof o.natVal !== 'string' || !/^(0|[1-9][0-9]*)$/.test(o.natVal) || o.natVal.length > LIMITS.digits) refuse('natVal: a decimal numeral');
        lits.set(i, o.natVal); exprs.push(sha(TAG.natVal, o.natVal), K.natVal, 0, 0, 0, 0); return emit(`{"ie":${i},"natVal":"${o.natVal}"}`);
      }
      if ('strVal' in o) {
        if (!wellFormed(o.strVal)) refuse('strVal: a string');
        lits.set(i, o.strVal); exprs.push(sha(TAG.strVal, Buffer.from(o.strVal, 'utf8')), K.strVal, 0, 0, 0, 0); return emit(`{"ie":${i},"strVal":${JSON.stringify(o.strVal)}}`);
      }
      refuse(`expression: unknown kind (${ks.filter((k) => k !== 'ie').join()})`); // mdata among them: the exporter leaves it out
    }
    if (ks.length !== 1) refuse('unknown record');
    const kind = ks[0], d = o[kind];
    const common = (keys) => { if (!keysAre(d, keys)) refuse(`${kind}: {${keys.join(', ')}}`); realName(d.name, kind); ex(d.type, kind); if (loose(d.type)) refuse(`${kind}: a type with a loose bound variable`); return levelParams(d.levelParams, kind); };
    const closedValue = () => { ex(d.value, kind); if (loose(d.value)) refuse(`${kind}: a value with a loose bound variable`); };
    const H = (i) => hx(exprs.hash(i)), N = (i) => hx(names.hash(i));
    if (kind === 'axiom') {
      const lps = common(['isUnsafe', 'levelParams', 'name', 'type']); safeDecl(d, kind);
      declare({ kind, name: d.name, lps, type: d.type, hash: declHash([kind, N(d.name), hNames(lps), H(d.type)]) }); inOrder();
      return emit(`{"axiom":{"isUnsafe":false,"levelParams":[${lps.join(',')}],"name":${d.name},"type":${d.type}}}`);
    }
    if (kind === 'def') {
      const lps = common(['all', 'hints', 'levelParams', 'name', 'safety', 'type', 'value']); closedValue();
      if (d.safety !== 'safe') refuse(`a definition that is not safe (${String(d.safety).slice(0, 16)}): ${show(d.name)}`);
      let hints;
      if (d.hints === 'opaque' || d.hints === 'abbrev') hints = `"${d.hints}"`;
      else if (keysAre(d.hints, ['regular']) && isIdx(d.hints.regular) && d.hints.regular < 2 ** 32) hints = `{"regular":${d.hints.regular}}`;
      else refuse('def.hints');
      const all = nameList(d.all, 'def.all');
      declare({ kind, name: d.name, lps, type: d.type, value: d.value, all, hash: declHash([kind, N(d.name), hNames(lps), H(d.type), H(d.value), hints, hNames(all)]) }); inOrder();
      return emit(`{"def":{"all":[${all.join(',')}],"hints":${hints},"levelParams":[${lps.join(',')}],"name":${d.name},"safety":"safe","type":${d.type},"value":${d.value}}}`);
    }
    if (kind === 'thm') {
      const lps = common(['all', 'levelParams', 'name', 'type', 'value']); closedValue();
      const all = nameList(d.all, 'thm.all');
      declare({ kind, name: d.name, lps, type: d.type, value: d.value, all, hash: declHash([kind, N(d.name), hNames(lps), H(d.type), H(d.value), hNames(all)]) }); inOrder();
      return emit(`{"thm":{"all":[${all.join(',')}],"levelParams":[${lps.join(',')}],"name":${d.name},"type":${d.type},"value":${d.value}}}`);
    }
    if (kind === 'opaque') {
      const lps = common(['all', 'isUnsafe', 'levelParams', 'name', 'type', 'value']); closedValue(); safeDecl(d, kind);
      const all = nameList(d.all, 'opaque.all');
      declare({ kind, name: d.name, lps, type: d.type, value: d.value, all, hash: declHash([kind, N(d.name), hNames(lps), H(d.type), H(d.value), hNames(all)]) }); inOrder();
      return emit(`{"opaque":{"all":[${all.join(',')}],"isUnsafe":false,"levelParams":[${lps.join(',')}],"name":${d.name},"type":${d.type},"value":${d.value}}}`);
    }
    if (kind === 'quot') {
      const lps = common(['kind', 'levelParams', 'name', 'type']);
      if (!['type', 'ctor', 'lift', 'ind'].includes(d.kind)) refuse('quot.kind');
      declare({ kind, name: d.name, lps, type: d.type, hash: declHash([kind, N(d.name), hNames(lps), H(d.type), d.kind]) }); inOrder();
      return emit(`{"quot":{"kind":"${d.kind}","levelParams":[${lps.join(',')}],"name":${d.name},"type":${d.type}}}`);
    }
    if (kind === 'inductive') {
      if (!keysAre(d, ['ctors', 'recs', 'types']) || ![d.ctors, d.recs, d.types].every((a) => Array.isArray(a) && a.length <= 4096) || !d.types.length) refuse('inductive: {types, ctors, recs}');
      const part = (keys, x, what) => { if (!keysAre(x, keys)) refuse(`${what}: {${keys.join(', ')}}`); realName(x.name, what); ex(x.type, what); if (loose(x.type)) refuse(`${what}: a type with a loose bound variable`); safeDecl(x, what); return levelParams(x.levelParams, what); };
      const block = [], group = { types: [], ctors: [], recs: [] };
      const types = d.types.map((x) => {
        const lps = part(['all', 'ctors', 'isRec', 'isReflexive', 'isUnsafe', 'levelParams', 'name', 'numIndices', 'numNested', 'numParams', 'type'], x, 'inductive type');
        const all = nameList(x.all, 'all'), ctors = nameList(x.ctors, 'ctors'); all.forEach(use); ctors.forEach(use);
        [x.numIndices, x.numNested, x.numParams].forEach((n) => num(n, 'inductive type')); bool(x.isRec, 'isRec'); bool(x.isReflexive, 'isReflexive');
        block.push({ kind: 'induct', name: x.name, lps, type: x.type, members: [...all, ...ctors], group, m: { numParams: x.numParams, numIndices: x.numIndices, numNested: x.numNested, isRec: x.isRec, isReflexive: x.isReflexive, ctors },
          hash: declHash(['induct', N(x.name), hNames(lps), H(x.type), x.numParams, x.numIndices, hNames(all), hNames(ctors), x.numNested, x.isRec, x.isReflexive]) });
        return `{"all":[${all.join(',')}],"ctors":[${ctors.join(',')}],"isRec":${x.isRec},"isReflexive":${x.isReflexive},"isUnsafe":false,"levelParams":[${lps.join(',')}],"name":${x.name},"numIndices":${x.numIndices},"numNested":${x.numNested},"numParams":${x.numParams},"type":${x.type}}`;
      });
      const ctors = d.ctors.map((x) => {
        const lps = part(['cidx', 'induct', 'isUnsafe', 'levelParams', 'name', 'numFields', 'numParams', 'type'], x, 'constructor');
        realName(x.induct, 'induct'); use(x.induct); [x.cidx, x.numFields, x.numParams].forEach((n) => num(n, 'constructor'));
        block.push({ kind: 'ctor', name: x.name, lps, type: x.type, members: [x.induct], group, m: { induct: x.induct, cidx: x.cidx, numParams: x.numParams, numFields: x.numFields }, hash: declHash(['ctor', N(x.name), hNames(lps), H(x.type), N(x.induct), x.cidx, x.numParams, x.numFields]) });
        return `{"cidx":${x.cidx},"induct":${x.induct},"isUnsafe":false,"levelParams":[${lps.join(',')}],"name":${x.name},"numFields":${x.numFields},"numParams":${x.numParams},"type":${x.type}}`;
      });
      const recs = d.recs.map((x) => {
        const lps = part(['all', 'isUnsafe', 'k', 'levelParams', 'name', 'numIndices', 'numMinors', 'numMotives', 'numParams', 'rules', 'type'], x, 'recursor');
        const all = nameList(x.all, 'all'); all.forEach(use);
        [x.numIndices, x.numMinors, x.numMotives, x.numParams].forEach((n) => num(n, 'recursor')); bool(x.k, 'k');
        if (!Array.isArray(x.rules) || x.rules.length > 4096) refuse('recursor.rules');
        const rhs = [];
        const rules = x.rules.map((r) => {
          if (!keysAre(r, ['ctor', 'nfields', 'rhs'])) refuse('rule: {ctor, nfields, rhs}');
          realName(r.ctor, 'rule'); use(r.ctor); num(r.nfields, 'rule'); ex(r.rhs, 'rule'); if (loose(r.rhs)) refuse('rule: a loose bound variable'); rhs.push(r.rhs);
          return [`{"ctor":${r.ctor},"nfields":${r.nfields},"rhs":${r.rhs}}`, [N(r.ctor), r.nfields, H(r.rhs)]];
        });
        block.push({ kind: 'rec', name: x.name, lps, type: x.type, rhs, members: [...all, ...x.rules.map((r) => r.ctor)], group, m: { numParams: x.numParams, numIndices: x.numIndices, numMotives: x.numMotives, numMinors: x.numMinors, k: x.k, rules: x.rules.map((r) => [r.ctor, r.nfields]) },
          hash: declHash(['rec', N(x.name), hNames(lps), H(x.type), hNames(all), x.numParams, x.numIndices, x.numMotives, x.numMinors, x.k, rules.map((r) => r[1])]) });
        return `{"all":[${all.join(',')}],"isUnsafe":false,"k":${x.k},"levelParams":[${lps.join(',')}],"name":${x.name},"numIndices":${x.numIndices},"numMinors":${x.numMinors},"numMotives":${x.numMotives},"numParams":${x.numParams},"rules":[${rules.map((r) => r[0]).join(',')}],"type":${x.type}}`;
      });
      // the block is self-contained: every type lists exactly the block's types and exactly its own constructor
      // records, every constructor belongs to a type of the block, every recursor lists the block's types (as the
      // exporter writes it, without exception in the pinned environment's 3,006 blocks). A replay builds the
      // kernel's declaration from these lists, so a list that names something else (a type of another block, a
      // record that is not a constructor) would make a kernel check another thing than the records say.
      const B = d.types.map((x) => x.name), same = (p, q) => p.length === q.length && p.every((v, i) => v === q[i]);
      for (const x of d.types) if (!same(x.all, B) || !same(x.ctors, d.ctors.filter((c) => c.induct === x.name).map((c) => c.name))) refuse(`an inductive block that is not self-contained: ${show(x.name)}`);
      for (const c of d.ctors) if (!B.includes(c.induct)) refuse(`a constructor of a type outside its block: ${show(c.name)}`);
      for (const r of d.recs) if (!same(r.all, B)) refuse(`a recursor of types outside its block: ${show(r.name)}`);
      for (const m of block) group[m.kind === 'induct' ? 'types' : m.kind === 'ctor' ? 'ctors' : 'recs'].push(m);
      block.forEach(declare); inOrder();
      return emit(`{"inductive":{"ctors":[${ctors.join(',')}],"recs":[${recs.join(',')}],"types":[${types.join(',')}]}}`);
    }
    refuse(`unknown record (${String(kind).slice(0, 24)})`);
  };

  const dec = new TextDecoder('utf-8', { fatal: true });
  const src = createReadStream(path, { highWaterMark: 1 << 20 });
  const head = await new Promise((ok, no) => { src.once('readable', () => { const b = src.read(2); if (b) src.unshift(b); ok(b); }); src.once('error', no); src.once('end', () => ok(null)); });
  const stream = head && head[0] === 0x1f && head[1] === 0x8b ? src.pipe(createGunzip()) : src;
  let rest = null;
  try {
    for await (const chunk of stream) {
      bytes += chunk.length;
      if (bytes > maxBytes) refuse(`larger than ${maxBytes} bytes`);
      let buf = rest ? Buffer.concat([rest, chunk]) : chunk, s = 0, e;
      while ((e = buf.indexOf(10, s)) >= 0) {
        if (e - s > maxLine) refuse('a line is too long');
        let text; try { text = dec.decode(buf.subarray(s, e)); } catch { lineNo++; refuse('not UTF-8'); }
        line(text); s = e + 1;
      }
      rest = s < buf.length ? buf.subarray(s) : null;
      if (rest && rest.length > maxLine) refuse('a line is too long');
    }
    if (rest) refuse('the last line does not end');
    if (!meta) refuse('empty');
  } catch (e) {
    stream.destroy(); src.destroy();
    if (e instanceof Refuse) throw new Refuse(`line ${lineNo}: ${e.message}`);
    if (e && (e.code === 'Z_DATA_ERROR' || e.code === 'Z_BUF_ERROR' || /zlib|header|unexpected end/i.test(String(e.message)))) throw new Refuse('not a gzip file that ends');
    throw e;
  }
  if (norm !== null) { flush(); fsyncSync(norm); }
  return { meta, names, nameText, levels, exprs, lits, decls, order, used: usedArr, normSha256: nh.digest('hex'), lines: lineNo, bytes, show };
}

// characters a shown name may not carry: controls, zero-width and bidirectional marks, line separators, the closing quote
const UNSHOWN = new RegExp('[\\u0000-\\u001f\\u007f-\\u009f\\u200b-\\u200f\\u2028-\\u202e\\u2060-\\u206f\\ufeff\\u00bb]', 'g');
/** A name for a message or a page: its components joined by dots, a component that is not a plain identifier in «». */
function nameString(names, nameText, i) {
  const parts = [];
  for (let n = i, k = 0; n > 0; n = names.c[0][n]) { if (++k > 64) { parts.push('…'); break; } const t = nameText[n]; parts.push(typeof t === 'number' ? String(t) : /^[A-Za-z_][A-Za-z0-9_'!?]*$/.test(t) ? t : `«${[...t].slice(0, 48).join('').replace(UNSHOWN, '?')}»`); }
  return parts.reverse().join('.') || '[anonymous]';
}

// ------------------------------------------------------------------ tables

/** A table: Map(name key → declaration hash as a 32-byte latin1 string), with the export's meta line. The file is
 * "lean-farms table v1\n", the meta line, then "<name hash> <declaration hash>\n" in hex, sorted. */
export function loadTable(path) {
  const text = readFileSync(path, 'latin1'), lines = text.split('\n');
  if (lines[0] !== 'lean-farms table v1' || lines.at(-1) !== '') throw new Error(`${path}: not a table`);
  const m = new Map();
  for (let i = 2; i < lines.length - 1; i++) {
    if (!/^[0-9a-f]{64} [0-9a-f]{64}$/.test(lines[i])) throw new Error(`${path}: line ${i + 1}`);
    m.set(Buffer.from(lines[i].slice(0, 64), 'hex').toString('latin1'), Buffer.from(lines[i].slice(65), 'hex').toString('latin1'));
  }
  return { meta: lines[1], map: m, sha256: createHash('sha256').update(text, 'latin1').digest('hex') };
}
/** Every name mentioned as a constant, as a projection's structure or as a member of an inductive block is declared:
 * an export that leaves a declaration out is refused here, not by a kernel's error message. (The `all` list of a
 * definition, theorem or opaque constant is not a mention: it names the block the declaration was elaborated in,
 * whose other members the exporter leaves out when nothing uses them, and no kernel reads it.) */
function closed(x) {
  for (let i = 1; i < x.names.n; i++) if (x.used[i] && !x.decls.has(key(x.names.hash(i)))) refuse(`not declared in the export: ${x.show(i)}`);
}
/** An expression is written once: no two records have one structural hash (the exporter keeps a table of them, up
 * to the names and kinds of binders, which is this hash's notion too: none of the 13.8 million expressions of the
 * pinned environment's export repeats). nanoda's reader stops on a repeated expression and Lean's takes it; here
 * it is refused, so that the two are never asked. Sorted indices, not a set: an export has millions. */
function expressionsOnce(x) {
  const n = x.exprs.n, h = x.exprs.h, idx = new Uint32Array(n);
  for (let i = 0; i < n; i++) idx[i] = i;
  idx.sort((a, b) => h.compare(h, 32 * b, 32 * b + 32, 32 * a, 32 * a + 32));
  for (let i = 1; i < n; i++) if (h.compare(h, 32 * idx[i], 32 * idx[i] + 32, 32 * idx[i - 1], 32 * idx[i - 1] + 32) === 0) refuse(`an expression written twice (records ${Math.min(idx[i], idx[i - 1])} and ${Math.max(idx[i], idx[i - 1])})`);
}
/** What a declaration's record says about it beyond its terms, recomputed (DESIGN.md §3.12, rule 14). A kernel
 * checks a declaration it builds from the record's terms; several fields of the record it never reads, or reads in
 * one kernel and not the other (Lean's replay regenerates an inductive type's flags; nanoda checks some of them).
 * A record whose fields are not what the terms give is refused here, whatever a kernel would say. Recomputed, as
 * Lean computes them, syntactically:
 *   a definition's, theorem's or opaque constant's block list: it holds the declaration's own name;
 *   an inductive type: numIndices (its binders less numParams), isRec (a constructor field mentions a type of the
 *     block), isReflexive (a constructor binder is a function type that mentions one), numNested (0: a block
 *     with a nested occurrence is refused, its auxiliary types are not rebuilt here), one list of universe
 *     parameters and one numParams through the block;
 *   a constructor: its type's place in the list (cidx), numParams, numFields (its binders less numParams);
 *   a recursor: named `T.rec` for a type T of the block, T's numParams and numIndices, one motive a type, one minor
 *     premise a constructor, a rule a constructor of T in order with its numFields, and k (one type, in Prop, one
 *     constructor, no fields).
 * A recursor's type and rules' right-hand sides are terms: both kernels rebuild and compare them.
 * NOT recomputable from the terms, and left as the file gives them: a definition's reducibility hint (`abbrev`,
 * `opaque`, `regular h`: Lean sets the height from the definition as written, before recursion is compiled away;
 * 10,069 of the pinned environment's definitions carry another height than their kernel term gives) and the other
 * names of a definition's block list. Both steer unfolding or record how a declaration was written; no kernel's
 * answer about a term's type depends on them.
 * `trusted(d)`: declarations of the pinned tables are not looked at (rule 8 holds them to the table).
 * Returns null, or what is wrong. */
export function metadata(x, d) {
  const [kind, a, b] = x.exprs.c, nm = (i) => x.show(i);
  const binders = (e) => { const doms = []; while (kind[e] === K.forallE) { doms.push(a[e]); e = b[e]; } return { doms, end: e }; };
  const mentions = (root, set) => {
    const seen = new Set(), stack = [root];
    while (stack.length) {
      const i = stack.pop(); if (seen.has(i)) continue; seen.add(i);
      switch (kind[i]) { case K.const: if (set.has(a[i])) return true; break; case K.app: case K.lam: case K.forallE: stack.push(a[i], b[i]); break; case K.letE: stack.push(a[i], b[i], x.lits.get(i)); break; case K.proj: stack.push(b[i]); break; default: }
    }
    return false;
  };
  // a block type inside an argument of an application of something that is not a block type: a nested occurrence
  const nested = (root, set) => {
    const seen = new Set(), stack = [root];
    while (stack.length) {
      const i = stack.pop(); if (seen.has(i)) continue; seen.add(i);
      if (kind[i] === K.app) {
        const args = []; let f = i; while (kind[f] === K.app) { args.push(b[f]); f = a[f]; }
        if (!(kind[f] === K.const && set.has(a[f])) && args.some((y) => mentions(y, set))) return true;
        stack.push(f, ...args);
      } else if (kind[i] === K.lam || kind[i] === K.forallE) stack.push(a[i], b[i]); else if (kind[i] === K.letE) stack.push(a[i], b[i], x.lits.get(i)); else if (kind[i] === K.proj) stack.push(b[i]);
    }
    return false;
  };
  // the block a definition, a theorem or an opaque constant names always holds its own name (the rest of that
  // list, and a definition's reducibility hint, are not recomputable from the terms: see the note above)
  if (d.all) return d.all.includes(d.name) ? null : `${nm(d.name)}: its block list does not hold its own name`;
  if (!d.group) return null;
  const g = d.group, T = new Set(g.types.map((t) => t.name)), same = (p, q) => p.length === q.length && p.every((v, i) => v === q[i]);
  const ctorsOf = (t) => g.ctors.filter((c) => c.m.induct === t.name);
  if (d.kind === 'induct') {
    const { doms } = binders(d.type), cs = ctorsOf(d);
    if (d.m.numParams !== g.types[0].m.numParams || !same(d.lps, g.types[0].lps)) return `${nm(d.name)}: the types of one block do not share their parameters`;
    if (doms.length - d.m.numParams !== d.m.numIndices) return `${nm(d.name)}: declared with ${d.m.numIndices} indices, its type has ${doms.length - d.m.numParams}`;
    let rec = false, refl = false, nest = false;
    for (const c of g.ctors) { const bs = binders(c.type).doms; for (let i = 0; i < bs.length; i++) { const dom = bs[i]; if (!mentions(dom, T)) continue; if (i >= c.m.numParams) rec = true; if (kind[dom] === K.forallE) refl = true; if (nested(dom, T)) nest = true; } }
    void cs;
    if (nest !== (d.m.numNested !== 0)) return `${nm(d.name)}: declared with ${d.m.numNested} nested occurrences, its constructors say otherwise`;
    if (nest) return `${nm(d.name)}: a block with a nested occurrence of its types (its auxiliary types are not rebuilt here: such a type is taken only from the pinned environment)`;
    if (d.m.isRec !== rec) return `${nm(d.name)}: declared ${d.m.isRec ? '' : 'not '}recursive, its constructors say otherwise`;
    if (d.m.isReflexive !== refl) return `${nm(d.name)}: declared ${d.m.isReflexive ? '' : 'not '}reflexive, its constructors say otherwise`;
    return null;
  }
  if (d.kind === 'ctor') {
    const t = g.types.find((y) => y.name === d.m.induct), n = binders(d.type).doms.length;
    if (!same(d.lps, t.lps)) return `${nm(d.name)}: other universe parameters than its type`;
    if (d.m.numParams !== t.m.numParams || d.m.numFields !== n - t.m.numParams) return `${nm(d.name)}: declared with ${d.m.numParams} parameters and ${d.m.numFields} fields, its type has ${n} binders and ${nm(t.name)} ${t.m.numParams} parameters`;
    if (t.m.ctors[d.m.cidx] !== d.name) return `${nm(d.name)}: declared as constructor ${d.m.cidx}, which it is not in its type's list`;
    return null;
  }
  // a recursor
  if (g.types.some((t) => t.m.numNested !== 0)) return null; // (refused at its type)
  const t = g.types.find((y) => key(sha(TAG.str, x.names.hash(y.name), Buffer.from('rec'))) === key(x.names.hash(d.name)));
  if (!t) return `${nm(d.name)}: a recursor that is not T.rec for a type T of its block`;
  const cs = ctorsOf(t), end = binders(t.type).end, total = g.ctors.length;
  const k = g.types.length === 1 && kind[end] === K.sort && a[end] === 0 && cs.length === 1 && cs[0].m.numFields === 0;
  if (d.m.numParams !== t.m.numParams || d.m.numIndices !== t.m.numIndices || d.m.numMotives !== g.types.length || d.m.numMinors !== total) return `${nm(d.name)}: its counts of parameters, indices, motives or minor premises are not its block's`;
  if (!same(d.m.rules.map((r) => r[0]), t.m.ctors) || d.m.rules.some((r, i) => r[1] !== cs.find((c) => c.name === t.m.ctors[i])?.m.numFields)) return `${nm(d.name)}: its rules are not one a constructor of ${nm(t.name)}, in order, with that constructor's fields`;
  if (d.m.k !== k) return `${nm(d.name)}: declared ${d.m.k ? 'with' : 'without'} K, which its type ${k ? 'has' : 'does not have'}`;
  return null;
}
/** The table of one of our own exports. With `base`, only what `base` lacks; what both have must agree. */
export function tableOf(x, base = null) {
  closed(x);
  if (base && base.meta !== x.meta) refuse('the export is of another toolchain than the trusted table');
  const rows = [];
  for (const d of x.order) {
    const k = key(x.names.hash(d.name)), t = base?.map.get(k);
    if (t !== undefined) { if (t !== key(d.hash)) refuse(`differs from the trusted table: ${x.show(d.name)}`); continue; }
    rows.push(`${x.names.hash(d.name).toString('hex')} ${d.hash.toString('hex')}`);
  }
  rows.sort();
  return `lean-farms table v1\n${x.meta}\n${rows.map((r) => r + '\n').join('')}`;
}

// ------------------------------------------------------------------ the binding rules

/** The rules that hold of the whole file, whatever it claims to prove (DESIGN.md §3.12 "File rules"). Returns the
 * count of the stranger's declarations. `tables`: the trusted table and, when there is one, the build's. */
function fileRules(x, tables) {
  const [trusted] = tables;
  if (x.meta !== trusted.meta) refuse(`exported by another toolchain than the pinned one (${x.meta.slice(0, 200)})`);
  closed(x);
  expressionsOnce(x);
  const axioms = new Set(AXIOMS.map((a) => key(nameHashOf(a)))), special = new Set(SPECIAL.map((n) => key(nameHashOf(dotted(n)))));
  for (const n of NATIVE) if (x.decls.has(key(nameHashOf(dotted(n))))) refuse(`depends on ${n} (native evaluation)`);
  let strangers = 0;
  for (const d of x.order) {
    const k = key(x.names.hash(d.name));
    let known = false;
    for (const t of tables) { const h = t.map.get(k); if (h !== undefined) { if (h !== key(d.hash)) refuse(`${x.show(d.name)} is not the pinned ${t === trusted ? 'environment' : 'build'}'s declaration of that name`); known = true; } }
    if (d.kind === 'axiom' && !(axioms.has(k) && known)) refuse(`an axiom other than propext, Classical.choice and Quot.sound: ${x.show(d.name)}`);
    if (known) continue;
    if (d.kind === 'quot') refuse(`a quotient declaration that is not the pinned one: ${x.show(d.name)}`);
    if (special.has(k)) refuse(`declares ${x.show(d.name)}, a name a kernel gives a meaning of its own, which the pinned environment does not declare`);
    // what the record says about the declaration beyond its terms is what the terms give (rule 14)
    const wrong = metadata(x, d);
    if (wrong) refuse(`a record that misdescribes its declaration: ${wrong}`);
    strangers++;
  }
  return strangers;
}

/** The stranger's declarations a term depends on (through other strangers' declarations; a trusted declaration
 * depends on trusted ones only, and is not entered). One pass over the expression table at most. */
function strangerClosure(x, tables, roots, rootNames = []) {
  const seen = new Uint8Array(x.exprs.n), found = new Map(), stack = [...roots];
  const [kind, a, b] = x.exprs.c;
  const visitName = (n) => {
    const k = key(x.names.hash(n));
    if (found.has(k) || tables.some((t) => t.map.has(k))) return;
    const d = x.decls.get(k);
    found.set(k, d);
    if (found.size > LIMITS.adapterDecls) refuse('the adapter depends on too many declarations');
    stack.push(d.type); if (d.value != null) stack.push(d.value); if (d.rhs) stack.push(...d.rhs);
    for (const m of d.members || []) visitName(m);
  };
  rootNames.forEach(visitName);
  while (stack.length) {
    const i = stack.pop();
    if (seen[i]) continue;
    seen[i] = 1;
    switch (kind[i]) {
      case K.const: visitName(a[i]); break;
      case K.app: case K.lam: case K.forallE: stack.push(a[i], b[i]); break;
      case K.letE: stack.push(a[i], b[i], x.lits.get(i)); break;
      case K.proj: visitName(a[i]); stack.push(b[i]); break;
      default:
    }
  }
  return found;
}

/** A kernel term as text, for a page: a fixed printer over the term (applications, binders, literals, projections),
 * nothing elaborated. Binder names are the file's when they are plain identifiers (they are labels: the hash does
 * not cover them); output and depth are bounded, and a cut is marked with `…`. */
export function render(x, root, budget = { left: LIMITS.render }) {
  const [kind, a, b, c] = x.exprs.c;
  const binder = (n, depth) => { const t = n > 0 && x.names.c[0][n] === 0 ? x.nameText[n] : null; return typeof t === 'string' && /^[A-Za-z_][A-Za-z0-9_']{0,31}$/.test(t) ? t : `x${depth}`; };
  const go = (i, ctx, depth, prec) => {
    if (budget.left <= 0 || depth > LIMITS.renderDepth) { budget.cut = true; return '…'; }
    let s;
    switch (kind[i]) {
      case K.bvar: s = a[i] < ctx.length ? ctx[ctx.length - 1 - a[i]] : `#${a[i]}`; break;
      case K.sort: s = a[i] === 0 ? 'Prop' : 'Sort _'; break;
      case K.const: s = x.show(a[i]); break;
      case K.natVal: s = x.lits.get(i).length > 80 ? x.lits.get(i).slice(0, 80) + '…' : x.lits.get(i); break;
      case K.strVal: s = JSON.stringify(x.lits.get(i).slice(0, 200)); break;
      case K.app: {
        const args = []; let f = i;
        while (kind[f] === K.app && args.length < 64) { args.push(b[f]); f = a[f]; }
        s = [go(f, ctx, depth + 1, 2), ...args.reverse().map((y) => go(y, ctx, depth + 1, 2))].join(' ');
        if (prec >= 2) s = `(${s})`;
        break;
      }
      case K.lam: case K.forallE: case K.letE: {
        const n = binder(c[i], ctx.length);
        const ty = go(a[i], ctx, depth + 1, 0);
        if (kind[i] === K.letE) s = `let ${n} : ${ty} := ${go(x.lits.get(i), ctx, depth + 1, 0)}; ${go(b[i], [...ctx, n], depth + 1, 0)}`;
        else s = `${kind[i] === K.lam ? 'fun' : '∀'} (${n} : ${ty})${kind[i] === K.lam ? ' =>' : ','} ${go(b[i], [...ctx, n], depth + 1, 0)}`;
        if (prec >= 1) s = `(${s})`;
        break;
      }
      case K.proj: s = `${go(b[i], ctx, depth + 1, 2)}.${c[i] + 1}`; break;
      default: s = '?';
    }
    budget.left -= s.length > 64 ? 64 : 8;
    return s;
  };
  return go(root, [], 0, 0);
}

const constOf = (x, i) => (x.exprs.c[0][i] === K.const ? { name: x.exprs.c[1][i], us: x.exprs.c[2][i] } : null);
const isName = (x, n, dottedName) => key(x.names.hash(n)) === key(nameHashOf(dotted(dottedName)));

/** The adapter's hash: the term, and every declaration of the stranger's it depends on, by name and content. Two
 * statements with one hash apply their slots to the same term under the same definitions. */
function adapterOf(x, tables, terms, hashes, rootNames = []) {
  const deps = strangerClosure(x, tables, terms, rootNames);
  for (const d of deps.values()) if (d.kind === 'opaque') refuse(`the adapter depends on an opaque constant, whose value would not be part of the statement: ${x.show(d.name)}`);
  const rows = [...deps.values()].map((d) => `${x.names.hash(d.name).toString('hex')} ${d.hash.toString('hex')}`).sort();
  const hash = sha('lean-farms adapter v1\n', hashes.map((h) => h.toString('hex')).join(' '), '\n', rows.join('\n')).toString('hex');
  const budget = { left: LIMITS.render }, text = [];
  const ordered = x.order.filter((d) => deps.has(key(x.names.hash(d.name))));
  for (const d of ordered) {
    if (budget.left <= 0) { budget.cut = true; break; }
    if (d.kind === 'def') text.push(`def ${x.show(d.name)} : ${render(x, d.type, budget)} :=\n  ${render(x, d.value, budget)}`);
    else if (d.kind === 'rec') text.push(`recursor ${x.show(d.name)}`);
    else text.push(`${{ thm: 'theorem', induct: 'inductive', ctor: 'constructor' }[d.kind]} ${x.show(d.name)} : ${render(x, d.type, budget)}`);
  }
  return { hash, declarations: ordered.map((d) => ({ name: x.show(d.name), kind: d.kind, hash: d.hash.toString('hex') })), text: text.join('\n\n'), cut: !!budget.cut };
}

/** The binding (DESIGN.md §3.12 "Binding rules"). `std` is the standard's entry of standards.json. */
export function bind(x, { trusted, built = null, std, allowSource = false }) {
  const tables = built ? [trusted, built] : [trusted];
  const strangers = fileRules(x, tables);
  const find = (n) => x.decls.get(key(nameHashOf(dotted(n))));
  // (a) the theorem
  const thm = find('Solution.target') ?? refuse('no declaration Solution.target');
  if (thm.kind !== 'thm') refuse('Solution.target is not a theorem');
  if (thm.lps.length) refuse('Solution.target has universe parameters');
  let ty = thm.type, via = 'direct';
  const tc = constOf(x, ty);
  if (tc && isName(x, tc.name, 'Bounty.Target')) {
    const t = find('Bounty.Target');
    if (!t || t.kind !== 'def' || t.lps.length || tc.us) refuse('Bounty.Target is not a definition without universe parameters');
    if (tables.some((tb) => tb.map.has(key(x.names.hash(t.name))))) refuse('Bounty.Target is a pinned name');
    ty = t.value; via = 'Bounty.Target';
  }
  const [kind, a, b] = x.exprs.c;
  if (x.exprs.c[4][ty]) refuse('the statement has a loose bound variable');
  if (!(kind[ty] === K.app && kind[a[ty]] === K.app)) refuse('the statement is not a slot applied to a program and an adapter');
  const head = constOf(x, a[a[ty]]), prog = b[a[ty]], adapter = b[ty];
  if (!head) refuse('the statement is not a slot applied to a program and an adapter');
  const slot = Object.entries(std.slots).find(([, s]) => isName(x, head.name, s.const))?.[0];
  if (!slot) refuse(`the statement's head, ${x.show(head.name)}, is not a slot of the standard`);
  const pinned = (n) => trusted.map.has(key(x.names.hash(n)));
  if (head.us || !pinned(head.name)) refuse('the slot is not the pinned standard\'s constant');
  // (c) the program
  let level, source = null, progConst;
  const isBuild = (i) => { const p = constOf(x, i); return !!p && !p.us && isName(x, p.name, std.build.const) && !!built && built.map.has(key(x.names.hash(p.name))); };
  if (std.build.of) {
    const f = kind[prog] === K.app ? constOf(x, a[prog]) : null;
    if (!f || f.us || !pinned(f.name)) refuse('the program is not the standard\'s ofBuild of the pinned build');
    if (isName(x, f.name, std.build.of)) {
      if (!isBuild(b[prog])) refuse(built ? `the program is not ${std.build.of} ${std.build.const}, the decoding of the bytes on chain` : 'no trusted decoding of a program was given');
      level = 'bytecode'; progConst = std.build.const;
    } else if (std.build.source && isName(x, f.name, std.build.source)) {
      if (!allowSource) refuse('a statement about a Lean source (ofSource): the data-only path takes statements about the bytes on chain only');
      level = 'source'; source = b[prog];
    } else refuse('the program is not the standard\'s ofBuild of the pinned build');
  } else {
    if (!isBuild(prog)) refuse(built ? `the program is not ${std.build.const}, the decoding of the bytes on chain` : 'no trusted decoding of a program was given');
    level = 'bytecode'; progConst = std.build.const;
  }
  // (d) the adapter (at source level, under the test flag, the entrypoint is hashed with it)
  const terms = source === null ? [adapter] : [adapter, source];
  const ad = adapterOf(x, tables, terms, terms.map((t) => x.exprs.hash(t)));
  const budget = { left: 4096 };
  return { standard: null, slot, level, via, program: progConst ?? null, adapter: ad.hash, adapter_term: render(x, adapter, budget), ...(source !== null && { source_term: render(x, source, { left: 2048 }) }),
    adapter_declarations: ad.declarations, adapter_text: ad.text, adapter_cut: ad.cut || !!budget.cut, strangers };
}

/** The hash and rendering of an adapter constant on its own (what a sponsor fixes in a bounty): a definition
 * without universe parameters whose type is exactly the standard's adapter type. */
export function bindAdapter(x, name, { trusted, std }) {
  fileRules(x, [trusted]);
  const d = x.decls.get(key(nameHashOf(dotted(name)))) ?? refuse(`no declaration ${name}`);
  if (d.kind !== 'def' || d.lps.length) refuse(`${name} is not a definition without universe parameters`);
  const t = constOf(x, d.type);
  if (!std.adapter || !t || t.us || !isName(x, t.name, std.adapter) || !trusted.map.has(key(x.names.hash(t.name)))) refuse(`${name} does not have the type ${std.adapter ?? '(the standard names no adapter type)'}`);
  if (trusted.map.has(key(x.names.hash(d.name)))) refuse(`${name} is a pinned name`);
  // the term `name` itself, as a statement applies it: the constant, without universe levels
  const ad = adapterOf(x, [trusted], [], [sha(TAG.const, x.names.hash(d.name))], [d.name]);
  return { adapter: ad.hash, adapter_term: x.show(d.name), adapter_declarations: ad.declarations, adapter_text: ad.text, adapter_cut: ad.cut };
}

// ------------------------------------------------------------------ CLI

async function main(argv) {
  const [cmd, file, ...rest] = argv;
  const opt = {}, pos = [];
  for (let i = 0; i < rest.length; i++) { const m = /^--([a-z-]+)$/.exec(rest[i]); if (!m) pos.push(rest[i]); else if (m[1] === 'allow-source') opt[m[1]] = true; else opt[m[1]] = rest[++i]; }
  const usage = () => { console.error('usage: bind.mjs table EXPORT --out TABLE [--trusted TABLE] | check EXPORT --trusted TABLE --standards FILE --standard ID [--built TABLE] [--norm OUT] [--allow-source] [--max-bytes N] | adapter EXPORT NAME --trusted TABLE --standards FILE --standard ID'); return 2; };
  if (!file || !['table', 'check', 'adapter'].includes(cmd)) return usage();
  const maxBytes = opt['max-bytes'] ? Number(opt['max-bytes']) : LIMITS.bytes;
  if (cmd === 'table') {
    try {
      // our own export, of any size
      const x = await read(file, { maxBytes: Number.MAX_SAFE_INTEGER, maxLine: 1 << 28 });
      const t = tableOf(x, opt.trusted ? loadTable(opt.trusted) : null);
      if (!opt.out) return usage();
      const fd = openSync(opt.out, 'w'); writeSync(fd, t); closeSync(fd);
      console.log(JSON.stringify({ ok: true, sha256: createHash('sha256').update(t, 'latin1').digest('hex'), declarations: x.order.length, entries: t.split('\n').length - 3, lines: x.lines, meta: JSON.parse(x.meta).meta }));
      return 0;
    } catch (e) { if (!(e instanceof Refuse)) throw e; console.error(`table: ${e.message}`); return 1; }
  }
  if (!opt.trusted || !opt.standards || !opt.standard) return usage();
  const std = JSON.parse(readFileSync(opt.standards, 'utf8'))[opt.standard];
  if (!std) { console.error(`no standard ${opt.standard}`); return 2; }
  const trusted = loadTable(opt.trusted), built = opt.built ? loadTable(opt.built) : null;
  const base = { v: 1, bind: VERSION, standard: opt.standard, trusted: trusted.sha256, built: built?.sha256 ?? null };
  let fd = null, out;
  try {
    if (opt.norm) fd = openSync(opt.norm, 'w');
    const x = await read(file, { norm: fd, maxBytes });
    const r = cmd === 'check' ? bind(x, { trusted, built, std, allowSource: !!opt['allow-source'] }) : bindAdapter(x, pos[0] ?? '', { trusted, std });
    out = { ...base, ok: true, reason: '', ...r, standard: opt.standard, export: { norm_sha256: x.normSha256, lines: x.lines, bytes: x.bytes, declarations: x.order.length, names: x.names.n, expressions: x.exprs.n } };
  } catch (e) {
    if (!(e instanceof Refuse)) throw e;
    out = { ...base, ok: false, reason: e.message.slice(0, 400) };
  } finally { if (fd !== null) closeSync(fd); }
  process.stdout.write(JSON.stringify(out) + '\n');
  return out.ok ? 0 : 1;
}
if (process.argv[1] && import.meta.url === new URL(`file://${process.argv[1]}`).href) {
  main(process.argv.slice(2)).then((rc) => { process.exitCode = rc; }, (e) => { console.error(`bind: ${e?.stack || e}`); process.exitCode = 3; });
}
