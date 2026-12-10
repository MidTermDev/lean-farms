// Crafting exports for the refusal tests (test/attacks.mjs): an export read into records that name each other by
// position in arrays, edited freely (a name changed in place changes it everywhere it is used; new names, levels
// and expressions are appended in any order), and written out again the way the exporter writes: every record
// just before its first use, with dense indices. What comes out is well formed unless an edit made it otherwise on
// purpose (`raw` lines are put in as they are). Test code: it trusts its input.
import { readFileSync } from 'node:fs';
import { gunzipSync } from 'node:zlib';

export function load(source) {
  const buf = typeof source === 'string' ? readFileSync(source) : source;
  const text = (buf[0] === 0x1f && buf[1] === 0x8b ? gunzipSync(buf) : buf).toString('utf8');
  const lines = text.split('\n').filter(Boolean).map((l) => JSON.parse(l));
  const m = { meta: lines[0], names: [null], levels: [null], exprs: [], decls: [], rawBefore: [], rawAfter: [] };
  for (const o of lines.slice(1)) {
    if ('in' in o) m.names[o.in] = o.str ? { str: { ...o.str } } : { num: { ...o.num } };
    else if ('il' in o) { const { il, ...r } = o; m.levels[il] = r; } else if ('ie' in o) { const { ie, ...r } = o; m.exprs[ie] = r; } else m.decls.push(o);
  }
  const keyOf = (r) => (r.app ? `a${r.app.fn},${r.app.arg}` : r.lam ? `l${r.lam.type},${r.lam.body}` : r.forallE ? `p${r.forallE.type},${r.forallE.body}` : r.letE ? `e${r.letE.type},${r.letE.value},${r.letE.body}`
    : r.proj ? `j${r.proj.typeName},${r.proj.idx},${r.proj.struct}` : r.const ? `c${r.const.name},${r.const.us.join()}` : JSON.stringify(r));
  const seen = new Map(m.exprs.map((r, i) => [keyOf(r), i]));
  const comps = (i) => { const out = []; for (let n = i; n > 0;) { const r = m.names[n]; out.push(r.str ? r.str.str : r.num.i); n = r.str ? r.str.pre : r.num.pre; } return out.reverse(); };
  const same = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
  const parts = (d) => (Array.isArray(d) ? d : d.split('.'));
  Object.assign(m, {
    comps,
    /** The index of a name (components, or dotted text), or -1. */
    find(d) { const want = parts(d); for (let i = 1; i < m.names.length; i++) if (same(comps(i), want)) return i; return -1; },
    /** The index of a name, made if it is not there. */
    name(d) { const want = parts(d); let pre = 0; for (let k = 1; k <= want.length; k++) { let i = m.find(want.slice(0, k)); if (i < 0) { i = m.names.length; m.names.push(typeof want[k - 1] === 'number' ? { num: { i: want[k - 1], pre } } : { str: { pre, str: want[k - 1] } }); } pre = i; } return pre; },
    /** The name `from` becomes `to` wherever it is used (its record is changed in place). */
    rename(from, to) {
      const i = m.find(from), want = parts(to); if (i < 0) throw new Error(`no name ${from}`);
      // (the record is taken out of the way first, so that a new name under the old one gets a parent of its own)
      m.names[i] = { str: { pre: 0, str: `\u0000renaming ${i}` } };
      const pre = m.name(want.slice(0, -1)), last = want.at(-1); m.names[i] = typeof last === 'number' ? { num: { i: last, pre } } : { str: { pre, str: last } }; return i;
    },
    /** An expression's index: the one already there if the same expression is (up to binder names and kinds, as
     * the exporter has it: a file with one expression under two indices is a case of its own, made with `raw`). */
    expr(o) { const k = keyOf(o); if (!seen.has(k)) { m.exprs.push(o); seen.set(k, m.exprs.length - 1); } return seen.get(k); },
    level(o) { m.levels.push(o); return m.levels.length - 1; },
    /** The record of a declaration: { kind, d } (for a member of an inductive block: kind "types" | "ctors" | "recs"). */
    decl(d) {
      const i = m.find(d);
      for (const o of m.decls) { const k = Object.keys(o)[0]; if (k === 'inductive') { for (const part of ['types', 'ctors', 'recs']) for (const x of o.inductive[part]) if (x.name === i) return { kind: part, d: x, block: o.inductive, line: o }; } else if (o[k].name === i) return { kind: k, d: o[k], line: o }; }
      throw new Error(`no declaration ${d}`);
    },
    drop(d) { const r = m.decl(d); m.decls.splice(m.decls.indexOf(r.line), 1); return r; },
    const(d, us = []) { return m.expr({ const: { name: m.name(d), us } }); },
    app(f, ...args) { let e = f; for (const a of args) e = m.expr({ app: { fn: e, arg: a } }); return e; },
    /** [head, ...args] of an application spine. */
    spine(e) { const args = []; while (m.exprs[e].app) { args.push(m.exprs[e].app.arg); e = m.exprs[e].app.fn; } return [e, ...args.reverse()]; },
  });
  return m;
}

/** The export's text: the meta line, then every declaration with what it uses written just before it. */
export function dump(m) {
  const out = [JSON.stringify(m.meta)], N = new Map([[0, 0]]), L = new Map([[0, 0]]), X = new Map();
  const name = (i) => { if (N.has(i)) return N.get(i); const r = m.names[i]; if (!r) throw new Error(`name ${i}`); const o = r.str ? { str: { pre: name(r.str.pre), str: r.str.str } } : { num: { i: r.num.i, pre: name(r.num.pre) } }; const k = N.size; N.set(i, k); out.push(JSON.stringify({ in: k, ...o })); return k; };
  const level = (i) => { if (L.has(i)) return L.get(i); const r = m.levels[i]; let o; if ('succ' in r) o = { succ: level(r.succ) }; else if (r.max) o = { max: r.max.map(level) }; else if (r.imax) o = { imax: r.imax.map(level) }; else o = { param: name(r.param) }; const k = L.size; L.set(i, k); out.push(JSON.stringify({ il: k, ...o })); return k; };
  // expressions without recursion (a crafted term may be a million deep): a stack of [index, visited]
  const expr = (root) => {
    const stack = [root];
    while (stack.length) {
      const i = stack.at(-1);
      if (X.has(i)) { stack.pop(); continue; }
      const r = m.exprs[i]; if (!r) throw new Error(`expression ${i}`);
      const kids = r.app ? [r.app.fn, r.app.arg] : r.lam ? [r.lam.type, r.lam.body] : r.forallE ? [r.forallE.type, r.forallE.body] : r.letE ? [r.letE.type, r.letE.value, r.letE.body] : r.proj ? [r.proj.struct] : r.mdata ? [r.mdata.expr] : [];
      const todo = kids.filter((k) => !X.has(k));
      if (todo.length) { stack.push(...todo.reverse()); continue; }
      stack.pop();
      let o;
      if (r.app) o = { app: { arg: X.get(r.app.arg), fn: X.get(r.app.fn) } };
      else if (r.lam || r.forallE) { const k = r.lam ? 'lam' : 'forallE', b = r[k]; o = { [k]: { binderInfo: b.binderInfo, body: X.get(b.body), name: name(b.name), type: X.get(b.type) } }; }
      else if (r.letE) o = { letE: { body: X.get(r.letE.body), name: name(r.letE.name), nondep: r.letE.nondep, type: X.get(r.letE.type), value: X.get(r.letE.value) } };
      else if (r.proj) o = { proj: { idx: r.proj.idx, struct: X.get(r.proj.struct), typeName: name(r.proj.typeName) } };
      else if (r.const) o = { const: { name: name(r.const.name), us: r.const.us.map(level) } };
      else if ('sort' in r) o = { sort: level(r.sort) };
      else if (r.mdata) o = { mdata: { data: r.mdata.data ?? {}, expr: X.get(r.mdata.expr) } };
      else o = { ...r }; // bvar, natVal, strVal
      const k = X.size; X.set(i, k); out.push(JSON.stringify({ ...o, ie: k }));
    }
    return X.get(root);
  };
  const names = (a) => a.map(name);
  const one = (k, d) => {
    const o = { ...d, name: name(d.name), levelParams: names(d.levelParams) };
    for (const lp of d.levelParams) { const idx = m.levels.findIndex((l) => l && l.param === lp); if (idx > 0) level(idx); }
    o.type = expr(d.type);
    if ('value' in d) o.value = expr(d.value);
    if (d.all) o.all = names(d.all);
    if (d.ctors && k === 'types') o.ctors = names(d.ctors);
    if ('induct' in d) o.induct = name(d.induct);
    if (d.rules) o.rules = d.rules.map((r) => ({ ctor: name(r.ctor), nfields: r.nfields, rhs: expr(r.rhs) }));
    return o;
  };
  for (const l of m.rawBefore) out.push(typeof l === 'string' ? l : JSON.stringify(l));
  for (const o of m.decls) {
    const k = Object.keys(o)[0];
    if (k === 'inductive') { const b = o.inductive; const types = b.types.map((x) => one('types', x)), ctors = b.ctors.map((x) => one('ctors', x)), recs = b.recs.map((x) => one('recs', x)); out.push(JSON.stringify({ inductive: { ctors, recs, types } })); } else out.push(JSON.stringify({ [k]: one(k, o[k]) }));
  }
  for (const l of m.rawAfter) out.push(typeof l === 'string' ? l : JSON.stringify(l));
  return out.join('\n') + '\n';
}
/** load, edit, dump. */
export const craft = (source, fn) => { const m = load(source); fn(m); return dump(m); };
