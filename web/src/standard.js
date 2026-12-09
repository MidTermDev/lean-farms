// A standard-slot statement of the data-only path (DESIGN.md §3.12): a few fields instead of a statement package.
// One format for the app, the backend, the checker and the prover's tool; no dependencies beyond market.js.
//
//   {"v":1,"kind":"standard-slot","standard":"farm-safety-v1.4","trusted":"<64 hex>","slot":"P3",
//    "cluster":"devnet","program":"<base58>","code_sha256":"<64 hex>","code_length":16000,
//    "adapter":"<64 hex>"|"any","env":"lean-4.36.0-kit-0.2.0"}
//
// in exactly this key order, without whitespace. `trusted` is the sha256 of the standard's trusted table (every
// definition the slot is made of, by hash: checker/standards.json `data.trusted`); `code_sha256` and `code_length`
// are of the program's code on chain with trailing zeros trimmed; `adapter` is an adapter's hash (the binding
// program's, checker/inside/bind.mjs), or "any": then the prover brings the adapter and the record shows which.
// A bounty for it is posted with the unchanged market program:
//   statement_hash = sha256("lean-farms standard statement v1\n" ‖ the descriptor's bytes)
//   env_hash       = the digest of `env` (checker/envs.json), as for any bounty: the kernels' image
//   build_hash     = code_sha256
//   program_id     = program
import { sha256, hex, isKey } from './market.js';

export const DESCRIPTOR_KEYS = ['v', 'kind', 'standard', 'trusted', 'slot', 'cluster', 'program', 'code_sha256', 'code_length', 'adapter', 'env'];
const ID = /^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$/, HEX = /^[0-9a-f]{64}$/;
const fail = (m) => { throw new Error(m); };
/** The canonical descriptor of `d`, or throws. Unknown keys are refused: a hash names exactly these fields. */
export function descriptor(d) {
  if (!d || typeof d !== 'object' || Array.isArray(d) || Object.keys(d).some((k) => !DESCRIPTOR_KEYS.includes(k))) fail(`a standard statement's fields are ${DESCRIPTOR_KEYS.join(', ')}`);
  if ((d.v ?? 1) !== 1 || (d.kind ?? 'standard-slot') !== 'standard-slot') fail('v: 1, kind: standard-slot');
  for (const k of ['standard', 'trusted', 'slot', 'cluster', 'program', 'code_sha256', 'adapter', 'env']) if (typeof d[k] !== 'string') fail(`${k}: text`);
  if (!ID.test(d.standard) || !/^[A-Za-z0-9_]{1,16}$/.test(d.slot) || !ID.test(d.env)) fail('standard, slot, env: names');
  if (!['mainnet-beta', 'devnet'].includes(d.cluster)) fail('cluster: mainnet-beta or devnet');
  if (!isKey(d.program)) fail('program: an address');
  if (!HEX.test(d.trusted) || !HEX.test(d.code_sha256)) fail('trusted, code_sha256: 64 hex digits');
  if (!Number.isSafeInteger(d.code_length) || d.code_length <= 0) fail('code_length: a positive integer');
  if (d.adapter !== 'any' && !HEX.test(d.adapter)) fail('adapter: 64 hex digits, or "any"');
  return { v: 1, kind: 'standard-slot', standard: d.standard, trusted: d.trusted, slot: d.slot, cluster: d.cluster, program: d.program, code_sha256: d.code_sha256, code_length: d.code_length, adapter: d.adapter, env: d.env };
}
export const descriptorText = (d) => JSON.stringify(descriptor(d));
/** statement_hash (hex) of a standard-slot statement. A package's statement hash is over lines "<sha256>  <path>";
 * this is over a domain line and JSON, so one can never be taken for the other. */
export const descriptorHash = (d) => hex(sha256(new TextEncoder().encode('lean-farms standard statement v1\n' + descriptorText(d))));
