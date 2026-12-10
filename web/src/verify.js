// What the page checks for itself before it moves funds or says "canonical" (DESIGN.md §10.11). The backend is an
// index: convenient, and not trusted for these. A backend that lies could show the page of a hard statement over a
// bounty whose statement on chain is a trivial one, the attacker's own. So, with two anchors that do not come from
// the backend (the market program and its config, pinned in the site's own config.js; a node asked directly, not
// through the backend's relay), the page reads the bounty account itself and
//   * requires it to be a bounty of the pinned program under the pinned config;
//   * compares every field the backend showed (kind, sponsor, program id, build hash, statement hash, environment
//     hash) with the account's, and shows the account's;
//   * recomputes the canonical address from the account's own fields: "canonical" is said only if it is this address;
//   * recomputes the statement hash from the statement's files as shown (each file's text hashes to its line of the
//     manifest, the manifest to the hash on chain), or, for a standard slot, from the descriptor (standard.js);
//   * builds Contribute only from what it read, and refuses on any difference.
// No dependencies beyond market.js and standard.js; the chain reader and fetch are parameters (web/test/verify.mjs).
import * as M from './market.js';
import { descriptorHash, descriptor } from './standard.js';

const b64 = (s) => (typeof atob === 'function' ? Uint8Array.from(atob(s), (c) => c.charCodeAt(0)) : Uint8Array.from(Buffer.from(s, 'base64')));

/** A chain reader over nodes asked directly: read(addresses) → for each, { owner, lamports, data } or null. The
 * nodes are tried in order; if none answers, it throws (and nothing is built: the check fails closed). */
export function rpcReader(urls, fetchFn = fetch) {
  return async (addresses) => {
    let last = new Error('no node is configured for the check');
    for (const url of urls || []) {
      try {
        const r = await fetchFn(url, { method: 'POST', headers: { 'content-type': 'application/json' },
          body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'getMultipleAccounts', params: [addresses, { encoding: 'base64', commitment: 'confirmed' }] }) });
        const j = await r.json();
        if (j.error || !Array.isArray(j.result?.value)) throw new Error(j.error?.message || `the node answered ${r.status}`);
        return j.result.value.map((v) => v && { owner: v.owner, lamports: BigInt(v.lamports), data: b64(v.data[0]) });
      } catch (e) { last = e; }
    }
    throw new Error(`the chain could not be read directly (${last.message}): nothing is sent without that check`);
  };
}

/** The market the page uses on a cluster: the one pinned in the site's config (config.js `markets`), never the
 * backend's word. `problem`: the backend names another one. null market: none is pinned (not deployed there). */
export function pinnedMarket(pins, cluster, api) {
  const p = pins?.[cluster] || null;
  if (!p || !M.isKey(p.program) || !M.isKey(p.config)) return { market: null, config: null, problem: null };
  const named = api?.markets?.[cluster] ?? (api?.cluster === cluster && api?.market_program ? { market_program: api.market_program, config: api.config } : null);
  const problem = named && (named.market_program !== p.program || named.config !== p.config)
    ? `the backend names the market ${named.market_program} (config ${named.config}); this site is pinned to ${p.program} (config ${p.config})` : null;
  return { market: p.program, config: p.config, problem };
}

const same = (a, b) => (a ?? null) === (b ?? null);
/** One bounty account, as read, against the pinned market and what the backend claimed (its bounty view: kind
 * "sol"/"lean", sponsor, program_id, build_hash, statement_hash, env_hash, canonical). → { ok, problems, onchain,
 * canonical }: `onchain` is the decoded account (null if it is not a bounty of the market), `canonical` whether the
 * address is the one its own fields derive. */
export function checkBounty({ market, config, address, account, claim = {} }) {
  const problems = [];
  if (!market || !config) return { ok: false, problems: ['no market is pinned for this cluster'], onchain: null, canonical: false };
  if (!account) return { ok: false, problems: ['there is no account at this address on chain'], onchain: null, canonical: false };
  if (account.owner !== market) return { ok: false, problems: [`the account belongs to ${account.owner}, not to the market program ${market}`], onchain: null, canonical: false };
  const b = M.decodeBounty(account.data, address);
  if (!b || b.v1) return { ok: false, problems: ['the account is not a bounty of the market program'], onchain: null, canonical: false };
  if (b.config !== config) problems.push(`the bounty is under the config ${b.config}, not the market's ${config}`);
  const canonical = M.isCanonical(market, address, b);
  const diff = (what, shown, real) => { if (shown !== undefined && !same(shown, real)) problems.push(`${what}: the backend shows ${shown ?? 'none'}, the chain has ${real ?? 'none'}`); };
  diff('token', claim.kind, b.kind === M.LEAN ? 'lean' : 'sol');
  diff('sponsor', claim.sponsor, b.sponsor);
  diff('program', claim.program_id, b.programId);
  diff('build hash', claim.build_hash, b.buildHash);
  diff('statement hash', claim.statement_hash, b.statementHash);
  diff('environment hash', claim.env_hash, b.envHash);
  if (claim.canonical && !canonical) problems.push(`the backend calls it the statement's canonical vault; the address its on-chain statement derives is ${M.canonicalBounty({ market, config: b.config, kind: b.kind, programId: b.programId, buildHash: b.buildHash, statementHash: b.statementHash, envHash: b.envHash }).address}`);
  return { ok: problems.length === 0, problems, onchain: { ...b, lamports: account.lamports }, canonical };
}

/** Several bounties in one read: Map(address → checkBounty's answer). `items`: [{ address, claim }]. */
export async function verifyBounties({ read, market, config, items }) {
  const out = new Map();
  if (!items.length) return out;
  const accounts = await read(items.map((x) => x.address));
  items.forEach((x, i) => out.set(x.address, checkBounty({ market, config, address: x.address, account: accounts[i], claim: x.claim })));
  return out;
}

/** The statement's files as the page shows them, against the bounty on chain: every file whose text is shown hashes
 * to its own sha256, the manifest of all files ("<sha256>  <path>" lines, in the package's order) hashes to the
 * statement hash on chain, and a `program.so` is the build pinned on chain. → { ok, problems }. */
export function checkStatementFiles(files, onchain) {
  const problems = [], enc = new TextEncoder();
  if (!Array.isArray(files) || !files.length) return { ok: false, problems: ['the backend gave no files for this statement'] };
  for (const f of files) if (f.text != null && M.hex(M.sha256(enc.encode(f.text))) !== f.sha256) problems.push(`${f.path}: the text shown is not the file the statement hash covers`);
  const manifest = files.map((f) => `${f.sha256}  ${f.path}\n`).join('');
  if (M.hex(M.sha256(enc.encode(manifest))) !== onchain.statementHash) problems.push('the files shown are not the statement of this bounty: their hash is not the statement hash on chain');
  const so = files.find((f) => f.path === 'program.so');
  if (!same(so ? so.sha256 : null, onchain.buildHash)) problems.push('the pinned build of the files shown is not the build hash on chain');
  return { ok: problems.length === 0, problems };
}

/** Is the bounty on chain the standard slot the descriptor says (standard.js: the standard's own text of a slot
 * statement)? The statement hash is recomputed from the descriptor; its program and code hash must be the bounty's
 * program id and build hash. → { standard, slot, adapter } or { problem }: no label on a difference. */
export function verifiedSlot(onchain, d) {
  let c;
  try { c = descriptor(d); } catch (e) { return { problem: `not a standard statement: ${e.message}` }; }
  if (descriptorHash(c) !== onchain.statementHash) return { problem: 'the statement hash on chain is not this standard slot\'s' };
  if (c.program !== onchain.programId) return { problem: 'the standard statement is about another program than the bounty names' };
  if (c.code_sha256 !== onchain.buildHash) return { problem: 'the standard statement is about other code than the bounty pins' };
  return { standard: c.standard, slot: c.slot, adapter: c.adapter, cluster: c.cluster };
}

/** Contribute, built only from the bounty as read from the chain now: { pre, ix, onchain }. Throws, with every
 * difference, if the account is not what the backend showed, is not OPEN, or (when the page said so) is not the
 * statement's canonical vault. `claim` is what the page displayed; `now` the time to compare the expiry with. */
export async function fundInstruction({ read, market, config, address, claim, contributor, receipt, existing = false, amount, mint, now = Math.floor(Date.now() / 1000) }) {
  const [account] = await read([address]);
  const v = checkBounty({ market, config, address, account, claim });
  if (!v.ok) throw new Error(`This vault is not what the page showed; nothing was sent. ${v.problems.join('; ')}`);
  const b = v.onchain;
  if (b.state !== M.OPEN || now >= b.expiry) throw new Error('This vault takes no more contributions (on chain it is not open, or its submissions have closed).');
  return { ...M.contribute({ market, bounty: address, b, contributor, receipt, existing, amount, mint }), onchain: b, canonical: v.canonical };
}
