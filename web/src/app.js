// Lean Farms' page: the directory of programs and the proof bounties, both from the backend (server/); every
// transaction is built here with market.js and
// handed to the user's wallet to sign. Statement packages and archives are checked and hashed in the browser before
// they are uploaded or committed (pkg.js, the same rules the backend and the checker apply). No key, no custody.

import { Buffer } from "buffer";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { getWallets } from "@wallet-standard/app";
import * as M from "./market.js";
import { readTar, checkPackage, checkArchive, LIMITS, isGzip } from "./pkg.js";
import { descriptor as stdDescriptor, descriptorHash } from "./standard.js";
import { farmPage } from "./farmpage.js";

globalThis.Buffer = globalThis.Buffer || Buffer;
const cfg = window.LPM || {};
const API = (cfg.api || "").replace(/\/$/, "");
const $ = (id) => document.getElementById(id);
const esc = (s) => String(s ?? "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const store = { get: (k, d) => { try { return localStorage.getItem(k) ?? d; } catch { return d; } }, set: (k, v) => { try { localStorage.setItem(k, v); } catch {} } };
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const now = () => Math.floor(Date.now() / 1000);

let C = { cluster: cfg.cluster || "devnet", environments: [] }; // /api/config
let connection = new Connection(API + "/api/rpc", "confirmed");

async function getJson(path) {
  const r = await fetch(API + path, { signal: AbortSignal.timeout(20000) });
  const j = await r.json().catch(() => ({}));
  if (!r.ok) throw new Error(j.error || `the backend answered ${r.status}`);
  return j;
}
/** A JSON-RPC call through the relay, its result as the node sent it (no client-side schema). */
const rpcPath = (cluster) => `/api/rpc${cluster && cluster !== C.cluster ? `?cluster=${cluster}` : ""}`;
const connections = new Map();
/** The relay as a web3.js connection, for the market's cluster or the other one (the farm page's). */
const connectionOn = (cluster) => { if (!cluster || cluster === C.cluster) return connection; if (!connections.has(cluster)) connections.set(cluster, new Connection(API + rpcPath(cluster), "confirmed")); return connections.get(cluster); };
async function rawRpc(method, params, cluster = null) {
  const r = await fetch(API + rpcPath(cluster), { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }), signal: AbortSignal.timeout(20000) });
  const j = await r.json();
  if (j.error) throw new Error(j.error.message);
  return j.result;
}
async function postGzip(path, bytes, headers = {}) {
  const r = await fetch(API + path, { method: "POST", headers: { "Content-Type": "application/gzip", ...headers }, body: bytes, signal: AbortSignal.timeout(180000) });
  const j = await r.json().catch(() => ({}));
  if (!r.ok) throw new Error(j.error || `the backend answered ${r.status}`);
  return j;
}

// ------------------------------------------------------------------ formatting

const DEC = { sol: 9, lean: 6 }, SYM = { sol: "SOL", lean: "$LEAN" };
function fmt(units, kind, digits = 4) {
  if (units == null) return "–";
  const u = BigInt(units), d = DEC[kind], base = 10n ** BigInt(d), whole = u / base;
  const frac = (u % base).toString().padStart(d, "0").slice(0, whole >= 1000n ? 0 : digits).replace(/0+$/, "");
  return whole.toLocaleString("en-US") + (frac ? "." + frac : "");
}
const amount = (units, kind) => `${fmt(units, kind)} ${SYM[kind]}`;
function parseUnits(text, kind) {
  const t = String(text).trim().replace(/,/g, ""), d = DEC[kind];
  if (!/^\d*\.?\d*$/.test(t) || t === "" || t === ".") return null;
  const [w, f = ""] = t.split(".");
  if (f.length > d) return null;
  return BigInt(w || "0") * 10n ** BigInt(d) + BigInt((f + "0".repeat(d)).slice(0, d) || "0");
}
const short = (a) => (a ? `${a.slice(0, 4)}…${a.slice(-4)}` : "–");
const shortHash = (h) => (h ? `${h.slice(0, 8)}…${h.slice(-6)}` : "–");
function span(s) {
  s = Math.abs(s);
  if (s < 60) return `${s} s`;
  if (s < 3600) return `${Math.floor(s / 60)} min`;
  if (s < 86400) return `${Math.floor(s / 3600)} h ${Math.floor((s % 3600) / 60)} min`;
  return `${Math.floor(s / 86400)} d ${Math.floor((s % 86400) / 3600)} h`;
}
const rel = (t) => (t == null ? "–" : t > now() ? `in ${span(t - now())}` : `${span(now() - t)} ago`);
const date = (t) => (t ? new Date(t * 1000).toLocaleString("en-GB", { day: "numeric", month: "short", year: "numeric", hour: "2-digit", minute: "2-digit" }) : "–");
const clock = (t) => `<span data-until="${t}">${rel(t)}</span>`;
const explorer = (kind, id) => `https://solscan.io/${kind}/${id}${C.cluster === "devnet" ? "?cluster=devnet" : ""}`;
const acctLink = (a) => (a ? `<a href="${explorer("account", a)}" target="_blank" rel="noopener"><code>${short(a)}</code></a>` : "–");
const txLink = (s, text = "tx") => (s ? `<a href="${explorer("tx", s)}" target="_blank" rel="noopener">${text}</a>` : "");
const pill = (s) => `<span class="pill ${esc(s)}">${esc(s)}</span>`;
const kindChip = (subject) => (subject === "bytecode" ? `<span class="chip bytecode" title="About the deployed build">bytecode</span>`
  : subject === "source" ? `<span class="chip source" title="About the program's Lean source, not the deployed build">source level</span>` : `<span class="chip model" title="About a Lean model of the program">model-level</span>`);
const envName = (h) => C.environments?.find((e) => e.env_hash === h)?.name || (h ? shortHash(h) : "–");

const FLAGS = {
  TRIVIAL: ["bad", "Proved by simple automation within 120 s: a sponsor would pay for nothing."],
  REFUTED: ["bad", "Its negation was proved: no one can win this."],
  CHAIN_DIFFERS: ["bad", "The program on chain is not the pinned build."],
  BAD_ELF: ["bad", "program.so is not a readable ELF file."],
  NO_SANITY: ["", "No Bounty/Sanity.lean: nothing shows the hypotheses can hold."],
  NO_SATISFIABLE: ["", "Sanity.lean does not prove the hypotheses satisfiable."],
  UNMODELLED_SYSCALL: ["", "The build makes system calls the sBPF model does not know; a run through one stops, so statements about runs that finish say nothing of those paths."],
  NOT_SBPF_V3: ["", "The build is not sBPF v3, the version the kit's model describes."],
  CHAIN_NOT_CHECKED: ["", "The program on chain was not compared with the pinned build."],
};
function flagList(flags) {
  const shown = (flags || []).filter((f) => !f.startsWith("MODEL_LEVEL"));
  if (!shown.length) return `<div class="flags"><div><span class="flag" style="background:color-mix(in srgb,var(--ok) 14%,var(--paper));color:var(--ok-ink)">no flags</span><span>The preflight raised nothing.</span></div></div>`;
  return `<div class="flags">${shown.map((f) => { const [name, detail] = f.split(/:(.*)/); const [cls, text] = FLAGS[name] || ["", ""];
    return `<div><span class="flag ${cls}">${esc(name)}</span><span>${esc(text)}${detail ? ` <code>${esc(detail)}</code>` : ""}</span></div>`; }).join("")}</div>`;
}

// ------------------------------------------------------------------ toasts, the wallet, sending

function toast(title, text = "", kind = "", link = null, keep = false) {
  const t = document.createElement("div");
  t.className = `toast ${kind}`;
  t.innerHTML = `<b>${kind === "busy" ? '<span class="spin"></span>' : ""}${esc(title)}</b><span>${esc(text)}</span>`;
  if (link) t.insertAdjacentHTML("beforeend", `<a href="${link}" target="_blank" rel="noopener">View on Solscan ↗</a>`);
  $("toasts").append(t);
  if (!keep) setTimeout(() => t.remove(), kind === "bad" ? 14000 : 8000);
  return t;
}

let wallet = null, account = null, user = null;
const wallets = getWallets();
const chain = () => `solana:${C.cluster === "mainnet-beta" ? "mainnet" : C.cluster}`;
const usable = () => wallets.get().filter((w) => w.chains?.some((c) => c.startsWith("solana:")) && w.features["standard:connect"] && w.features["solana:signTransaction"]);
function showWallets() {
  const list = $("walletList"); list.innerHTML = "";
  const ws = usable();
  $("noWallet").hidden = ws.length > 0;
  for (const w of ws) {
    const b = document.createElement("button");
    b.className = "w"; b.type = "button";
    b.innerHTML = `<img alt="" src="${esc(w.icon)}"><span></span>`;
    b.querySelector("span").textContent = w.name;
    b.onclick = async () => {
      try {
        const r = await w.features["standard:connect"].connect();
        const acc = (r.accounts || w.accounts)[0];
        if (!acc) throw new Error("the wallet gave no account");
        wallet = w; account = acc; user = new PublicKey(acc.address);
        store.set("lpm.wallet", w.name);
        $("walletDialog").close();
        onWallet();
      } catch (e) { toast("Couldn't connect", e.message || String(e), "bad"); }
    };
    list.append(b);
  }
}
wallets.on("register", showWallets);
const askWallet = () => { showWallets(); $("walletDialog").showModal(); };
function onWallet() {
  const c = $("connect");
  c.classList.toggle("on", !!user);
  c.innerHTML = user ? `<span class="dot"></span>${short(user.toBase58())}` : "Connect";
  c.title = user ? "Disconnect" : "";
  loadInvited().then(() => { if (viewOf()[0] === "post") renderPost(); });
  route();
}

/** Is the connected wallet one the checker builds for? (true when checking is open to all; null when unknown) */
let invited = null;
async function loadInvited() {
  invited = null;
  if (C.checking !== "allow-list") { invited = true; return; }
  if (!user) return;
  try { invited = !!(await getJson(`/api/allowed?wallet=${user.toBase58()}`)).allowed; } catch {}
}
const WAITING = () => C.waiting_note || "waiting for the checker";
/** The headers that tie a statement upload to the connected wallet: its signature (signMessage) over
 * market.js uploadMessage. Null if there is no wallet, it cannot sign messages, or the user declines. */
async function uploadSignature(statementHash) {
  const f = wallet?.features["solana:signMessage"];
  if (!user || !f) return null;
  try {
    const [out] = await f.signMessage({ account, message: M.uploadMessage(C.cluster, statementHash) });
    return { "X-Wallet": user.toBase58(), "X-Signature": M.b58encode(out.signature) };
  } catch { return null; }
}

const toIx = (m) => new TransactionInstruction({ programId: new PublicKey(m.programId), keys: m.keys.map((k) => ({ pubkey: new PublicKey(k.pubkey), isSigner: k.isSigner, isWritable: k.isWritable })), data: Buffer.from(m.data) });
function explain(e) {
  const m = String(e?.message || e);
  if (/reject|denied|cancel/i.test(m)) return "You cancelled it in your wallet.";
  const c = /custom program error: 0x([0-9a-f]+)/i.exec(m);
  if (c && viewOf()[0] === "farm") {
    const n = parseInt(c[1], 16), why = FARM.explainError(n);
    return n === 1 ? "Refused with code 1: the token program found too few tokens in the account, or (the farm program's code 1) that vault is not this farm's." : why ? `The farm program refused it: ${why}.` : `Refused with code ${n} (the token program's, or a runtime check of the farm program).`;
  }
  if (c && M.MARKET_ERRORS[parseInt(c[1], 16)]) return `The market refused it: ${M.MARKET_ERRORS[parseInt(c[1], 16)]}.`;
  if (/insufficient (funds|lamports)/i.test(m)) return "Not enough SOL in the wallet.";
  return m.slice(0, 300);
}
/** Signs (the wallet, plus `extra` keypairs), sends through the relay and waits for confirmation: the signature. */
async function send(label, ixs, extra = [], cluster = null) {
  if (!user) { askWallet(); throw new Error("connect a wallet first"); }
  const connection = connectionOn(cluster), on = cluster || C.cluster; // (the cluster this transaction is for)
  const busy = toast(label, "Waiting for your wallet to sign", "busy", null, true);
  try {
    const { blockhash } = await connection.getLatestBlockhash("confirmed");
    const tx = new Transaction({ feePayer: user, recentBlockhash: blockhash }).add(...ixs.map((x) => (x instanceof TransactionInstruction ? x : toIx(x))));
    if (extra.length) tx.partialSign(...extra);
    const [out] = await wallet.features["solana:signTransaction"].signTransaction({ transaction: tx.serialize({ requireAllSignatures: false, verifySignatures: false }), account, chain: `solana:${on === "mainnet-beta" ? "mainnet" : on}` });
    const sig = await connection.sendRawTransaction(out.signedTransaction, { skipPreflight: false, maxRetries: 5 });
    busy.querySelector("span").textContent = "Sent. Waiting for the network to confirm";
    for (let i = 0; i < 60; i++) {
      const st = (await connection.getSignatureStatuses([sig])).value[0];
      if (st?.err) throw new Error(JSON.stringify(st.err));
      if (st && (st.confirmationStatus === "confirmed" || st.confirmationStatus === "finalized")) { busy.remove(); toast(`${label}: done`, "", "ok", `https://solscan.io/tx/${sig}${on === "devnet" ? "?cluster=devnet" : ""}`); return sig; }
      await sleep(1500);
    }
    throw new Error("not confirmed within 90 s: check the explorer before trying again");
  } catch (e) { busy.remove(); toast(`${label} didn't go through`, explain(e), "bad"); throw e; }
}
async function runButton(btn, f) {
  const was = btn.textContent; btn.disabled = true;
  try { await f(); } catch {} finally { btn.disabled = false; btn.textContent = was; }
}

// token accounts (Token-2022 $LEAN)
const T22 = new PublicKey(M.TOKEN_2022), ATA_ID = new PublicKey(M.ATA);
const ataOf = (owner, mint) => PublicKey.findProgramAddressSync([new PublicKey(owner).toBuffer(), T22.toBuffer(), new PublicKey(mint).toBuffer()], ATA_ID)[0];
const createAtaIx = (payer, ata, owner, mint) => new TransactionInstruction({ programId: ATA_ID, data: Buffer.from([1]), keys: [
  { pubkey: payer, isSigner: true, isWritable: true }, { pubkey: ata, isSigner: false, isWritable: true }, { pubkey: new PublicKey(owner), isSigner: false, isWritable: false },
  { pubkey: new PublicKey(mint), isSigner: false, isWritable: false }, { pubkey: SystemProgram.programId, isSigner: false, isWritable: false }, { pubkey: T22, isSigner: false, isWritable: false }] });
const transferCheckedIx = (src, mint, dst, owner, amt, decimals) => new TransactionInstruction({ programId: T22, keys: [
  { pubkey: src, isSigner: false, isWritable: true }, { pubkey: new PublicKey(mint), isSigner: false, isWritable: false }, { pubkey: new PublicKey(dst), isSigner: false, isWritable: true }, { pubkey: owner, isSigner: true, isWritable: false }],
  data: Buffer.concat([Buffer.from([12]), Buffer.from(new BigUint64Array([amt]).buffer), Buffer.from([decimals])]) });
async function tokenBalance(acct) { const i = await connection.getAccountInfo(acct); return i && i.data.length >= 72 ? Buffer.from(i.data).readBigUInt64LE(64) : null; }

// ------------------------------------------------------------------ reading files in the browser

async function readFile(file, lim) {
  if (file.size > lim.gz) throw new Error(`over ${lim.gz >> 20} MB`);
  const bytes = new Uint8Array(await file.arrayBuffer());
  if (!isGzip(bytes)) throw new Error("not a .tar.gz file");
  const reader = new Blob([bytes]).stream().pipeThrough(new DecompressionStream("gzip")).getReader();
  const parts = []; let size = 0;
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    size += value.length;
    if (size > lim.unpacked + (1 << 20)) { reader.cancel(); throw new Error(`over ${lim.unpacked >> 20} MB unpacked`); }
    parts.push(value);
  }
  const tar = new Uint8Array(size); let o = 0; for (const p of parts) { tar.set(p, o); o += p.length; }
  return { bytes, entries: readTar(tar, { max: lim.unpacked, files: lim.files }), sha256: M.hex(await M.sha256(bytes)) };
}
function dropZone(label, input, onFile) {
  input.onchange = () => input.files[0] && onFile(input.files[0]);
  label.ondragover = (e) => { e.preventDefault(); label.classList.add("over"); };
  label.ondragleave = () => label.classList.remove("over");
  label.ondrop = (e) => { e.preventDefault(); label.classList.remove("over"); if (e.dataTransfer.files[0]) onFile(e.dataTransfer.files[0]); };
}

// ------------------------------------------------------------------ browse

let bounties = [], loadedAt = 0;
const filters = { state: "open", kind: "", token: "", small: false, q: "" };
async function loadBounties(force = false) {
  if (!force && Date.now() - loadedAt < 8000) return bounties;
  bounties = (await getJson("/api/bounties")).bounties;
  loadedAt = Date.now();
  return bounties;
}
const titleOf = (b) => b.statement?.title || `Bounty ${short(b.address)}`;
const subjectOf = (b) => b.statement?.subject || (b.build_hash ? "bytecode" : "model");
function rowHtml(b) {
  const st = b.state === "closed" ? b.closed?.how || "closed" : b.state;
  const when = b.state === "open" ? (b.expiry > now() ? clock(b.expiry) : "submissions closed") : b.state === "awarded" ? `veto ends ${clock(b.award_time + (b.delay || 0))}` : rel(b.closed?.time);
  return `<a class="brow" href="#b/${esc(b.address)}">
    <div class="title"><b>${esc(titleOf(b))}</b><div class="meta">${kindChip(subjectOf(b))}${b.statement?.campaign ? `<span class="chip">${esc(b.statement.campaign)}</span>` : ""}
      ${b.program_id ? `<span>program <code>${short(b.program_id)}</code></span>` : ""}${(b.statement?.flags || []).filter((f) => /^(TRIVIAL|REFUTED|CHAIN_DIFFERS)/.test(f)).map((f) => `<span class="flag bad">${esc(f)}</span>`).join("")}</div></div>
    <div class="rw"><span class="k">reward</span><b class="num">${amount(b.reward, b.kind)}</b>${b.listed ? "" : "<small>below the listing minimum</small>"}</div>
    <div><span class="k">${b.state === "open" ? "submissions close" : b.state === "awarded" ? "payout" : "closed"}</span><span class="num">${when}</span></div>
    <div><span class="k">submissions</span><span class="num">${b.submissions ?? 0}</span></div>
    <div><span class="k">state</span>${pill(st)}</div></a>`;
}
const headRow = `<div class="brow headrow" aria-hidden="true"><span>statement</span><span>reward</span><span>when</span><span>submissions</span><span>state</span></div>`;
function renderBrowse() {
  const sum = (list, kind) => list.filter((b) => b.kind === kind).reduce((n, b) => n + BigInt(b.reward || 0), 0n);
  const live = bounties.filter((b) => b.state !== "closed"), paid = bounties.filter((b) => b.closed?.how === "released");
  $("stOpen").textContent = bounties.filter((b) => b.state === "open").length;
  $("stEscrow").textContent = `${fmt(sum(live, "sol"), "sol", 2)} SOL` + (sum(live, "lean") ? ` · ${fmt(sum(live, "lean"), "lean", 0)} $LEAN` : "");
  $("stPaid").textContent = `${fmt(sum(paid, "sol"), "sol", 2)} SOL`;
  const q = filters.q.toLowerCase();
  const list = bounties.filter((b) => (!filters.state || b.state === filters.state) && (!filters.kind || subjectOf(b) === filters.kind) && (!filters.token || b.kind === filters.token)
    && (filters.small || b.listed || b.state !== "open") && (!q || [titleOf(b), b.program_id, b.statement?.campaign, b.address].some((x) => String(x || "").toLowerCase().includes(q))));
  $("blist").innerHTML = list.length ? headRow + list.map(rowHtml).join("") : `<div class="empty-state">${loadedAt ? "No bounty matches these filters." : "Loading bounties…"}</div>`;
}
for (const [id, k] of [["fState", "state"], ["fKind", "kind"], ["fToken", "token"]]) {
  $(id).onclick = (e) => { const b = e.target.closest("button"); if (!b) return; filters[k] = b.dataset.v; for (const x of $(id).children) x.setAttribute("aria-pressed", String(x === b)); renderBrowse(); };
}
$("q").oninput = () => { filters.q = $("q").value; renderBrowse(); };
$("fSmall").onchange = () => { filters.small = $("fSmall").checked; renderBrowse(); };

// ------------------------------------------------------------------ one bounty

let cur = null; // { b, st }
async function loadBounty(addr) {
  const b = await getJson(`/api/bounties/${addr}`);
  let st = null;
  try { st = await getJson(`/api/statements/${b.statement_hash}`); } catch {}
  cur = { b, st };
  return cur;
}
const osec = new Map();
async function verifiedBuild(program) {
  if (!program || C.cluster !== "mainnet-beta") return null;
  if (!osec.has(program)) osec.set(program, fetch(`https://verify.osec.io/status/${program}`, { signal: AbortSignal.timeout(8000) }).then((r) => r.json()).then((j) => !!j.is_verified).catch(() => null));
  return osec.get(program);
}

function renderBounty() {
  if (!cur) { $("bounty").innerHTML = `<div class="empty-state">Loading…</div>`; return; }
  const { b, st } = cur, pf = b.preflight ? JSON.parse(b.preflight.record) : st?.preflight ? JSON.parse(st.preflight.record) : null;
  const subject = st?.subject || subjectOf(b), me = user?.toBase58();
  const state = b.state === "closed" ? b.closed?.how || "closed" : b.state;
  const files = st?.files || [];
  const tabs = [["kernel", "Kernel's view"], ...files.filter((f) => f.text != null || f.path === "program.so").sort((x, y) => (x.path === "Bounty.lean" ? -1 : y.path === "Bounty.lean" ? 1 : x.path.localeCompare(y.path))).map((f) => [f.path, f.path])];
  const chainMatch = pf?.chain_match;
  const dat = st?.data || b.statement?.data || null; // a standard-slot statement (no package): DESIGN.md §3.12
  const band = dat ? `<div class="kindband"><span class="chip bytecode">bytecode</span><div><b>A slot of ${esc(dat.standard)}, of the program's bytes on chain.</b><p>The statement is a few fields, not a package: slot <b>${esc(dat.slot)}</b> of program <code>${short(dat.program)}</code> (${esc(dat.cluster)}),
       whose code was ${dat.code_length} bytes with sha256 <code>${shortHash(dat.code_sha256)}</code> at preflight, ${dat.adapter === "any" ? "with <b>any adapter</b>: the prover brings it, and the record shows which" : `with the adapter whose hash is <code>${shortHash(dat.adapter)}</code>`}.
       A proof is uploaded as an <b>export</b>, which the checker reads as data: nothing a prover uploads is built or run, so checking this bounty is open to any wallet.</p></div></div>`
    : subject === "bytecode"
    ? `<div class="kindband"><span class="chip bytecode">bytecode</span><div><b>A statement about the deployed build.</b><p>It speaks of the exact <code>program.so</code> whose sha256 is pinned in the bounty (<code>${shortHash(b.build_hash)}</code>), under the kit's sBPF v3 model.
       ${chainMatch === "match" ? "At preflight the program on chain was this build, followed by zeros." : chainMatch === "differs" ? '<span class="bad">At preflight the program on chain was not this build.</span>' : "The program on chain was not compared at preflight."} An upgrade later does not change what the statement is about.</p></div></div>`
    : subject === "source" ? `<div class="kindband model"><span class="chip source">source level</span><div><b>A statement about the program's Lean source, not the deployed bytes.</b><p>A slot of the standard applied to a Lean source (<code>ofSource</code>). A proof shows the source has the property; it does not show that a compiled program does what the source says, and it never counts towards the top tier.
       ${b.build_hash ? `The package pins build <code>${shortHash(b.build_hash)}</code> beside it, so that the directory can say whether the program on chain is that build${chainMatch === "match" ? " (at preflight it was)" : chainMatch === "differs" ? ' (<span class="bad">at preflight it was not</span>)' : ""}.` : ""}</p></div></div>`
    : `<div class="kindband model"><span class="chip model">model-level</span><div><b>A statement about a Lean model, not the deployed bytes.</b><p>A proof shows the model has the property. Whether the model matches the program on chain is the sponsor's argument (see the README${st?.meta?.verify ? " and the verified build it links" : ""}); the checker does not check it.</p></div></div>`;
  const aw = b.award_time ? b.award_time + (b.delay || 0) : null;
  const clocks = b.state === "closed" ? `<div class="clock"><span>Closed</span><b>${date(b.closed?.time)} ${txLink(b.closed?.sig)}</b></div>` : [
    ["Submissions close", b.expiry], ["Awards possible until", b.grace != null ? b.expiry + b.grace : null],
    ...(b.state === "awarded" ? [["Veto window ends", aw]] : []),
  ].filter(([, t]) => t).map(([l, t]) => `<div class="clock"><span>${l}</span><b>${t > now() ? clock(t) : `${date(t)}`}</b></div>`).join("");
  const isSponsor = me && me === b.sponsor;
  const acts = [];
  if (b.state === "open" && b.expiry > now()) acts.push(`<button class="go" id="actSubmit">Submit a proof</button>`);
  if (b.state === "awarded" && aw && now() >= aw) acts.push(`<button class="go" id="actRelease">Release the payout</button>`);
  if (b.state === "open" && b.grace != null && now() >= b.expiry + b.grace) acts.push(`<button class="go ghost" id="actRefund">Refund to the sponsor</button>`);
  if (b.state === "open" && isSponsor && (b.submissions ?? 0) === 0) acts.push(`<button class="go ghost" id="actCancel">Cancel and take the escrow back</button>`);
  const subs = b.submission_list || [];
  const myPending = JSON.parse(store.get("lpm.pending", "[]")).filter((p) => p.bounty === b.address);
  const subRows = subs.map((s) => {
    const mine = me && (s.prover === me || s.payee === me), canReveal = s.status === "committed" && s.reveal_by > now();
    return `<tr><td class="num">#${s.index}</td><td>${acctLink(s.payee)}${mine ? ' <span class="chip">you</span>' : ""}</td><td class="hide-s">${rel(s.time)}</td>
      <td>${pill(s.status)}${s.status === "committed" ? `<br><small class="note">reveal ${clock(s.reveal_by)}</small>` : ""}${s.waiting ? `<br><small class="note">${esc(s.waiting)}</small>` : ""}${s.verdict?.reason ? `<br><small class="note">${esc(s.verdict.reason)}</small>` : ""}</td>
      <td>${s.verdict ? `<button class="linkbtn" data-record="${s.verdict.hash}">record</button>${s.verdict.log_sha256 ? ` · <a href="${API}/api/logs/${s.verdict.log_sha256}" target="_blank" rel="noopener">log</a>` : ""}${s.verdict.adapter_text_sha256 ? ` · <a href="${API}/api/adapters/${s.verdict.adapter_text_sha256}" target="_blank" rel="noopener" title="adapter ${esc(s.verdict.adapter || "")}">adapter</a>` : ""}` : ""}
        ${canReveal && (mine || myPending.some((p) => p.index === s.index)) ? `<button class="smallbtn" data-reveal="${s.index}">Upload ${dat ? "export" : "archive"}</button>` : ""}
        ${s.archive_sha256 && b.state === "closed" ? ` · <a href="${API}/api/archives/${s.archive_sha256}">archive</a>` : ""} ${txLink(s.sig)}</td></tr>`;
  }).join("");
  const events = [
    ...(b.events || []).map((e) => ({ t: e.time, html: { Post: "Posted", Submit: `Submission #${e.index} committed`, Award: `Awarded to #${e.index}`, Veto: "Award vetoed: open again", Release: `Paid out${e.paid ? `: ${amount(e.paid, b.kind)} to the winner${e.fee && e.fee !== "0" ? `, ${amount(e.fee, b.kind)} fee` : ""}` : ""}`, Refund: "Refunded" }[e.name] || e.name, sig: e.sig })),
    ...(b.topups || []).filter((e) => e.sig !== b.posted?.sig).map((e) => ({ t: e.time, html: `Top-up of ${amount(e.amount, b.kind)} from ${acctLink(e.from)}`, sig: e.sig })),
    ...(b.topups || []).filter((e) => e.sig === b.posted?.sig).map((e) => ({ t: e.time, html: `Funded with ${amount(e.amount, b.kind)}`, sig: e.sig })),
    ...(b.verdicts || []).map((r) => ({ t: JSON.parse(r.record).finished || r.at, html: `Checker: #${r.index} ${pill(r.result)}`, rec: r.hash })),
  ].sort((x, y) => (y.t ?? 0) - (x.t ?? 0));
  const cmd = dat ? `node scripts/lf-prove.mjs init PROJECT --standard ${dat.standard} --program ${dat.program} --cluster ${dat.cluster}\nnode scripts/lf-prove.mjs export PROJECT YourModule --standard ${dat.standard} --out upload.ndjson.gz\nnode scripts/lf-prove.mjs verify upload.ndjson.gz --project PROJECT --standard ${dat.standard}`
    : `curl -fo statement.tar.gz ${API || location.origin}/api/statements/${b.statement_hash}/package\nchecker/local-check.sh statement.tar.gz solution.tar.gz`;
  $("bounty").innerHTML = `
    <a class="back" href="#bounties">← All bounties</a>
    <div class="bhead"><h1>${esc(titleOf(b))}</h1>
      <div class="row">${pill(state)}${kindChip(subject)}<span class="chip ${b.kind}">${SYM[b.kind]}</span>${st?.meta?.campaign ? `<span class="chip">${esc(st.meta.campaign)}</span>` : ""}</div>
      ${band}</div>
    <div class="bgrid">
      <div style="display:grid;gap:26px;min-width:0">
        <div class="card panel"><h3><span class="tag">statement</span>As the kernel sees it</h3>
          <div class="ftabs" id="ftabs">${tabs.map(([k, l], i) => `<button data-f="${esc(k)}" aria-pressed="${i === 0}">${esc(l)}</button>`).join("")}</div>
          <div id="fbody"></div>
          ${pf ? `${pf.result === "refused" ? `<div class="msg bad">The preflight refused this statement: ${esc(pf.reason)}</div>` : ""}
            <h3 style="margin-top:6px"><span class="tag">preflight</span>Flags</h3>${flagList(pf.flags)}
            <div class="row" style="display:flex;gap:8px;flex-wrap:wrap;align-items:center"><span class="note">Sanity theorems:</span>${["satisfiable", "discriminates"].map((k) => `<span class="chip" style="${pf.sanity?.[k] ? "background:color-mix(in srgb,var(--ok) 16%,var(--paper));color:var(--ok-ink)" : ""}">${k} ${pf.sanity?.[k] ? "✓" : "–"}</span>`).join("")}
            <button class="linkbtn note" data-record="${b.preflight?.hash || st?.preflight?.hash}">the signed preflight record</button></div>`
            : `<div class="msg warn">${st ? (st.waiting ? `Not preflighted yet: ${esc(st.waiting)}.` : "Waiting for the checker's preflight.") : "This statement's package was not uploaded to this backend: only its hash is known."}</div>`}
        </div>
        <div class="card panel"><h3><span class="tag">proofs</span>Submissions</h3>
          ${subs.length ? `<table class="t"><thead><tr><th>#</th><th>payee</th><th class="hide-s">committed</th><th>status</th><th></th></tr></thead><tbody>${subRows}</tbody></table>` : `<p class="note">No submission yet.</p>`}
          <p class="note">The lowest index that passes wins, once every lower index is rejected or lapsed. A commitment not revealed within ${span(b.reveal_window || C.reveal_window || 0)} lapses.${C.checking === "allow-list" ? " During the devnet beta the checker builds proofs from invited wallets only; a proof from any other wallet is stored and waits, and the indices after it wait with it." : ""}</p>
        </div>
        <div class="card panel"><h3><span class="tag">history</span>Timeline</h3>
          <ul class="tline">${events.map((e) => `<li><time>${e.t ? date(e.t) : "–"}</time><span>${e.html} ${e.sig ? txLink(e.sig) : ""}${e.rec ? `<button class="linkbtn note" data-record="${e.rec}">record</button>` : ""}</span></li>`).join("")}</ul>
        </div>
        <div class="card panel"><h3><span class="tag">locally</span>Run the check yourself</h3>
          <p class="note">The same pipeline the checker runs (build in the environment's sandbox, both kernels, the comparison), without signing, so you know the verdict before you commit.</p>
          <div class="cmd"><pre id="localCmd">${esc(cmd)}</pre><button class="copy" data-copy="localCmd">copy</button></div>
        </div>
      </div>
      <aside class="side">
        <div class="card panel">
          <div class="reward"><span class="tag" style="color:var(--accent);font-size:12px">${b.state === "closed" ? (b.closed?.how === "released" ? "paid" : "returned") : "reward in escrow"}</span><span class="big num">${fmt(b.reward, b.kind)}</span><small>${SYM[b.kind]}${b.kind === "sol" && b.state !== "closed" ? " · the winner gets 95%, 5% goes to the fee vault" : b.kind === "lean" ? " · no fee" : ""}</small></div>
          ${b.state === "open" ? `<div class="topup"><input id="topAmt" inputmode="decimal" placeholder="Top up (${SYM[b.kind]})" autocomplete="off"><button id="topGo">Add</button></div>` : ""}
          <div class="clocks">${clocks}</div>
          ${acts.length ? `<div class="acts">${acts.join("")}</div>` : ""}
          ${b.state === "awarded" ? `<div class="msg">Awarded to ${acctLink(b.winner)} (submission #${b.award_index}). Anyone can release the payout once the veto window ends.</div>` : ""}
        </div>
        <div class="card panel"><h3><span class="tag">pinned</span>On chain</h3><div class="facts">
          <div><span>Bounty</span><b>${acctLink(b.address)}</b></div>
          <div><span>Sponsor</span><b>${acctLink(b.sponsor)}${isSponsor ? ' <span class="chip">you</span>' : ""}</b></div>
          <div><span>Program</span><b>${b.program_id ? acctLink(b.program_id) : "none named"}</b></div>
          ${b.program_id ? `<div><span>In the directory</span><b><a href="#p/${esc(b.program_id)}/${esc(C.cluster)}">what is proven about it →</a></b></div>` : ""}
          ${b.program_id ? `<div><span>Verified build</span><b id="osec">${C.cluster === "mainnet-beta" ? "checking…" : "mainnet only"}</b></div>` : ""}
          <div><span>Build hash</span><b><code>${shortHash(b.build_hash)}</code></b></div>
          <div><span>Statement</span><b><code>${shortHash(b.statement_hash)}</code></b></div>
          <div><span>Environment</span><b><code>${esc(envName(b.env_hash))}</code></b></div>
          <div><span>Grace / veto</span><b>${b.grace != null ? `${span(b.grace)} / ${span(b.delay)}` : "–"}</b></div>
          ${b.posted ? `<div><span>Posted</span><b>${date(b.posted.time)} ${txLink(b.posted.sig)}</b></div>` : ""}
        </div></div>
      </aside>
    </div>`;
  const fileBody = (k) => {
    if (k === "kernel" && dat) return pf?.kernel_print ? `<pre class="src kernel">${esc(pf.kernel_print)}</pre><p class="note">The standard's own constants, applied to the decoding of the program's code, which the checker made itself from the bytes on chain. An accepted export proves exactly this, with the adapter its record names.</p>` : `<pre class="src">The statement is printed with the preflight.</pre>`;
    if (k === "kernel") return pf?.kernel_print ? `<pre class="src kernel">${esc(pf.kernel_print)}</pre><p class="note">Printed by nanoda from the statement's own export: what the kernel checks a proof against. The sources are in the other tabs.</p>` : `<pre class="src">${st ? "The kernel's print arrives with the preflight." : "–"}</pre>`;
    const f = files.find((x) => x.path === k);
    if (k === "program.so") return `<div class="facts"><div><span>program.so</span><b>${(f.size / 1024).toFixed(1)} KiB</b></div><div><span>sha256</span><b><code>${esc(f.sha256)}</code></b></div></div><p class="note">The statement generates <code>Bounty/Built.lean</code> from these bytes (the kit's <code>spec-gen.mjs</code>).</p>`;
    return `<pre class="src">${esc(f?.text ?? "")}</pre>`;
  };
  $("fbody").innerHTML = fileBody("kernel");
  $("ftabs").onclick = (e) => { const t = e.target.closest("button"); if (!t) return; for (const x of $("ftabs").children) x.setAttribute("aria-pressed", String(x === t)); $("fbody").innerHTML = fileBody(t.dataset.f); };
  if (b.program_id && C.cluster === "mainnet-beta") verifiedBuild(b.program_id).then((v) => { if ($("osec")) $("osec").innerHTML = v ? '<span class="good">verified (OtterSec)</span>' : v === false ? "not verified" : "unknown"; });
  $("actSubmit") && ($("actSubmit").onclick = () => openSubmit(b));
  $("actRelease") && ($("actRelease").onclick = (e) => runButton(e.target, () => releaseOrRefund(b, "release")));
  $("actRefund") && ($("actRefund").onclick = (e) => runButton(e.target, () => releaseOrRefund(b, "refund")));
  $("actCancel") && ($("actCancel").onclick = (e) => runButton(e.target, () => releaseOrRefund(b, "cancel")));
  $("topGo") && ($("topGo").onclick = (e) => runButton(e.target, () => topUp(b)));
  for (const x of document.querySelectorAll("[data-reveal]")) x.onclick = () => openSubmit(b, Number(x.dataset.reveal));
}

async function releaseOrRefund(b, what) {
  const lean = b.kind === "lean";
  const bb = { kind: lean ? M.LEAN : M.SOL, vaultBump: b.vault_bump, winner: b.winner, feeVault: b.fee_vault, sponsor: b.sponsor, refundTo: b.refund_to, vault: b.vault };
  const ix = what === "release" ? M.release(C.market_program, b.address, bb, C.lean_mint) : M.refund(C.market_program, b.address, bb, C.lean_mint, what === "cancel");
  await send(what === "release" ? "Release" : what === "cancel" ? "Cancel" : "Refund", [ix]);
  await refreshView(true);
}
async function topUp(b) {
  const amt = parseUnits($("topAmt").value, b.kind);
  if (!amt) { toast("Enter an amount", "", "bad"); return; }
  if (!user) return askWallet();
  // (fresh state first: a transfer into a closed bounty is lost, so the page refuses one)
  const fresh = await getJson(`/api/bounties/${b.address}`);
  if (fresh.state !== "open") { toast("This bounty is no longer open", "A top-up now would be lost.", "bad"); return refreshView(true); }
  const ix = b.kind === "sol" ? SystemProgram.transfer({ fromPubkey: user, toPubkey: new PublicKey(b.address), lamports: amt })
    : transferCheckedIx(ataOf(user, C.lean_mint), C.lean_mint, b.vault, user, amt, C.lean_decimals ?? 6);
  await send("Top-up", [ix]);
  $("topAmt").value = "";
  await refreshView(true);
}

// ------------------------------------------------------------------ submit: commit, then reveal

const sub = { b: null, index: null, file: null, step: 0 };
function subStep(n) { sub.step = n; [...$("subSteps").children].forEach((li, i) => { li.className = i < n ? "done" : i === n ? "now" : ""; }); }
function openSubmit(b, index = null) {
  Object.assign(sub, { b, index, file: null });
  $("subTitle").textContent = index == null ? "Submit a proof" : `Upload the archive of #${index}`;
  $("arcInfo").innerHTML = ""; $("subInfo").innerHTML = ""; $("arcFile").value = "";
  $("payeeField").hidden = index != null;
  $("payee").value = user ? (b.kind === "lean" ? ataOf(user, C.lean_mint).toBase58() : user.toBase58()) : "";
  const isData = !!b.statement?.data;
  $("arcDrop").querySelector("b").textContent = isData ? "Choose the export" : "Choose the archive";
  $("arcDrop").querySelector("span").textContent = isData ? `the .ndjson.gz that scripts/lf-prove.mjs export wrote (${(C.data_limits?.export_gz ?? 48 << 20) >> 20} MB at most)` : "a .tar.gz of Solution.lean and Solution/**/*.lean";
  if (user && invited === false && !isData) $("subInfo").innerHTML = `<div class="msg warn">This wallet is not invited to the devnet beta's checker: your proof will be committed and stored, then it waits (${esc(WAITING())}).</div>`;
  subStep(0);
  renderSubmit();
  $("submitDialog").showModal();
}
function renderSubmit() {
  const go = $("subGo");
  if (!sub.file) { go.disabled = true; go.textContent = "Choose an archive"; return; }
  if (!user) { go.disabled = false; go.textContent = "Connect a wallet"; return; }
  go.disabled = false;
  go.textContent = sub.index == null ? "Commit on chain, then upload" : "Upload";
}
dropZone($("arcDrop"), $("arcFile"), async (file) => {
  try {
    if (sub.b?.statement?.data) {
      // a standard-slot bounty takes an export: hashed here, read by nobody but the checker's binding program
      const bytes = new Uint8Array(await file.arrayBuffer()), max = C.data_limits?.export_gz ?? 48 << 20;
      if (!isGzip(bytes)) throw new Error("not a gzip file: choose the .ndjson.gz that scripts/lf-prove.mjs export wrote");
      if (bytes.length > max) throw new Error(`over ${max >> 20} MB compressed`);
      sub.file = { bytes, sha256: M.hex(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes))) };
      $("arcInfo").innerHTML = `<div class="msg ok">An export, ${(bytes.length / 1048576).toFixed(1)} MB · sha256 <code>${shortHash(sub.file.sha256)}</code>. Check it first with <code>scripts/lf-prove.mjs verify</code>: a refused export makes this wallet wait before its next one.</div>`;
      subStep(1); renderSubmit();
      return;
    }
    const f = await readFile(file, LIMITS.archive);
    const files = checkArchive(f.entries);
    sub.file = f;
    $("arcInfo").innerHTML = `<div class="msg ok">${files.length} file${files.length > 1 ? "s" : ""}, ${(f.bytes.length / 1024).toFixed(1)} KiB · sha256 <code>${shortHash(f.sha256)}</code></div>
      <div class="filelist">${files.map((x) => `<div><span>${esc(x.path)}</span><span>${x.size} B</span></div>`).join("")}</div>`;
    subStep(1);
  } catch (e) { sub.file = null; $("arcInfo").innerHTML = `<div class="msg bad">${esc(e.message)}</div>`; }
  renderSubmit();
});
$("subGo").onclick = () => runButton($("subGo"), async () => {
  if (!user) return askWallet();
  const b = sub.b, f = sub.file;
  let index = sub.index;
  if (index == null) {
    const payee = $("payee").value.trim();
    if (!M.isKey(payee)) return toast("The payee is not an address", "", "bad");
    if ([b.sponsor, b.address, b.fee_vault, b.vault, b.refund_to].includes(payee)) return toast("That payee is refused", "The sponsor, the bounty, its vault and the fee vault cannot be paid.", "bad");
    const commitment = M.hex(M.commitment(b.address, payee, f.sha256));
    const ixs = [];
    if (b.kind === "lean" && payee === ataOf(user, C.lean_mint).toBase58() && !(await connection.getAccountInfo(new PublicKey(payee)))) ixs.push(createAtaIx(user, new PublicKey(payee), user, C.lean_mint));
    ixs.push(M.submit({ market: C.market_program, prover: user.toBase58(), bounty: b.address, payee, commitment }));
    subStep(2);
    const sig = await send("Commit", ixs);
    // the index: what the program logged (sol_log_64), read back from the transaction
    for (let i = 0; i < 10 && index == null; i++) {
      const tx = await rawRpc("getTransaction", [sig, { encoding: "json", commitment: "confirmed", maxSupportedTransactionVersion: 1 }]).catch(() => null);
      index = tx ? M.submitIndices(tx.meta?.logMessages)[0] ?? null : null;
      if (index == null) await sleep(1500);
    }
    if (index == null) return void ($("subInfo").innerHTML = `<div class="msg bad">Committed (${txLink(sig)}), but the index could not be read yet. Open the bounty again and use “Upload archive”.</div>`);
    const pend = JSON.parse(store.get("lpm.pending", "[]")).filter((p) => p.t > now() - 86400);
    pend.push({ bounty: b.address, index, sha256: f.sha256, t: now() });
    store.set("lpm.pending", JSON.stringify(pend));
    sub.index = index;
  } else {
    const s = (b.submission_list || []).find((x) => x.index === index);
    if (s && (M.hex(M.commitment(b.address, s.payee, f.sha256))) !== s.commitment) return void ($("subInfo").innerHTML = `<div class="msg bad">This is not the archive committed as #${index} (or it was committed with another payee).</div>`);
  }
  subStep(3);
  $("subInfo").innerHTML = `<div class="msg"><span class="spin"></span>Uploading #${index}…</div>`;
  for (let i = 0; ; i++) {
    try {
      const r = await postGzip(`/api/submissions/${b.address}/${index}/archive`, f.bytes);
      subStep(4);
      $("subInfo").innerHTML = r.waiting ? `<div class="msg warn">Revealed as #${index} at ${date(r.receipt.uploaded)} and stored: ${esc(r.waiting)}.</div>`
        : `<div class="msg ok">Revealed as #${index} at ${date(r.receipt.uploaded)}. The checker ${b.statement?.data ? "reads it as data and runs both kernels on it" : "builds it"} next; its verdict appears on the bounty page.</div>`;
      $("subGo").hidden = true;
      setTimeout(() => { $("subGo").hidden = false; }, 4000);
      break;
    } catch (e) {
      if (i >= 4 || !/index yet|busy|try again/i.test(e.message)) { $("subInfo").innerHTML = `<div class="msg bad">Upload failed: ${esc(e.message)}. Committed as #${index}: upload again before the reveal window closes.</div>`; sub.index = index; renderSubmit(); throw e; }
      await sleep(2500);
    }
  }
  await refreshView(true);
});

// ------------------------------------------------------------------ post

const post = { file: null, pkg: null, statement: null, pf: null, waiting: null, signed: false, token: "sol", polling: 0 };
function postStep(n) { [...$("postSteps").children].forEach((li, i) => { li.className = i < n ? "done" : i === n ? "now" : ""; }); }
dropZone($("pkgDrop"), $("pkgFile"), async (file) => {
  Object.assign(post, { file: null, pkg: null, statement: null, pf: null, waiting: null, signed: false });
  $("pfInfo").innerHTML = ""; $("terms").hidden = true;
  try {
    const f = await readFile(file, LIMITS.package);
    const pkg = await checkPackage(f.entries);
    if (pkg.meta.cluster !== C.cluster) throw new Error(`bounty.json names ${pkg.meta.cluster}; this market runs on ${C.cluster}`);
    if (!C.environments.some((e) => e.name === pkg.meta.env)) throw new Error(`bounty.json: unknown environment "${pkg.meta.env}"`);
    Object.assign(post, { file: f, pkg });
    $("pkgInfo").innerHTML = `<div class="msg ok">${pkg.files.length} files · statement <code>${shortHash(pkg.statementHash)}</code> · ${pkg.buildHash ? "pins <b>program.so</b>: a bytecode statement" : "no program.so: a model-level statement"}</div>
      <div class="filelist">${pkg.files.map((x) => `<div><span>${esc(x.path)}</span><span>${x.data.length} B</span></div>`).join("")}</div>`;
    postStep(1);
    await uploadPackage();
  } catch (e) { $("pkgInfo").innerHTML = `<div class="msg bad">${esc(e.message)}</div>`; }
  renderPost();
});
// A standard-slot statement (DESIGN.md §3.12): a few fields instead of a package. The program's code is the one the
// directory last read (the program must be listed); the checker's preflight reads the chain itself.
async function useStandardSlot() {
  Object.assign(post, { file: null, pkg: null, statement: null, pf: null, waiting: null, signed: false });
  $("pkgInfo").innerHTML = ""; $("pfInfo").innerHTML = ""; $("terms").hidden = true;
  try {
    const program = $("sdProgram").value.trim(), cluster = $("sdCluster").value, adapter = $("sdAdapter").value.trim().toLowerCase() || "any";
    const dir = await getJson("/api/programs"), id = dir.standard?.id, std = dir.standard?.data?.[id];
    if (!std) throw new Error("no standard takes statements without a package here yet");
    if (!M.isKey(program)) throw new Error("the program is not an address");
    let row; try { row = (await getJson(`/api/programs/${program}?cluster=${cluster}`)).program; } catch { throw new Error("that program is not listed on that cluster: list it on the front page first"); }
    if (!row.facts?.code_sha256) throw new Error("the program's code has not been read yet: try again in a minute");
    const env = C.environments.find((e) => e.data);
    if (!env) throw new Error("no environment here takes statements without a package yet");
    const d = stdDescriptor({ standard: id, trusted: std.trusted, slot: $("sdSlot").value, cluster, program, code_sha256: row.facts.code_sha256, code_length: row.facts.code_length, adapter, env: env.name });
    const r = await (await fetch(`${API}/api/standard-statements`, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(d) })).json();
    if (r.error) throw new Error(r.error);
    if (r.statement_hash !== descriptorHash(d)) throw new Error("the backend answered with another statement hash");
    Object.assign(post, { pkg: { statementHash: r.statement_hash, buildHash: d.code_sha256, meta: { program, env: env.name, cluster }, files: [], data: d }, statement: r.statement_hash });
    $("pkgInfo").innerHTML = `<div class="msg ok">Slot <b>${esc(d.slot)}</b> of ${esc(id)}, of program <code>${short(program)}</code> (${esc(cluster)}): ${d.code_length} bytes, sha256 <code>${shortHash(d.code_sha256)}</code> · ${adapter === "any" ? "any adapter" : `adapter <code>${shortHash(adapter)}</code>`} · statement <code>${shortHash(r.statement_hash)}</code></div>
      ${adapter === "any" ? `<div class="msg warn">With <b>any adapter</b>, the first proof under any adapter wins, a degenerate one included (an adapter that leaves the real vault out can make a slot easy). To pay for a proof about the accounts you mean, fix the adapter: <code>scripts/lf-prove.mjs adapter</code> prints its hash.</div>` : ""}`;
    postStep(1);
    pollPreflight(++post.polling);
  } catch (e) { $("pkgInfo").innerHTML = `<div class="msg bad">${esc(e.message)}</div>`; }
  renderPost();
}
if ($("sdGo")) $("sdGo").onclick = () => useStandardSlot();
async function fillStandardSlots() {
  if (!$("sdSlot") || $("sdSlot").options.length) return;
  try { const dir = await getJson("/api/programs"), std = dir.standard?.data?.[dir.standard?.id]; $("sdBox").hidden = !std; if (std) $("sdSlot").innerHTML = Object.entries(std.slots).map(([k, v]) => `<option value="${esc(k)}">${esc(k)} ${esc(v.title)}</option>`).join(""); } catch {}
}

/** Uploads the chosen package, signed by the connected wallet when it can sign a message (that signature is what
 * ties the package to a wallet for the checker's allow-list), then follows its preflight. */
async function uploadPackage() {
  const f = post.file;
  $("pfInfo").innerHTML = `<div class="msg"><span class="spin"></span>${user && wallet?.features["solana:signMessage"] ? "Sign the upload in your wallet (a message, not a transaction)…" : "Uploading the package…"}</div>`;
  const headers = await uploadSignature(post.pkg.statementHash);
  const r = await postGzip("/api/statements", f.bytes, headers || {});
  post.statement = r.statement_hash; post.signed = !!headers; post.waiting = r.waiting || null;
  pollPreflight(++post.polling);
}
async function pollPreflight(n) {
  while (n === post.polling && post.statement) {
    try {
      const s = await getJson(`/api/statements/${post.statement}`);
      if (s.preflight) { post.pf = { ...JSON.parse(s.preflight.record), hash: s.preflight.hash, subject: s.subject }; post.waiting = null; break; }
      post.waiting = s.waiting || null;
      if (s.waiting) {
        $("pfInfo").innerHTML = `<div class="msg warn"><b>Stored, not preflighted:</b> ${esc(s.waiting)}. ${post.signed ? "Your wallet signed this upload, and it is not on the checker's list yet." : "The checker preflights a package only when an invited wallet has signed its upload."}
          You can still post the bounty: its statement will show as waiting, and proofs for it wait too.${!post.signed && user && wallet?.features["solana:signMessage"] ? ' <button class="smallbtn" id="pkgSign" type="button">Sign the upload</button>' : ""}</div>`;
        if ($("pkgSign")) $("pkgSign").onclick = () => uploadPackage().catch((e) => { $("pfInfo").innerHTML = `<div class="msg bad">${esc(e.message)}</div>`; });
        $("terms").hidden = false;
        renderPost();
      } else $("pfInfo").innerHTML = `<div class="msg"><span class="spin"></span>Waiting for the checker's preflight (${esc(s.job_state || "queued")}). ${post.pkg?.data ? "It reads the program's code from the chain and decodes it: a minute or two." : "It builds the statement, has both kernels check it, and probes it for 120 s each way: usually a few minutes."}</div>`;
    } catch (e) { $("pfInfo").innerHTML = `<div class="msg bad">${esc(e.message)}</div>`; }
    await sleep(post.waiting ? 15000 : 4000);
  }
  renderPost();
}
function postBlock() {
  const pf = post.pf;
  if (!pf) return post.waiting ? null : "the preflight"; // a waiting statement can be posted without a preflight
  if (pf.result === "refused") return "refused";
  if (pf.subject === "bytecode" && pf.chain_match === "differs") return "chain";
  return null;
}
function renderPost() {
  const pf = post.pf, go = $("postGo");
  if (pf) {
    postStep(2);
    $("pfInfo").innerHTML = `<div class="msg ${pf.result === "refused" ? "bad" : "ok"}">${pf.result === "refused" ? `Refused: ${esc(pf.reason)}` : post.pkg?.data ? "The code on chain is the code this statement names, and the checker has decoded it." : "Both kernels accept the statement."} ${kindChip(pf.subject)}</div>
      ${pf.kernel_print ? `<pre class="src kernel" style="max-height:200px">${esc(pf.kernel_print)}</pre>` : ""}${flagList(pf.flags)}
      ${pf.subject === "bytecode" && pf.chain_match === "differs" ? `<div class="msg bad">The program on chain is not the pinned build: a bytecode bounty needs a match to post.</div>` : ""}`;
    $("terms").hidden = !!postBlock();
  }
  if (!post.pkg) { go.disabled = true; go.textContent = "Choose a package"; return; }
  if (postBlock()) { go.disabled = true; go.textContent = postBlock() === "the preflight" ? "Waiting for the preflight" : "This statement cannot be posted"; return; }
  postStep(3);
  const amt = parseUnits($("tAmount").value, post.token), exp = Math.floor(new Date($("tExpiry").value).getTime() / 1000);
  const rent = M.BOUNTY_RENT + (post.token === "lean" ? 2_074_080 : 0);
  $("tFacts").innerHTML = `<div><span>Rent (bounty${post.token === "lean" ? " and vault" : ""})</span><b>${fmt(rent, "sol", 6)} SOL${post.token === "lean" ? " (the vault's 0.002 stays locked in v1)" : ", returned at close"}</b></div>
    <div><span>Grace after expiry</span><b>${span(C.grace || 0)}</b></div><div><span>Veto window</span><b>${span(C.delay || 0)}</b></div>
    ${amt != null && BigInt(C.listing_min?.[post.token] || 0) > amt ? `<div><span class="warn">Below the listing minimum</span><b>${amount(C.listing_min[post.token], post.token)}</b></div>` : ""}`;
  const bad = !user ? "Connect a wallet" : !amt ? "Enter the reward" : !(exp > now() + 60) ? "Choose an expiry in the future" : exp > now() + M.TWO_YEARS ? "At most two years ahead" : null;
  go.disabled = !!bad && !!user; go.textContent = bad || `Post with ${amount(amt, post.token)}`;
  if (!user) go.disabled = false;
}
$("tToken").onclick = (e) => { const b = e.target.closest("button"); if (!b) return; post.token = b.dataset.v; for (const x of $("tToken").children) x.setAttribute("aria-pressed", String(x === b)); renderPost(); };
$("tAmount").oninput = renderPost; $("tExpiry").oninput = renderPost;
$("postGo").onclick = () => runButton($("postGo"), async () => {
  if (!user) return askWallet();
  const amt = parseUnits($("tAmount").value, post.token), expiry = Math.floor(new Date($("tExpiry").value).getTime() / 1000);
  const env = C.environments.find((e) => e.name === post.pkg.meta.env);
  if (!env?.env_hash) { toast("The environment's digest is not published yet", "", "bad"); return; }
  const market = new PublicKey(C.market_program), bounty = Keypair.generate(), lean = post.token === "lean";
  const ixs = [SystemProgram.createAccount({ fromPubkey: user, newAccountPubkey: bounty.publicKey, lamports: M.BOUNTY_RENT, space: M.BOUNTY_SIZE, programId: market })];
  let vault = null, vaultAuth = null, bump = 0, refundTo = null;
  if (lean) {
    [vaultAuth, bump] = PublicKey.findProgramAddressSync([Buffer.from("vlt1"), bounty.publicKey.toBuffer()], market);
    vault = ataOf(vaultAuth, C.lean_mint);
    refundTo = ataOf(user, C.lean_mint);
    const have = await tokenBalance(refundTo);
    if (have == null || have < amt) { toast("Not enough $LEAN", `Your $LEAN account holds ${have == null ? "nothing" : amount(have, "lean")}.`, "bad"); return; }
    ixs.push(createAtaIx(user, vault, vaultAuth, C.lean_mint));
  }
  ixs.push(M.post({ market: C.market_program, kind: lean ? M.LEAN : M.SOL, sponsor: user.toBase58(), bounty: bounty.publicKey.toBase58(), config: C.config,
    refundTo: refundTo?.toBase58(), vault: vault?.toBase58(), vaultAuth: vaultAuth?.toBase58(), bump, expiry, programId: post.pkg.meta.program,
    buildHash: post.pkg.buildHash, statementHash: post.pkg.statementHash, envHash: env.env_hash }));
  ixs.push(lean ? transferCheckedIx(refundTo, C.lean_mint, vault, user, amt, C.lean_decimals ?? 6) : SystemProgram.transfer({ fromPubkey: user, toPubkey: bounty.publicKey, lamports: amt }));
  await send("Post", ixs, [bounty]);
  location.hash = `#b/${bounty.publicKey.toBase58()}`;
});

// ------------------------------------------------------------------ mine, checker, treasury

async function renderMine() {
  if (!user) { $("mine").innerHTML = `<div class="empty-state">Connect a wallet to see your bounties and proofs. <button class="smallbtn" id="mineConnect">Connect</button></div>`; $("mineConnect").onclick = askWallet; return; }
  const list = (await getJson(`/api/bounties?wallet=${user.toBase58()}`)).bounties;
  const posted = list.filter((b) => b.mine.sponsor), claims = list.flatMap((b) => b.mine.claims.map((s) => ({ b, s })));
  $("mine").innerHTML = `<div class="sec" style="margin-top:0"><h2>Bounties you posted</h2><div class="blist">${posted.length ? headRow + posted.map(rowHtml).join("") : `<div class="empty-state">None yet. <a href="#post" style="color:var(--accent)">Post one</a>.</div>`}</div></div>
    <div class="sec"><h2>Your proofs</h2><div class="card panel">${claims.length ? `<table class="t"><thead><tr><th>bounty</th><th>#</th><th class="hide-s">committed</th><th>status</th><th></th></tr></thead><tbody>${claims.map(({ b, s }) => `<tr>
      <td><a href="#b/${b.address}">${esc(titleOf(b))}</a></td><td class="num">#${s.index}</td><td class="hide-s">${rel(s.time)}</td><td>${pill(s.status)}${s.status === "committed" ? `<br><small class="note">reveal ${clock(s.reveal_by)}</small>` : ""}</td>
      <td>${s.status === "committed" && s.reveal_by > now() ? `<a class="smallbtn" style="text-decoration:none" href="#b/${b.address}">Upload</a>` : s.status === "awarded" || s.status === "paid" ? amount(b.reward, b.kind) : ""}</td></tr>`).join("")}</tbody></table>` : `<p class="note">You have not committed a proof from this wallet.</p>`}</div></div>`;
}

async function renderChecker() {
  const e0 = C.environments || [];
  $("ckFacts").innerHTML = `<div><span>Checker key</span><b>${acctLink(C.checker)}</b></div><div><span>Code</span><b><code>${esc(C.checker_commit || "–")}</code></b></div>
    ${C.checking === "allow-list" ? `<div><span>Checking</span><b>by invitation<br><small class="note">Devnet beta: uploads from other wallets are stored and wait${user ? `; this wallet is ${invited ? "invited" : invited === false ? "not invited" : "…"}` : ""}.</small></b></div>` : ""}
    <div><span>Reveal window</span><b>${span(C.reveal_window || 0)}</b></div><div><span>Grace / veto</span><b>${C.grace != null ? `${span(C.grace)} / ${span(C.delay)}` : "–"}</b></div>
    <div><span>Records</span><b>${C.records ?? "–"}</b></div>${e0.map((e) => `<div><span>Environment</span><b><code>${esc(e.name)}</code><br><small class="note"><code>${shortHash(e.env_hash)}</code></small></b></div>`).join("")}`;
  $("watchCmd").textContent = `node scripts/watch.mjs --rpc <your RPC URL> --api ${API || location.origin} --market ${C.market_program} --config ${C.config}${cfg.watchFrom ? ` --from ${cfg.watchFrom}` : ""} --once`;
  const [recs, list] = await Promise.all([getJson("/api/verdicts?limit=200"), loadBounties()]);
  const title = (a) => { const b = list.find((x) => x.address === a); return b ? titleOf(b) : short(a); };
  const stTitle = (h) => list.find((x) => x.statement_hash === h)?.statement?.title || `statement ${shortHash(h)}`;
  $("ckLog").innerHTML = recs.records.length ? `<table class="t"><thead><tr><th>when</th><th>kind</th><th>about</th><th>result</th><th></th></tr></thead><tbody>${recs.records.slice().reverse().map((r) => {
    const p = JSON.parse(r.record);
    return `<tr><td class="num">${date(p.finished || r.at)}</td><td><span class="chip">${esc(r.kind)}</span></td>
      <td>${r.kind === "check" ? `<a href="#b/${esc(r.bounty)}">${esc(title(r.bounty))}</a> #${r.index}` : esc(stTitle(r.statement_hash))}</td>
      <td>${r.kind === "preflight" ? (p.result === "ok" ? '<span class="pill accepted">ok</span>' : pill("refused")) : pill(r.result)}</td>
      <td><button class="linkbtn" data-record="${r.hash}"><code>${r.hash.slice(0, 10)}</code></button>${r.log_sha256 ? ` · <a href="${API}/api/logs/${r.log_sha256}" target="_blank" rel="noopener">log</a>` : ""}</td></tr>`; }).join("")}</tbody></table>` : `<p class="note">No records yet.</p>`;
}

async function renderTreasury() {
  const t = await getJson("/api/treasury");
  $("trFees").textContent = t.fees != null ? `${fmt(t.fees, "sol")} SOL` : "–";
  $("trLean").textContent = t.treasury ? fmt(t.treasury.lean, "lean", 0) : "–";
  $("trBuys").textContent = t.buybacks.length;
  $("trList").innerHTML = `<h3><span class="tag">buybacks</span>Fee SOL into $LEAN</h3>${t.buybacks.length ? `<table class="t"><thead><tr><th>when</th><th>SOL in</th><th class="hide-s">min out</th><th>$LEAN received</th><th></th></tr></thead><tbody>${t.buybacks.slice().reverse().map((x) =>
    `<tr><td>${date(x.time)}</td><td class="num">${fmt(x.amount, "sol", 6)}</td><td class="num hide-s">${fmt(x.min_out, "lean", 0)}</td><td class="num">${fmt(x.received, "lean", 0)}</td><td>${txLink(x.sig)}</td></tr>`).join("")}</tbody></table>` : `<p class="note">No buyback yet.</p>`}
    ${t.treasury ? `<div class="facts"><div><span>Max per buyback</span><b>${fmt(t.treasury.maxIn, "sol", 6)} SOL</b></div><div><span>Interval</span><b>${span(t.treasury.interval)}</b></div><div><span>Pool</span><b>${acctLink(t.treasury.pool)}</b></div><div><span>Treasury authority</span><b>${acctLink(t.treasury.admin)}</b></div></div>` : ""}`;
  $("trBounties").innerHTML = t.bounties.length ? headRow + t.bounties.map(rowHtml).join("") : `<div class="empty-state">No treasury bounty yet.</div>`;
}

// ------------------------------------------------------------------ the directory of programs (DESIGN.md §9)

let dir = { programs: [], standard: null, loaded: 0 };
const dfilters = { q: "", cluster: "" };
const TIER = { pure: "Pure", frozen_partly: "Frozen, partly proven", proven_upgradeable: "Proven, upgradeable", listed: "Listed, unproven" };
const clusterName = (c) => (c === "mainnet-beta" ? "mainnet" : c);
const explorerOn = (cluster, kind, id) => `https://solscan.io/${kind}/${id}${cluster === "devnet" ? "?cluster=devnet" : ""}`;
const acctOn = (cluster, a, text = null) => (a ? `<a href="${explorerOn(cluster, "account", a)}" target="_blank" rel="noopener"><code>${esc(text || short(a))}</code></a>` : "–");
const progHref = (p) => `#p/${p.address}${p.cluster === "devnet" ? "/devnet" : ""}`;
// The address is a program's identity. A name is whatever its lister typed: shown in quotes, marked self-described.
const mid = (a) => (a ? `${a.slice(0, 6)}…${a.slice(-6)}` : "–");
const selfName = (p) => (p.name ? `<span class="selfd">“${esc(p.name)}” <i>self-described</i></span>` : `<span class="selfd"><i>no name given</i></span>`);
const WARN = { names_upgradeable_program: "names upgradeable code", names_program_of_unknown_state: "names code of unknown state", slots_with_different_adapters: "slots use different adapters" };
const clusterChips = (c) => (c === "devnet" ? '<span class="chip" title="Devnet: test tokens only">devnet beta</span>' : `<span class="chip">${clusterName(c)}</span>`);
/** The frozen fact as [class, word, sentence]. */
function frozenFact(f) {
  if (!f) return ["none", "Not read yet", "The program's accounts have not been read yet."];
  if (f.frozen === "frozen") return ["good", "Frozen", f.loader === "upgradeable" ? "The program has no upgrade authority: no key can replace its code." : `No key can replace its code: ${f.note || "this loader has no upgrade instruction"}.`];
  if (f.frozen === "upgradeable") return ["warn", "Upgradeable", "Its upgrade authority can replace the code at any time. What is proven holds for the code that is there now."];
  if (f.frozen === "closed") return ["bad", "Closed", "The program's code was closed: it cannot run."];
  return ["none", "Unknown", f.note ? `Not decided here: ${f.note}.` : "This page could not decide whether the code can be changed."];
}
/** The build-match fact as [class, word, sentence]. */
function buildFact(p) {
  if (!p.records_here) return ["none", "No build to compare", `Proofs are checked on ${clusterName(C.cluster)} for now, so no build is pinned for a ${clusterName(p.cluster)} program yet.`];
  if (p.build_match === "match") return ["good", "Build match", "The bytes on chain are the build the statements pin, followed only by zeros."];
  if (p.build_match === "stale") return ["bad", "Stale", "The code on chain is not the build the proofs were checked against: it was upgraded since, or never was that build. Those proofs do not count."];
  if (p.build_match === "differs") return ["bad", "Differs", "Statements pin a build for this program, and the code on chain is not it."];
  return ["none", "No build pinned", "No statement pins a build for this program yet."];
}
const slotStrip = (p) => `<span class="slots">${Object.entries(p.slots || {}).map(([n, v]) => `<span class="slot ${v ? esc(v.level) : ""}" title="${esc(n)}: ${esc(dir.standard?.slots?.[n]?.title || "")}${v ? ` · proven (${v.level === "bytecode" ? "of the bytecode" : v.level === "source" ? "of the Lean source, not of the deployed bytes" : "model-level"})` : " · not proven"}">${esc(n)}</span>`).join("")}</span>`;
/** Is this row the reference farm's program (the one whose app is a page of this site)? A label, not evidence. */
const isRefFarm = (p) => !!p.address && (C.farm?.clusters?.[p.cluster]?.program === p.address || (p.cluster === C.cluster && C.farm?.program === p.address));
/** …or an earlier program of the reference farm, which the one in force superseded? */
const isOldFarm = (p) => !!p.address && (C.farm?.clusters?.[p.cluster]?.superseded || []).includes(p.address);
const escrowText = (p) => [BigInt(p.escrow?.sol || 0) ? `${fmt(p.escrow.sol, "sol", 2)} SOL` : "", BigInt(p.escrow?.lean || 0) ? `${fmt(p.escrow.lean, "lean", 0)} $LEAN` : ""].filter(Boolean).join(" · ");

async function loadDir(force = false) {
  if (!force && Date.now() - dir.loaded < 8000) return dir;
  const j = await getJson("/api/programs");
  dir = { ...j, loaded: Date.now() };
  return dir;
}
function dirRow(p) {
  const [fc, fw] = frozenFact(p.facts), [bc, bw] = buildFact(p), n = p.counts?.slots ?? 0, custom = (p.counts?.bytecode ?? 0) + (p.counts?.source ?? 0) + (p.counts?.model ?? 0) - n;
  return `<a class="drow" href="${progHref(p)}">
    <div class="title"><b class="mono">${mid(p.address)}</b><div class="meta">${selfName(p)}${clusterChips(p.cluster)}${isRefFarm(p) ? '<span class="chip" title="The Lean Farms reference farm: under review">reference farm · under review</span>' : ""}${isOldFarm(p) ? '<span class="chip" title="An earlier program of the Lean Farms reference farm: frozen, superseded by a newer one">reference farm · superseded program</span>' : ""}</div></div>
    <div><span class="k">tier</span><span class="tier ${esc(p.tier)}">${TIER[p.tier] || esc(p.tier)}</span></div>
    <div><span class="k">code</span><span class="fact ${fc}">${fw}</span>${(p.warnings || []).map((w) => `<small class="bad">${esc(WARN[w] || w)}</small>`).join("")}</div>
    <div><span class="k">build</span><span class="fact ${bc}">${bw}</span></div>
    <div><span class="k">proven</span>${slotStrip(p)}${custom > 0 ? `<small>+ ${custom} custom</small>` : ""}${p.counts?.stale ? `<small class="bad">${p.counts.stale} stale</small>` : ""}</div>
    <div><span class="k">open bounties</span><span class="num">${p.open_bounties || 0}</span>${escrowText(p) ? `<small class="num">${escrowText(p)}</small>` : ""}</div></a>`;
}
const dirHead = `<div class="drow headrow" aria-hidden="true"><span>program</span><span>tier</span><span>code</span><span>build</span><span>proven</span><span>open bounties</span></div>`;
function renderDir() {
  const all = dir.programs, q = dfilters.q.trim().toLowerCase();
  $("dsListed").textContent = dir.loaded ? all.length : "–";
  $("dsFrozen").textContent = dir.loaded ? all.filter((p) => p.facts?.frozen === "frozen").length : "–";
  $("dsProven").textContent = dir.loaded ? all.filter((p) => p.tier !== "listed").length : "–";
  const list = all.filter((p) => (!dfilters.cluster || p.cluster === dfilters.cluster) && (!q || [p.name, p.address, p.description].some((x) => String(x || "").toLowerCase().includes(q))));
  const proven = list.filter((p) => p.tier !== "listed"), rest = list.filter((p) => p.tier === "listed");
  $("dlist").innerHTML = proven.length ? dirHead + proven.map(dirRow).join("")
    : `<div class="empty-state">${!dir.loaded ? "Loading the directory…" : list.length ? "No listed program has a proof that applies to its code on chain yet. The listed ones are below; each shows the bounties open for it." : all.length ? "No program matches." : "No program is listed yet."}</div>`;
  $("dmore").hidden = !rest.length;
  $("dmoreN").textContent = rest.length ? `${rest.length} program${rest.length === 1 ? "" : "s"}: nothing proven that applies to the code on chain` : "";
  $("dlistUnproven").innerHTML = rest.map(dirRow).join("");
  if (!proven.length && rest.length) $("dmore").open = true;
  const s = dir.standard;
  if (s) {
    $("stdTitle").textContent = s.title;
    $("stdSlots").innerHTML = Object.entries(s.slots).map(([n, v]) => `<div><dt><span class="slot">${esc(n)}</span>${esc(v.title)}</dt><dd>${esc(v.text)}</dd></div>`).join("");
    $("stdPinned").textContent = s.pinned ? "" : "The standard's Lean files are not pinned in the checker yet, so no statement can fill a slot today.";
    $("stdPinned").hidden = !!s.pinned;
  }
}
$("dq").oninput = () => { dfilters.q = $("dq").value; renderDir(); };
$("dCluster").onclick = (e) => { const b = e.target.closest("button"); if (!b) return; dfilters.cluster = b.dataset.v; for (const x of $("dCluster").children) x.setAttribute("aria-pressed", String(x === b)); renderDir(); };
$("lpGo").onclick = (e) => runButton(e.target, async () => {
  const body = { address: $("lpAddr").value.trim(), cluster: $("lpCluster").value, name: $("lpName").value || null, url: $("lpUrl").value.trim() || null, description: $("lpDesc").value || null };
  const say = (cls, text) => { $("lpMsg").innerHTML = `<div class="msg ${cls}">${esc(text)}</div>`; };
  if (!M.isKey(body.address)) return say("bad", "That is not a program address (base58, 32 bytes).");
  say("", `Reading the program on ${clusterName(body.cluster)}…`);
  const r = await fetch(API + "/api/programs", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body), signal: AbortSignal.timeout(60000) });
  const j = await r.json().catch(() => ({}));
  if (!r.ok) return say("bad", j.error || `the backend answered ${r.status}`);
  say("ok", j.already ? "It is already listed." : "Listed.");
  dir.loaded = 0;
  location.hash = progHref(j.program);
});

// ---- one program ----

let curProg = null; // { key, data } | { key, missing }
const progKey = (arg) => arg;
async function loadProgram(arg) {
  const [address, cluster] = arg.split("/");
  try { curProg = { key: arg, data: await getJson(`/api/programs/${address}${cluster ? `?cluster=${cluster}` : ""}`) }; }
  catch (e) { if (/not listed/.test(e.message)) curProg = { key: arg, missing: true, address, cluster }; else throw e; }
  if (curProg.data?.standard) dir.standard = curProg.data.standard;
  return curProg;
}
const readAt = (f) => (f ? `Read ${rel(f.read_at)}${f.read_slot ? `, at slot ${Number(f.read_slot).toLocaleString("en-US")}` : ""} · ${date(f.read_at)}` : "Not read yet");
function renderProgram() {
  if (!curProg) { $("program").innerHTML = `<div class="empty-state">Loading…</div>`; return; }
  const back = `<a class="back" href="#">← The directory</a>`;
  if (curProg.missing) {
    const ok = M.isKey(curProg.address);
    $("program").innerHTML = `${back}<div class="bhead"><h1>Not listed</h1></div><div class="card panel" style="max-width:720px">
      <p class="note">${ok ? `<code>${esc(curProg.address)}</code> is not in the directory${curProg.cluster ? ` on ${esc(clusterName(curProg.cluster))}` : ""}. Anyone can list it: the address is read from the chain and must be an executable program.` : "That is not a program address."}</p>
      ${ok ? `<a class="go" style="display:grid;place-items:center;text-decoration:none" href="#list" id="listThis">List this program</a>` : ""}</div>`;
    if (ok) $("listThis").onclick = () => { $("lpAddr").value = curProg.address; if (curProg.cluster) $("lpCluster").value = curProg.cluster; };
    return;
  }
  const { program: p, also, standard } = curProg.data, f = p.facts, c = p.cluster;
  const [fc, fw, ft] = frozenFact(f), [bc, bw, bt] = buildFact(p);
  const counted = p.properties.filter((x) => x.counts).length;
  const current = p.properties.filter((x) => !x.superseded), old = p.properties.filter((x) => x.superseded);
  const slotNames = Object.keys(standard?.slots || {});
  const slotsOpen = slotNames.filter((n) => !p.slots[n]);
  const propRow = (x) => {
    const st = dir.standard?.slots?.[x.slot];
    const bad = x.flags.filter((fl) => /^(TRIVIAL|REFUTED)/.test(fl));
    return `<div class="prop"><span class="slot ${x.counts ? esc(x.subject) : ""}">${x.slot ? esc(x.slot) : "+"}</span>
      <div><b>${esc(x.title)}</b>${x.slot ? `<p>${esc(st?.text || "")}</p>` : x.superseded ? `<p>A statement of an earlier version of the standard, which the one in force replaced. It is shown for the record: it fills no slot and cannot count towards the top tier.</p>` : `<p>A custom property, in its sponsor's words. Read the statement for what it says.</p>`}
        ${(x.files || []).some((fl) => fl.path === "Bounty.lean") ? `<details class="file"><summary>The statement as written (<code>Bounty.lean</code>)${x.slot ? "" : ` and ${Math.max(0, x.files.length - 1)} more file${x.files.length === 2 ? "" : "s"}`}</summary>${(x.slot ? x.files.filter((fl) => fl.path === "Bounty.lean") : x.files).map((fl) => `<p class="note"><code>${esc(fl.path)}</code></p>${fl.text != null ? `<pre class="src">${esc(fl.text)}</pre>` : ""}`).join("")}</details>` : ""}
        <div class="links"><a href="#b/${esc(x.bounty)}">The statement and its bounty</a><button class="linkbtn" data-record="${esc(x.record)}">Signed record of the check</button><button class="linkbtn" data-record="${esc(x.preflight)}">Signed preflight</button>
          ${x.flags.map((fl) => `<span class="flag ${/^(TRIVIAL|REFUTED|CHAIN_DIFFERS)/.test(fl) ? "bad" : ""}" title="${esc((FLAGS[fl.split(":")[0]] || ["", ""])[1])}">${esc(fl.split(":")[0])}</span>`).join("")}</div>
        ${x.subject === "source" ? `<p><b>Source level.</b> This is proven of the program's Lean source, not of the deployed bytes: it does not count towards the top tier. ${x.build_hash ? `Its package pins build <code>${shortHash(x.build_hash)}</code>, which ${x.build === "match" ? "is the code on chain" : "is not the code on chain (so it does not count)"}; that this build does what the source says is not part of the proof.` : "Its package pins no build."}</p>` : ""}
        ${x.build === "stale" && x.subject !== "source" ? `<p class="bad">Stale: this was proven of build <code>${shortHash(x.build_hash)}</code>, and the code on chain is not that build. It does not count.</p>` : ""}
        ${bad.length ? `<p class="bad">The preflight flagged this statement (${esc(bad.join(", "))}). It does not count.</p>` : ""}</div>
      <div class="side2">${kindChip(x.subject)}${x.superseded ? '<span class="pill">superseded</span>' : x.build === "stale" ? '<span class="stale">stale</span>' : x.counts ? '<span class="pill accepted">proven</span>' : '<span class="pill">not counted</span>'}<small class="note">${x.proven_at ? date(x.proven_at) : ""}</small></div></div>`;
  };
  // the adapter: what the protocol told the standard (which account is the vault, how a position is read)
  const stdProps = p.properties.filter((x) => x.slot && x.adapter);
  const adapters = [...new Set(stdProps.map((x) => x.adapter))].map((hsh) => {
    const of = stdProps.filter((x) => x.adapter === hsh), files = new Map();
    for (const x of of) for (const fl of x.files || []) if (fl.path !== "Bounty.lean") files.set(fl.sha256 + fl.path, fl);
    return { hash: hsh, slots: of.map((x) => x.slot), files: [...files.values()], inPlace: ![...files.values()].length, text: of.find((x) => x.adapter_text)?.adapter_text ?? null };
  });
  const fileBlock = (fl) => `<details class="file" open><summary><code>${esc(fl.path)}</code> <small class="note">sha256 ${esc(fl.sha256.slice(0, 16))}… · ${fl.size} bytes</small></summary>${fl.text != null ? `<pre class="src">${esc(fl.text)}</pre>` : `<p class="note">Too large to show here: it is in the statement package.</p>`}</details>`;
  const adapterHtml = adapters.length ? `<div class="sec"><h2>The adapter</h2><div class="card panel">
      <p class="note"><b>Read this before anything else.</b> The standard's statements are about whatever the protocol's <i>adapter</i> points them at: which account is the vault, how a position's stake is read. A filled slot means the standard holds <b>for this adapter</b>. If the adapter names the wrong vault, or reads a position in a way that leaves funds out, the proofs are true and say nothing about those funds. The checker does not judge an adapter; it is shown here in full so that anyone can.</p>
      ${p.adapters_differ ? `<div class="msg bad">The slots are proven with different adapters, so they are not properties of one thing. This program cannot be Pure until all of them use the same adapter.</div>` : ""}
      ${adapters.map((a) => `<div class="facts"><div><span>Adapter hash</span><b><code title="${esc(a.hash)}">${shortHash(a.hash)}</code></b></div><div><span>Used by</span><b>${esc(a.slots.sort().join(", "))}</b></div></div>
        <p class="note">The hash is in each of those slots' signed preflight records: the same hash means the same adapter files and the same named constants.</p>
        ${a.text ? `<p class="note">This adapter came with a proof uploaded as an export. What follows is printed by the checker's binding program from the kernel's terms (no source was read; names of bound variables are labels): <a href="${API}/api/adapters/${esc(a.text)}" target="_blank" rel="noopener">the adapter as the kernel has it</a>.</p>`
          : a.files.length ? a.files.map(fileBlock).join("") : `<p class="note">This adapter is written inside the statement itself (<code>Bounty.lean</code>): open the statement of each slot below.</p>`}`).join('<hr style="border:0;border-top:1px solid var(--paper-3);width:100%">')}
    </div></div>` : "";
  // what the code depends on from outside: the programs its build names, the mints named for it
  const d = p.depends, frz = (x) => (x == null ? '<span class="note">not read yet</span>' : x === "frozen" ? '<span class="good">frozen</span>' : x === "upgradeable" ? '<span class="bad">upgradeable</span>' : `<span class="warn">${esc(x)}</span>`);
  const mintRow = (m) => {
    if (!m.program) return `<tr><td>${acctOn(c, m.address)}</td><td colspan="3"><span class="note">${m.read_at ? "no longer a token mint" : "not read yet"}</span></td></tr>`;
    const flags = [m.freeze_authority ? `<span class="bad">Freeze authority ${acctOn(c, m.freeze_authority)}: it can freeze any account holding this token, a vault included.</span>` : `<span class="good">No freeze authority.</span>`,
      m.mint_authority ? `<span class="warn">Mint authority ${acctOn(c, m.mint_authority)}: it can make more of this token.</span>` : `<span class="good">No mint authority: the supply is fixed.</span>`,
      ...(m.risky_extensions || []).map((e) => `<span class="bad">Token-2022 extension: ${esc(e)}.</span>`)];
    return `<tr><td>${acctOn(c, m.address)}<br><small class="note">${m.program === "token-2022" ? "Token-2022" : "SPL Token"}${m.extensions?.length ? ` · ${esc(m.extensions.join(", "))}` : ""}</small></td><td>${flags.join("<br>")}</td><td class="hide-s"><small class="note">read ${rel(m.read_at)}</small></td></tr>`;
  };
  const dependsHtml = `<div class="sec"><h2>What the code depends on from outside</h2><div class="card panel">
      <p class="note">A frozen program can still be affected by what it calls and by the tokens it holds. These are read from the chain like the facts above. They do not change the tier; they are for you to weigh.</p>
      <h3><span class="tag">programs</span>Named in the code</h3>
      ${!d || d.cpi == null ? `<p class="note">The code has not been scanned yet.</p>` : `<p class="note">${d.cpi ? "The code makes cross-program calls." : "No cross-program call was found in the code."} ${d.calls.length ? "Addresses of known programs found among its constants:" : "No known program's address was found among its constants."}</p>
        ${d.calls.length ? `<table class="t"><thead><tr><th>program</th><th>can its code change?</th><th class="hide-s">read</th></tr></thead><tbody>${d.calls.map((x) => `<tr><td>${x.listed ? `<a href="#p/${esc(x.address)}/${esc(c)}"><code>${short(x.address)}</code></a>` : acctOn(c, x.address)}${x.known_as ? ` <small class="note">${esc(x.known_as)}</small>` : ""}</td>
          <td>${frz(x.frozen)}${x.authority ? ` by ${acctOn(c, x.authority)}` : ""}</td><td class="hide-s"><small class="note">${x.read_at ? rel(x.read_at) : "–"}</small></td></tr>`).join("")}</tbody></table>` : ""}
        <p class="note">This is a scan for the addresses of well-known and listed programs, not a proof: a program can also compute an address while it runs. What a proof assumes about calls is in its statement.</p>`}
      <h3 style="margin-top:8px"><span class="tag">tokens</span>Mints named for this program</h3>
      ${d?.mints?.length ? `<table class="t"><thead><tr><th>mint</th><th>who controls it</th><th class="hide-s">read</th></tr></thead><tbody>${d.mints.map(mintRow).join("")}</tbody></table>` : `<p class="note">No mint has been named.</p>`}
      <p class="note">Anyone can name a mint here; that this program uses it is the namer's word, not something derived from the proofs, and the list may be incomplete. What is shown about each mint is read from the chain.</p>
      <div class="topup"><input id="mintAddr" placeholder="A token mint's address" spellcheck="false" autocomplete="off"><button id="mintGo" type="button">Read this mint</button></div><div id="mintMsg"></div>
    </div></div>`;
  const tierLine = { pure: "Frozen, the code on chain is the build that was checked, and the standard's seven statements are proven of that bytecode for the adapter shown below. That is all it says.",
    frozen_partly: p.counts.slots_source && !p.counts.slots_bytecode ? "Frozen, with properties proven of the program's Lean source. Nothing here is proven of the deployed bytes yet, so this is not the top tier."
      : "Frozen, with some properties proven. The ones proven are listed below; nothing is known here about the rest.", proven_upgradeable: "Something is proven of the code on chain now, and an authority can replace that code at any time.",
    listed: "Nothing proven through the checker applies to the code on chain." }[p.tier];
  const missing = slotsOpen.map((n) => `<div class="prop"><span class="slot">${esc(n)}</span><div><b>${esc(standard.slots[n].title)}</b><p>${esc(standard.slots[n].text)}</p></div><div class="side2"><span class="pill">not proven</span></div></div>`).join("");
  const open = p.bounties.filter((b) => b.state === "open");
  $("program").innerHTML = `${back}
    <div class="bhead"><h1 class="addr">${esc(p.address)}</h1>
      <div class="row">${selfName(p)}</div>
      <div class="row"><span class="tier ${esc(p.tier)}">${TIER[p.tier] || esc(p.tier)}</span>${clusterChips(c)}${acctOn(c, p.address, "explorer")}${(p.warnings || []).map((w) => `<span class="stale">${esc(WARN[w] || w)}</span>`).join("")}${also?.length ? also.map((o) => `<a class="chip" style="text-decoration:none" href="#p/${esc(p.address)}/${esc(o)}">also on ${esc(clusterName(o))} →</a>`).join("") : ""}</div>
      <div class="kindband" style="border-left-color:var(--accent)"><div><b>${TIER[p.tier] || esc(p.tier)}</b><p>${esc(tierLine || "")} Names, descriptions and titles are not evidence and move nothing here.</p></div></div>
      ${p.description || p.url ? `<div class="kindband" style="border-left-color:var(--paper-3)"><div><b>From whoever listed it (self-described, not checked; the address above is the program's identity)</b><p>${esc(p.description || "")}${p.url ? ` <a href="${esc(p.url)}" target="_blank" rel="noopener nofollow ugc">${esc(p.url)}</a>` : ""}</p></div></div>` : ""}
      ${c === "devnet" ? `<div class="kindband" style="border-left-color:var(--warn)"><div><b>Devnet beta</b><p>This program is on devnet: test tokens only.</p></div></div>` : ""}
      ${isOldFarm(p) ? `<div class="kindband" style="border-left-color:var(--warn)"><div><b>An earlier program of the Lean Farms reference farm: superseded</b><p>${c === "devnet" ? "Devnet beta, test tokens only." : "On mainnet: real funds."} The reference farm has a newer program; this one is frozen and still runs, so positions in its farms can claim and exit. What is proven below is about this program. <a href="#farm">The reference farm's farms →</a></p></div></div>` : ""}
      ${isRefFarm(p) ? `<div class="kindband" style="border-left-color:var(--warn)"><div><b>The Lean Farms reference farm: under review</b><p>${c === "devnet" ? "Devnet beta, test tokens only." : "On mainnet: real funds."} The standard's seven properties are proven of its Lean source so far; the proof that the deployed bytes do what the source says is in progress, and P4 (exit) cannot be carried to bytecode by the standard yet, so this program cannot be Pure today. The tier above is computed like every other row's. <a href="#farm">Farms on this program →</a></p></div></div>` : ""}</div>
    <div class="fgrid">
      <div class="card fcard"><span class="tag">1 · can the code change?</span><div class="verdict ${fc}">${fw}</div><p>${esc(ft)}</p>
        <div class="facts">${f?.authority ? `<div><span>Upgrade authority</span><b>${acctOn(c, f.authority)}</b></div>` : f?.frozen === "frozen" && f.loader === "upgradeable" ? `<div><span>Upgrade authority</span><b>none</b></div>` : ""}
          ${f?.last_deploy_slot != null ? `<div><span>Last deployed at slot</span><b>${Number(f.last_deploy_slot).toLocaleString("en-US")}</b></div>` : ""}
          ${f?.loader ? `<div><span>Loader</span><b>${esc({ upgradeable: "upgradeable loader", v2: "loader v2", v1: "loader v1", v4: "loader v4", native: "built in" }[f.loader] || f.loader)}</b></div>` : ""}
          ${f?.programdata ? `<div><span>Program data</span><b>${acctOn(c, f.programdata)}</b></div>` : ""}</div>
        <div class="readat">${readAt(f)}</div></div>
      <div class="card fcard"><span class="tag">2 · is it the build that was checked?</span><div class="verdict ${bc}">${bw}</div><p>${esc(bt)}</p>
        <div class="facts">${f?.code_sha256 ? `<div><span>Code on chain (sha256, zeros trimmed)</span><b><code title="${esc(f.code_sha256)}">${shortHash(f.code_sha256)}</code></b></div><div><span>Size</span><b>${Number(f.code_length).toLocaleString("en-US")} bytes</b></div>` : ""}
          ${(p.builds || []).map((b) => `<div><span>Pinned build <code>${shortHash(b.build_hash)}</code></span><b class="${b.verdict === "match" ? "good" : "bad"}">${b.verdict === "match" ? "on chain now" : "not on chain"}</b></div>`).join("")}
          ${f?.code_changed_at ? `<div><span>Code last seen to change</span><b>${date(f.code_changed_at)}</b></div>` : ""}</div>
        <div class="readat">${readAt(f)}</div></div>
      <div class="card fcard"><span class="tag">3 · what is proven?</span><div class="verdict ${counted ? "good" : "none"}">${counted} propert${counted === 1 ? "y" : "ies"}</div>
        <p>${counted ? `Proven in Lean and accepted by the checker${p.counts.slots ? `; ${p.counts.slots_bytecode} of ${slotNames.length} slots of the standard at bytecode level${p.counts.slots_source ? `, ${p.counts.slots_source} at source level (of the Lean source, not of the deployed bytes)` : ""}` : ""}.` : p.records_here ? "No accepted proof applies to the code on chain." : `Proofs are checked on ${esc(clusterName(C.cluster))} for now; none can be recorded for a ${esc(clusterName(c))} program yet.`} Each proof holds under <a href="#assumptions">these assumptions</a>.</p>
        <div>${slotStrip(p)}</div>
        <div class="readat">From the checker's signed record log${p.counts.stale ? ` · ${p.counts.stale} stale` : ""}</div></div>
    </div>
    <div class="sec"><h2>Proven properties</h2><div class="card panel">
      ${current.length ? current.map(propRow).join("") : `<p class="note">Nothing has been proven of this program through the checker${p.records_here ? "" : ` (it checks ${esc(clusterName(C.cluster))} statements for now)`}. Proofs made elsewhere are not shown: only the checker's signed records count here.</p>`}
      ${missing ? `<h3 style="margin-top:8px"><span class="tag">standard</span>Slots not proven</h3>${missing}` : ""}
      ${old.length ? `<details class="more" style="margin-top:8px"><summary style="color:var(--ink);font-size:16px">Statements of a superseded standard <small style="color:var(--ink-3);font-weight:400">${old.length}, kept for the record: they count for nothing here</small></summary>${old.map(propRow).join("")}</details>` : ""}
      <p class="note">What a proof assumes (the sBPF model, the token specification, the runtime's behaviour at a call) and what it does not cover (price risk, among others): <a href="#assumptions">how to read this</a>.</p>
    </div></div>
    ${adapterHtml}
    ${dependsHtml}
    <div class="sec"><h2>Bounties for this program</h2>
      <div class="blist">${p.bounties.length ? p.bounties.map((b) => `<a class="brow" style="grid-template-columns:minmax(0,1fr) 150px 96px" href="#b/${esc(b.address)}"><div class="title"><b>${esc(b.title || `Bounty ${short(b.address)}`)}</b><div class="meta">${kindChip(b.subject || "model")}</div></div>
        <div class="rw"><b class="num">${amount(b.reward, b.kind)}</b></div><div>${pill(b.state)}</div></a>`).join("") : `<div class="empty-state">No bounty names this program${p.records_here ? "" : ` on ${esc(clusterName(C.cluster))}, where the bounties run for now`}.</div>`}</div>
      <div class="card panel" style="margin-top:14px"><h3><span class="tag">fund</span>Pay for a proof</h3>
        <p class="note">${open.length ? `${open.length} bount${open.length === 1 ? "y is" : "ies are"} open: add to one from its page, or post another statement.` : "Post a bounty: freeze a property of this program as a Lean statement and escrow a reward for its proof."}${slotsOpen.length && standard?.pinned ? ` Slots of the standard still open: ${esc(slotsOpen.join(", "))}.` : ""} A bounty buys a proof if one exists; it buys no rank.</p>
        <a class="go" style="display:grid;place-items:center;text-decoration:none" href="#post">Fund a proof</a></div>
    </div>`;  $("mintGo").onclick = (e) => runButton(e.target, () => nameMint(p));
}

async function nameMint(p) {
  const mint = $("mintAddr").value.trim(), say = (cls, text) => { $("mintMsg").innerHTML = `<div class="msg ${cls}">${esc(text)}</div>`; };
  if (!M.isKey(mint)) return say("bad", "That is not an address.");
  const r = await fetch(`${API}/api/programs/${p.address}/mints`, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ cluster: p.cluster, mint }), signal: AbortSignal.timeout(30000) });
  const j = await r.json().catch(() => ({}));
  if (!r.ok) return say("bad", j.error || `the backend answered ${r.status}`);
  curProg = { key: curProg.key, data: j }; renderProgram();
}

/** The reference farm's own app (farmpage.js): the farms on the reference program, one farm, opening a farm. */
const FARM = farmPage({ $, esc, getJson, rawRpc, send, toast, askWallet, runButton, short, date, span, sleep, api: API, config: () => C, user: () => user });

// ------------------------------------------------------------------ records

async function showRecord(hash) {
  const r = await getJson(`/api/verdicts/${hash}`);
  let pretty = r.record; try { pretty = JSON.stringify(JSON.parse(r.record), null, 2); } catch {}
  $("recTitle").textContent = `${r.kind === "preflight" ? "Preflight" : "Check"} record`;
  $("recBody").innerHTML = `<div class="facts"><div><span>sha256 (the verdict hash)</span><b><code>${esc(r.hash)}</code></b></div><div><span>Signature</span><b><code>${esc(String(r.signature).slice(0, 24))}…</code></b></div>
    <div><span>Signed by the checker key</span><b class="${r.signed ? "good" : "bad"}">${r.signed ? "yes (checked by the backend; the watchdog checks it on its own)" : "no"}</b></div></div>
    <pre class="src">${esc(pretty)}</pre><p class="note">The signature covers 0xff ‖ "lean-proof-market verdict v1\\n" ‖ sha256 of the record's exact bytes.</p>`;
  $("recordDialog").showModal();
}
document.addEventListener("click", (e) => {
  const r = e.target.closest("[data-record]"); if (r && r.dataset.record && r.dataset.record !== "undefined") { e.preventDefault(); showRecord(r.dataset.record).catch((x) => toast("Couldn't load the record", x.message, "bad")); }
  const c = e.target.closest("[data-copy]"); if (c) { navigator.clipboard?.writeText($(c.dataset.copy).textContent); c.textContent = "copied"; setTimeout(() => (c.textContent = "copy"), 1500); }
});

// ------------------------------------------------------------------ routing, chrome, start

function viewOf() {
  const h = location.hash.slice(1);
  if (h.startsWith("b/")) return ["bounty", h.slice(2)];
  if (h.startsWith("p/")) return ["program", h.slice(2)];
  if (h.startsWith("farm/") || h === "farm") return ["farm", h.slice(5)];
  if (h === "bounties") return ["browse", null];
  // the directory is the front page; #read, #assumptions and #list are places on it
  return [["post", "mine", "checker", "treasury"].includes(h) ? h : "dir", ["read", "assumptions", "list"].includes(h) ? h : null];
}
async function refreshView(force = false) {
  const [v, arg] = viewOf();
  try {
    if (v === "dir") { await loadDir(force); renderDir(); }
    if (v === "program") { if (!curProg || curProg.key !== arg || force) await loadProgram(arg); renderProgram(); }
    if (v === "farm") await FARM.show(arg, force);
    if (v === "browse") { await loadBounties(force); renderBrowse(); }
    if (v === "bounty") { if (!cur || cur.b.address !== arg || force) await loadBounty(arg); renderBounty(); }
    if (v === "mine") await renderMine();
    if (v === "checker") await renderChecker();
    if (v === "treasury") await renderTreasury();
    if (v === "post") { renderPost(); fillStandardSlots(); }
  } catch (e) {
    if (v === "bounty") $("bounty").innerHTML = `<a class="back" href="#bounties">← All bounties</a><div class="empty-state">${esc(e.message)}</div>`;
    else if (v === "program") $("program").innerHTML = `<a class="back" href="#">← The directory</a><div class="empty-state">${esc(e.message)}</div>`;
    else if (v === "farm") { if (!force) $("farm").innerHTML = `<a class="back" href="#">← The directory</a><div class="empty-state">${esc(e.message)}</div>`; }
    else toast("The backend did not answer", e.message, "bad");
  }
}
function route() {
  const [v, arg] = viewOf();
  for (const s of document.querySelectorAll(".view")) s.hidden = s.id !== `view-${v}`;
  const tab = { bounty: "browse", program: "dir" }[v] || v;
  for (const a of document.querySelectorAll(".tabs a")) { if (a.dataset.view === tab) a.setAttribute("aria-current", "page"); else a.removeAttribute("aria-current"); }
  if (v === "bounty" && cur?.b.address !== arg) { cur = null; renderBounty(); }
  if (v === "program" && curProg?.key !== arg) { curProg = null; renderProgram(); }
  if (v === "dir") renderDir();
  const done = v === "farm" ? FARM.show(arg, "nav").catch((e) => { $("farm").innerHTML = `<a class="back" href="#">← The directory</a><div class="empty-state">${esc(e.message)}</div>`; }) : refreshView();
  if (v === "dir" && arg) { const go = () => $(arg)?.scrollIntoView({ block: "start" }); go(); done.then(go); }
}
addEventListener("hashchange", () => { if (viewOf()[0] !== "dir" || !viewOf()[1]) scrollTo(0, 0); route(); });
setInterval(() => { for (const el of document.querySelectorAll("[data-until]")) el.textContent = rel(Number(el.dataset.until)); }, 1000);
setInterval(() => { if (document.visibilityState === "visible" && !document.querySelector("dialog[open]") && !["post"].includes(viewOf()[0]) && !(viewOf()[0] === "dir" && document.activeElement?.closest?.("#list")) && viewOf()[0] !== "program") refreshView(true); }, 20000);

$("connect").onclick = async () => {
  if (user) { try { await wallet.features["standard:disconnect"]?.disconnect(); } catch {} wallet = account = user = null; store.set("lpm.wallet", ""); onWallet(); return; }
  askWallet();
};
for (const d of document.querySelectorAll("dialog")) d.addEventListener("click", (e) => { if (e.target === d || e.target.closest("[data-close]")) d.close(); });
const root = document.documentElement;
$("theme").onclick = () => { root.dataset.theme = root.dataset.theme === "night" ? "blue" : "night"; store.set("theme", root.dataset.theme); };
addEventListener("scroll", () => $("nav").classList.toggle("scrolled", scrollY > 8), { passive: true });
$("tExpiry").value = new Date(Date.now() + 30 * 86400000 - new Date().getTimezoneOffset() * 60000).toISOString().slice(0, 16);

(async () => {
  try { C = { ...C, ...(await getJson("/api/config")) }; } catch (e) { toast("The backend did not answer", e.message, "bad"); }
  $("cluster").textContent = C.cluster;
  // with the reference farm on mainnet, "only read" would be untrue of its page: say what is so
  if (C.farm?.clusters?.["mainnet-beta"]?.program) $("betaNote").textContent = "Mainnet programs are only read by the directory; the reference farm's mainnet page moves real funds.";
  loadInvited();
  route();
  setTimeout(async () => {
    const w = usable().find((x) => x.name === store.get("lpm.wallet", ""));
    if (!w) return;
    try { const r = await w.features["standard:connect"].connect({ silent: true }); const acc = (r.accounts || w.accounts)[0]; if (acc) { wallet = w; account = acc; user = new PublicKey(acc.address); onWallet(); } } catch {}
  }, 400);
})();
