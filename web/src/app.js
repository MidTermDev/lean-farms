// The Lean Proof Market's page: bounties from the backend (server/), every transaction built here with market.js and
// handed to the user's wallet to sign. Statement packages and archives are checked and hashed in the browser before
// they are uploaded or committed (pkg.js, the same rules the backend and the checker apply). No key, no custody.

import { Buffer } from "buffer";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { getWallets } from "@wallet-standard/app";
import * as M from "./market.js";
import { readTar, checkPackage, checkArchive, LIMITS, isGzip } from "./pkg.js";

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
async function rawRpc(method, params) {
  const r = await fetch(API + "/api/rpc", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }), signal: AbortSignal.timeout(20000) });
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
const kindChip = (subject) => (subject === "bytecode" ? `<span class="chip bytecode" title="About the deployed build">bytecode</span>` : `<span class="chip model" title="About a Lean model of the program">model-level</span>`);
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
  if (c && M.MARKET_ERRORS[parseInt(c[1], 16)]) return `The market refused it: ${M.MARKET_ERRORS[parseInt(c[1], 16)]}.`;
  if (/insufficient (funds|lamports)/i.test(m)) return "Not enough SOL in the wallet.";
  return m.slice(0, 300);
}
/** Signs (the wallet, plus `extra` keypairs), sends through the relay and waits for confirmation: the signature. */
async function send(label, ixs, extra = []) {
  if (!user) { askWallet(); throw new Error("connect a wallet first"); }
  const busy = toast(label, "Waiting for your wallet to sign", "busy", null, true);
  try {
    const { blockhash } = await connection.getLatestBlockhash("confirmed");
    const tx = new Transaction({ feePayer: user, recentBlockhash: blockhash }).add(...ixs.map((x) => (x instanceof TransactionInstruction ? x : toIx(x))));
    if (extra.length) tx.partialSign(...extra);
    const [out] = await wallet.features["solana:signTransaction"].signTransaction({ transaction: tx.serialize({ requireAllSignatures: false, verifySignatures: false }), account, chain: chain() });
    const sig = await connection.sendRawTransaction(out.signedTransaction, { skipPreflight: false, maxRetries: 5 });
    busy.querySelector("span").textContent = "Sent. Waiting for the network to confirm";
    for (let i = 0; i < 60; i++) {
      const st = (await connection.getSignatureStatuses([sig])).value[0];
      if (st?.err) throw new Error(JSON.stringify(st.err));
      if (st && (st.confirmationStatus === "confirmed" || st.confirmationStatus === "finalized")) { busy.remove(); toast(`${label}: done`, "", "ok", explorer("tx", sig)); return sig; }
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
  const band = subject === "bytecode"
    ? `<div class="kindband"><span class="chip bytecode">bytecode</span><div><b>A statement about the deployed build.</b><p>It speaks of the exact <code>program.so</code> whose sha256 is pinned in the bounty (<code>${shortHash(b.build_hash)}</code>), under the kit's sBPF v3 model.
       ${chainMatch === "match" ? "At preflight the program on chain was this build, followed by zeros." : chainMatch === "differs" ? '<span class="bad">At preflight the program on chain was not this build.</span>' : "The program on chain was not compared at preflight."} An upgrade later does not change what the statement is about.</p></div></div>`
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
      <td>${s.verdict ? `<button class="linkbtn" data-record="${s.verdict.hash}">record</button>${s.verdict.log_sha256 ? ` · <a href="${API}/api/logs/${s.verdict.log_sha256}" target="_blank" rel="noopener">log</a>` : ""}` : ""}
        ${canReveal && (mine || myPending.some((p) => p.index === s.index)) ? `<button class="smallbtn" data-reveal="${s.index}">Upload archive</button>` : ""}
        ${s.archive_sha256 && b.state === "closed" ? ` · <a href="${API}/api/archives/${s.archive_sha256}">archive</a>` : ""} ${txLink(s.sig)}</td></tr>`;
  }).join("");
  const events = [
    ...(b.events || []).map((e) => ({ t: e.time, html: { Post: "Posted", Submit: `Submission #${e.index} committed`, Award: `Awarded to #${e.index}`, Veto: "Award vetoed: open again", Release: `Paid out${e.paid ? `: ${amount(e.paid, b.kind)} to the winner${e.fee && e.fee !== "0" ? `, ${amount(e.fee, b.kind)} fee` : ""}` : ""}`, Refund: "Refunded" }[e.name] || e.name, sig: e.sig })),
    ...(b.topups || []).filter((e) => e.sig !== b.posted?.sig).map((e) => ({ t: e.time, html: `Top-up of ${amount(e.amount, b.kind)} from ${acctLink(e.from)}`, sig: e.sig })),
    ...(b.topups || []).filter((e) => e.sig === b.posted?.sig).map((e) => ({ t: e.time, html: `Funded with ${amount(e.amount, b.kind)}`, sig: e.sig })),
    ...(b.verdicts || []).map((r) => ({ t: JSON.parse(r.record).finished || r.at, html: `Checker: #${r.index} ${pill(r.result)}`, rec: r.hash })),
  ].sort((x, y) => (y.t ?? 0) - (x.t ?? 0));
  const cmd = `curl -fo statement.tar.gz ${API || location.origin}/api/statements/${b.statement_hash}/package\nchecker/local-check.sh statement.tar.gz solution.tar.gz`;
  $("bounty").innerHTML = `
    <a class="back" href="#">← All bounties</a>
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
  if (user && invited === false) $("subInfo").innerHTML = `<div class="msg warn">This wallet is not invited to the devnet beta's checker: your proof will be committed and stored, then it waits (${esc(WAITING())}).</div>`;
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
        : `<div class="msg ok">Revealed as #${index} at ${date(r.receipt.uploaded)}. The checker builds it next; its verdict appears on the bounty page.</div>`;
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
      } else $("pfInfo").innerHTML = `<div class="msg"><span class="spin"></span>Waiting for the checker's preflight (${esc(s.job_state || "queued")}). It builds the statement, has both kernels check it, and probes it for 120 s each way: usually a few minutes.</div>`;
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
    $("pfInfo").innerHTML = `<div class="msg ${pf.result === "refused" ? "bad" : "ok"}">${pf.result === "refused" ? `Refused: ${esc(pf.reason)}` : "Both kernels accept the statement."} ${kindChip(pf.subject)}</div>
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
  return [["post", "mine", "checker", "treasury"].includes(h) ? h : "browse", null];
}
async function refreshView(force = false) {
  const [v, arg] = viewOf();
  try {
    if (v === "browse") { await loadBounties(force); renderBrowse(); }
    if (v === "bounty") { if (!cur || cur.b.address !== arg || force) await loadBounty(arg); renderBounty(); }
    if (v === "mine") await renderMine();
    if (v === "checker") await renderChecker();
    if (v === "treasury") await renderTreasury();
    if (v === "post") renderPost();
  } catch (e) {
    if (v === "bounty") $("bounty").innerHTML = `<a class="back" href="#">← All bounties</a><div class="empty-state">${esc(e.message)}</div>`;
    else toast("The backend did not answer", e.message, "bad");
  }
}
function route() {
  const [v, arg] = viewOf();
  for (const s of document.querySelectorAll(".view")) s.hidden = s.id !== `view-${v}`;
  for (const a of document.querySelectorAll(".tabs a")) { if (a.dataset.view === (v === "bounty" ? "browse" : v)) a.setAttribute("aria-current", "page"); else a.removeAttribute("aria-current"); }
  if (v === "bounty" && cur?.b.address !== arg) { cur = null; renderBounty(); }
  refreshView();
}
addEventListener("hashchange", () => { scrollTo(0, 0); route(); });
setInterval(() => { for (const el of document.querySelectorAll("[data-until]")) el.textContent = rel(Number(el.dataset.until)); }, 1000);
setInterval(() => { if (document.visibilityState === "visible" && !document.querySelector("dialog[open]") && !["post"].includes(viewOf()[0])) refreshView(true); }, 20000);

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
  loadInvited();
  route();
  setTimeout(async () => {
    const w = usable().find((x) => x.name === store.get("lpm.wallet", ""));
    if (!w) return;
    try { const r = await w.features["standard:connect"].connect({ silent: true }); const acc = (r.accounts || w.accounts)[0]; if (acc) { wallet = w; account = acc; user = new PublicKey(acc.address); onWallet(); } } catch {}
  }, 400);
})();
