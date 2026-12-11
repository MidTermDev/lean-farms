// The fair-presale launches (lean-launch): `/launch` lists them by phase, `/launch/<launch>[/<cluster>]` is one launch
// (its phases, the raise against its caps, the price, the connected wallet's share, the allocation table, the venue,
// the fee, the protocol it pins, what is proven and what is not covered, and the actions open now),
// `/launch/new[/<cluster>]` announces one. The programs are the ones pinned in config.js (`launches`); every account
// is read from the nodes the page asks directly (launchverify.js), and every transaction is built there from that
// read and shown to the visitor in words before the wallet signs it.
import { Keypair } from "@solana/web3.js";
import * as M from "./market.js";
import * as L from "./launch.js";
import * as LV from "./launchverify.js";
import * as LM from "./launchmint.js";

/** The Fair Presale Standard v1's slots (lean-launch standard/FairPresale/Standard.lean), each with the theorem that
 * proves it for the program (LeanLaunch/Proofs/Slots.lean) and its state as of lean-launch ec587d0: the per-instruction
 * theorems of Announce, Contribute, Claim, Refund, Reclaim and TeamClaim are proven on the standard axioms; Finalize's
 * is in progress, so no slot's theorem is closed yet. A slot shows as proven here only from the checker's signed
 * record in the directory. */
export const SLOTS = [
  ["F1", "Announced with notice; terms fixed", "The step that makes a launch records when it was announced, opens the window at least the notice later, and no later step changes a term.", "LeanLaunch.f1"],
  ["F2", "Frozen, this build", "The launch program has no upgrade authority and its bytes are the build named. A fact of the chain, read by the directory.", null],
  ["F3", "One price", "Every claim pays ⌊amount · tokens for contributors / raised⌋ tokens and ⌊amount · (raised − used) / raised⌋ back, exactly.", "LeanLaunch.f3"],
  ["F4", "The fee, exactly 5%", "Finalize records used = min(raised, hard cap) and pays ⌊used / 20⌋: half (rounded down) to the treasury, the rest to the buyback pot.", "LeanLaunch.f4"],
  ["F5", "The whole supply, the table disclosed", "Announce puts the whole supply in a vault only the program can sign for, records the allocation table summing to it, the team at most a tenth, the mint's powers and the protocol's derived destination.", "LeanLaunch.f5"],
  ["F6", "The raise to the pool", "Finalize puts the pool's share of the raise and the pool's tokens into the new pool, to within one part in 100,000.", "LeanLaunch.f6"],
  ["F7", "LP burned or locked", "The LP tokens are burned (Lean AMM, Raydium CPMM) or the position is locked for ever (Meteora DAMM v2), unless handed to the pinned protocol.", "LeanLaunch.f7burn / f7lock"],
  ["F8", "What is owed is covered", "At every step the launch holds what it owes its receipts; receipts and counters move together; Finalize runs only on covering counters.", "LeanLaunch.f8a, f8b, f8f"],
  ["F8r", "A SOL refund always goes through", "A refundable SOL receipt can always be refunded in full.", "LeanLaunch.f8r"],
  ["F10", "The launcher's one power", "The launcher can only reclaim the supply, before the window opens or once refunds are open.", "LeanLaunch.f10"],
  ["F12", "The team's schedule", "The team receives at most ⌊team tokens · elapsed / 182.5 days⌋ from the pool's opening.", "LeanLaunch.f12"],
  ["H1", "Handover to the pinned program only", "What is handed over goes only to the destination of the protocol pinned at Announce, after Finalize finds that program frozen and of the pinned bytes.", "LeanLaunch.h1"],
  ["H2", "Nothing leaves before Finalize", "Before Finalize nothing leaves the vault or the purse but as the slots above say.", "LeanLaunch.h2"],
];
const NOT_COVERED = `<ul class="know">
  <li><b>Price.</b> What the token is worth before, at or after the pool opens. Nothing here is about price.</li>
  <li><b>The venues' own programs.</b> Raydium CPMM, Meteora DAMM v2 and the mainnet Lean AMM can be upgraded by their teams. "LP burned" and "position locked" mean the launch program never moves them; a venue's future code could treat them otherwise.</li>
  <li><b>The token programs.</b> Token-2022 can be upgraded by its maintainers; the proofs assume only the runtime's rule about calls.</li>
  <li><b>USDC's issuer.</b> Circle can freeze USDC accounts. If it freezes the launch's USDC vault or your account, refunds and claims of a USDC launch stop until it unfreezes them.</li>
  <li><b>Same-block bots.</b> Finalize is open to anyone on purpose. A bot can finalize and buy from the new pool in the same transaction.</li>
  <li><b>Metadata.</b> The token's name, symbol and image, and whoever can change them. This page shows a name only as its maker wrote it.</li>
  <li><b>A pinned protocol's own behaviour.</b> It is checked frozen and of the pinned bytes; what it then does with what it holds is its own property, proven in the directory or not at all.</li>
  <li><b>The compiled program.</b> The slots are stated and proven of the program's Lean source. Nothing is proven of its deployed bytes yet: they are tested.</li>
  <li><b>Front ends, wallets and keys</b>, this page included, and what contributors do with their tokens.</li></ul>`;
const PHASE = { notice: ["Upcoming", "warn"], open: ["Live", "good"], finalize: ["Awaiting finalize", "warn"], refund: ["Refunding", "bad"], claim: ["Finalized", "good"], reclaimed: ["Reclaimed", "none"] };
const KIND = { 1: ["Contributors", "var(--accent)"], 2: ["Pool", "var(--ok)"], 3: ["Team", "var(--warn)"], 4: ["Protocol", "var(--model)"] };
const VENUE_NOTE = { 1: "A frozen copy of the Lean AMM (build c4f6e7e8): a new pool with a 1% fee.", 2: "Raydium CPMM, its 0.25% fee tier: a new pool.", 3: "Meteora DAMM v2, a customizable pool with a flat 1% fee over the whole price range." };

export function launchPage(x) {
  const { $, esc, getJson, send, toast, askWallet, runButton, short, date, span } = x;
  const me = () => x.user()?.toBase58() ?? null;
  // the pinned programs that are on chain (read once a page load): a pin made before its deploy is not used
  let live = null;
  const checkLive = async () => (live ??= await Promise.all(Object.keys(x.pins || {}).map((c) => LV.pinnedLaunches(x.pins, c)).sort((a, b) => (b.cluster === "mainnet-beta") - (a.cluster === "mainnet-beta"))
    .map((k) => (k.programs.length ? LV.deployed({ read: read(k.cluster), pin: k }).catch(() => ({ ...k, programs: [], unread: true })) : k)))
    .then((ks) => { if (ks.some((k) => k.unread)) setTimeout(() => { live = null; }, 15000); return ks; }));
  const clusters = () => (live || []).filter((k) => k.programs.length);
  const pinOf = (c) => (live || []).find((k) => k.cluster === c) || LV.pinnedLaunches(x.pins, c);
  const clusterName = (c) => (c === "mainnet-beta" ? "mainnet" : c);
  const isTest = (c) => c !== "mainnet-beta";
  const read = (c) => x.readerOn(c);
  const skew = {}; // cluster → the cluster's clock minus this computer's (seconds)
  const nowOn = (c) => Math.floor(Date.now() / 1000) + (skew[c] || 0);
  const until = (t, c) => { const u = t - (skew[c] || 0), n = Math.floor(Date.now() / 1000); return `<span data-until="${u}">${u > n ? `in ${span(u - n)}` : `${span(n - u)} ago`}</span>`; };
  const explorer = (kind, id, c) => `https://solscan.io/${kind}/${id}${c === "devnet" ? "?cluster=devnet" : ""}`;
  const acct = (a, c, text) => (a ? `<a href="${explorer("account", a, c)}" target="_blank" rel="noopener"><code>${esc(text || short(a))}</code></a>` : "–");
  const store = { get: (k) => { try { return JSON.parse(localStorage.getItem(k) || "[]"); } catch { return []; } }, add: (k, v) => { try { localStorage.setItem(k, JSON.stringify([...new Set([...store.get(k), v])].slice(-50))); } catch {} } };
  const rKey = (c, w) => `launch.receipts.${c}.${w}`, altKey = (c) => `launch.alt.${c}`, prepKey = (c, a) => `launch.amm.${c}.${a}`;
  store.one = (k) => { try { return JSON.parse(localStorage.getItem(k) || "null"); } catch { return null; } };
  store.put = (k, v) => { try { localStorage.setItem(k, JSON.stringify(v)); } catch {} };

  // ---- amounts ----
  function fmt(units, d, digits = 4) {
    if (units == null) return "–";
    const u = BigInt(units), base = 10n ** BigInt(d), whole = u / base;
    const frac = d ? (u % base).toString().padStart(d, "0").slice(0, whole >= 1000n ? 2 : digits).replace(/0+$/, "") : "";
    return whole.toLocaleString("en-US") + (frac ? "." + frac : "");
  }
  function parse(text, d) {
    const t = String(text ?? "").trim().replace(/,/g, "");
    if (!/^\d*\.?\d*$/.test(t) || t === "" || t === ".") return null;
    const [w, f = ""] = t.split(".");
    return f.length > d ? null : BigInt(w || "0") * 10n ** BigInt(d) + BigInt((f + "0".repeat(d)).slice(0, d) || "0");
  }
  const qsym = (l) => (l.quote === LV.USDC ? "USDC" : "SOL");
  const pct = (n, d) => (BigInt(d) ? `${(Number((BigInt(n) * 100000n) / BigInt(d)) / 1000).toLocaleString("en-US", { maximumFractionDigits: 2 })}%` : "–");
  const sig = (v) => (v ? v.toLocaleString("en-US", { maximumSignificantDigits: 4 }) : "0");
  /** Quote (whole units) per whole token at `used` quote base units for `tPresale` tokens. */
  const price = (used, tPresale, d, qd) => (BigInt(tPresale) ? (Number(used) / 10 ** qd) / (Number(tPresale) / 10 ** d) : 0);
  const tokName = (r) => (r.name?.name ? `“${esc(r.name.name)}”${r.name.symbol ? ` <small>${esc(r.name.symbol)}</small>` : ""}` : `<span class="mono">${esc(short(r.l.mint))}</span>`);
  const sym = (r) => (r.name?.symbol ? esc(r.name.symbol) : "tokens");
  const clusterChip = (c) => (isTest(c) ? `<span class="chip" title="Devnet: test tokens only">devnet · test tokens</span>` : `<span class="chip" style="background:var(--bad);color:#fff" title="Mainnet: real funds">mainnet · real funds</span>`);
  const phasePill = (p) => `<span class="lphase ${PHASE[p][1]}">${PHASE[p][0]}</span>`;
  const notDeployed = () => `<div class="placeholder"><b>The launch program is not deployed yet.</b><span>${(live || []).some((k) => k.unread) ? "This page could not read the chain to see whether the launch programs pinned in its config are there; it tries again shortly." : "Its six builds (one per venue, for mainnet and devnet) are tested and their source-level proofs are in progress. This page found none of the program ids pinned in its config on chain (it reads them itself). When they are deployed, launches appear here, read from the chain."}</span><a class="go ghost" style="display:inline-grid;place-items:center;text-decoration:none;max-width:280px" href="/">The directory</a></div>`;

  // ---- reading ----
  /** Addresses from a scan of the nodes asked directly; through the backend's relay if none answers (addresses only). */
  async function scanOn(c, program, filters) {
    try { return await LV.scan(x.verifyOn(c), fetch, program, filters); }
    catch { return (await x.rawRpc("getProgramAccounts", [program, { encoding: "base64", dataSlice: { offset: 0, length: 0 }, filters }], c)).map((a) => a.pubkey).filter(M.isKey); }
  }
  // what the page reads itself of a launch program: frozen, and its bytes the build pinned in config.js (F2); the
  // directory's tiers are the backend's word, so they are linked to, not shown
  const facts = new Map();
  const factsOf = (c, program) => { const prog = pinOf(c).programs.find((p) => p.program === program); if (!prog) return Promise.resolve({ problem: "not pinned" });
    if (!facts.has(program)) facts.set(program, LV.checkBuild({ read: read(c), prog }).catch((e) => ({ problem: e.message }))); return facts.get(program); };
  const factChip = (f) => (!f || f.problem ? `<span class="tier">not read</span>` : !f.frozen ? `<span class="tier proven_upgradeable" title="Read by this page">upgradeable</span>`
    : f.match === false ? `<span class="tier" style="color:var(--bad-ink)" title="Read by this page">not the pinned build</span>` : f.match ? `<span class="tier pure" title="Read by this page: no upgrade authority, and the bytes on chain are the build pinned in this site">frozen · pinned build</span>`
    : `<span class="tier frozen_partly" title="Read by this page">frozen · no build pinned</span>`);
  const dirLink = (program, c, text = "Its row in the directory →") => `<a href="/p/${esc(program)}/${esc(c)}" title="The directory's listing comes from this site's backend; this page does not check it">${text}</a>`;
  /** What a protocol gets, in plain words. */
  const protoWords = (l, qd, q) => { const s2 = LV.split(l); return [`${l.state === L.FINALIZED ? "" : "at today's raise "}${fmt(s2.protocol, qd)} ${q} (${pct(10000n - 500n - l.poolBps, 10000n)} of what is used)`, l.tProtocol ? `${fmt(l.tProtocol, l.decimals, 2)} tokens (${pct(l.tProtocol, l.tPresale + l.tPool + l.tTeam + l.tProtocol)} of the supply)` : "",
    l.lpMode ? "the LP: this program can withdraw the pool's liquidity" : "", l.mintMode ? "the mint authority: this program can mint more tokens" : ""].filter(Boolean); };
  const protoBanner = (l, qd, q, small = false) => `<div class="msg bad${small ? " lc-proto" : ""}"><b>A protocol program receives part of this launch.</b> ${small ? "" : `It is ${esc(short(l.protocol.program))}, pinned by the hash of its bytes. `}It gets ${esc(protoWords(l, qd, q).join("; "))}. What it then does is its own code's, not covered by the launch program's proofs.</div>`;

  // ------------------------------------------------------------------ the list
  let list = null; // { groups: [{ cluster, items, error }], rows }
  async function loadList() {
    const groups = [];
    for (const k of clusters()) {
      const g = { cluster: k.cluster, items: [], error: null };
      try {
        const named = (await Promise.all(k.programs.map((p) => scanOn(k.cluster, p.program, L.launchFilters())))).flat();
        const got = await LV.readLaunches({ read: read(k.cluster), pin: k, addresses: [...new Set(named)] });
        g.items = got.filter((r) => !r.error); g.unread = got.filter((r) => r.error);
        for (const r of g.items) r.name = LV.selfName(r.mintData);
        await LM.addMetaplexNames(read(k.cluster), g.items);
        if (g.items[0]) skew[k.cluster] = g.items[0].now - Math.floor(Date.now() / 1000);
      } catch (e) { g.error = e.message; }
      groups.push(g);
    }
    for (const g of groups) for (const r of g.items) r.facts = await factsOf(g.cluster, r.program);
    list = { groups };
  }
  const miniBar = (l) => { const top = l.raised > l.hard ? l.raised : l.hard; return `<div class="rbar mini"><i style="width:${Number((l.raised * 1000n) / (top || 1n)) / 10}%"></i><b style="left:${Number((l.soft * 1000n) / (top || 1n)) / 10}%"></b></div>`; };
  function card(r, c) {
    const l = r.l, p = LV.phase(l, nowOn(c)), q = qsym(l), qd = l.quoteDecimals;
    const when = p === "notice" ? `opens ${until(l.start, c)}` : p === "open" ? `closes ${until(l.end, c)}` : p === "finalize" ? `refunds open ${until(l.deadline, c)} if nobody finalizes` : p === "claim" ? `finalized ${date(l.opened)}` : p === "refund" ? (l.raised < l.soft ? "soft cap missed" : "not finalized in time") : "supply reclaimed";
    return `<a class="lcard card" href="/launch/${esc(r.address)}${clusters().length > 1 ? `/${esc(c)}` : ""}">
      <div class="lc-top"><div class="lc-name">${r.name?.name ? `“${esc(r.name.name)}”<small>${r.name.symbol ? `${esc(r.name.symbol)} · ` : ""}name self-described</small>` : `<span class="mono">${esc(short(r.l.mint))}</span><small>mint address, no name</small>`}</div>${phasePill(p)}</div>
      <div class="lc-meta"><span class="chip">${esc(LV.VENUES[l.venue])}</span><span class="chip">${q}</span>${isTest(c) ? '<span class="chip">devnet</span>' : '<span class="chip" style="background:var(--bad);color:#fff">mainnet · real funds</span>'}${factChip(r.facts)}<span class="chip">${l.lpMode ? "LP to the protocol" : l.venue === LV.DAMM ? "LP locked" : "LP burned"}</span></div>
      ${l.protocol ? protoBanner(l, qd, q, true) : ""}
      <div class="lc-raise"><b class="num">${fmt(l.raised, qd, 2)} ${q}</b><small>of ${fmt(l.hard, qd, 2)} hard cap · soft ${fmt(l.soft, qd, 2)}</small></div>${miniBar(l)}
      <div class="lc-when">${when}</div></a>`;
  }
  function renderList() {
    if (!clusters().length) { $("launch").innerHTML = `${listHead()}${notDeployed()}`; return; }
    const all = (list?.groups || []).flatMap((g) => g.items.map((r) => ({ r, c: g.cluster, p: LV.phase(r.l, nowOn(g.cluster)) })));
    const sec = (title, ps, note) => { const xs = all.filter((e) => ps.includes(e.p)).sort((a, b) => (a.r.l.start - b.r.l.start) * (ps.includes("claim") ? -1 : 1)); return xs.length ? `<div class="sec"><h2>${title} <small>${xs.length}</small></h2>${note ? `<p class="lnote">${note}</p>` : ""}<div class="lgrid">${xs.map((e) => card(e.r, e.c)).join("")}</div></div>` : ""; };
    const unread = (list?.groups || []).flatMap((g) => g.unread || []), bad = unread.length ? `<div class="msg warn">${unread.length} account${unread.length === 1 ? "" : "s"} of the launch programs could not be read as a launch, and ${unread.length === 1 ? "is" : "are"} not listed (${esc(unread[0].error)}).</div>` : "";
    const none = bad + (live || []).filter((k) => !k.programs.length && !k.unread).map((k) => `<div class="msg">On ${esc(clusterName(k.cluster))} the launch programs are not deployed yet: nothing is listed or sent there.</div>`).join("");
    const errs = none + (list?.groups || []).filter((g) => g.error).map((g) => `<div class="msg warn">The ${esc(clusterName(g.cluster))} nodes did not answer the search for launches (${esc(g.error)}). A launch can still be opened by its address: <code>/launch/&lt;address&gt;</code>.</div>`).join("");
    $("launch").innerHTML = `${listHead(all)}${errs}
      ${!list ? `<div class="empty-state"><span class="spin"></span>Reading the launches from the chain…</div>` : !all.length ? `<div class="empty-state">No launch has been announced on ${clusters().map((k) => esc(clusterName(k.cluster))).join(" or ")} yet. <a href="/launch/new" style="color:var(--accent)">Announce the first</a>.</div>` : ""}
      ${sec("Live", ["open"], "The presale window is open: contribute in SOL or USDC, everyone at the same price.")}${sec("Upcoming", ["notice"], "Announced, every term fixed; the window opens after the notice.")}
      ${sec("Awaiting finalize", ["finalize"], "The soft cap is met: anyone can finalize before the deadline.")}${sec("Refunding", ["refund"], "Every contributor can be refunded in full.")}${sec("Finalized", ["claim"], "The pool is open; contributors claim their tokens.")}${sec("Reclaimed", ["reclaimed"])}`;
  }
  const listHead = (all = []) => `<div class="vhead"><div><h1>Fair launches.</h1><p>Every term of a launch is fixed and on chain a day before its presale opens. Everyone pays the same price, and above the hard cap each contribution is scaled down and the rest refunded. At Finalize the program takes exactly 5% and puts the rest into a new pool on the launcher's venue, its LP burned or locked unless the launch hands it to a protocol program (marked in red); if the soft cap is missed, anyone can refund everyone.</p></div>
    <div class="stats"><div class="stat"><span class="tag">live</span><b>${all.filter((e) => e.p === "open").length}</b></div><div class="stat"><span class="tag">upcoming</span><b>${all.filter((e) => e.p === "notice").length}</b></div><div class="stat"><span class="tag">finalized</span><b>${all.filter((e) => e.p === "claim").length}</b></div></div></div>
    <div class="toolbar"><a class="connect" href="/launch/new" style="text-decoration:none;display:inline-grid;place-items:center">Announce a launch</a><span class="lnote">Read from the chain through the nodes this page asks directly. A listing here says nothing of a token's worth.</span></div>`;

  // ------------------------------------------------------------------ one launch
  let cur = null;
  async function loadLaunch(address, cluster) {
    const w = me();
    let r = null, last = null;
    for (const k of cluster ? [pinOf(cluster)] : clusters()) {
      try {
        let named = w ? store.get(rKey(k.cluster, w)) : [];
        if (w) for (const p of k.programs) named = named.concat(await scanOn(k.cluster, p.program, L.receiptFilters(address, w)).catch(() => []));
        r = await LV.readLaunch({ read: read(k.cluster), pin: k, address, wallet: w, receipts: named });
        r.cluster = k.cluster; break;
      } catch (e) { last = e; if (cluster && !/belongs to|no account|not an announced/.test(e.message)) throw e; }
    }
    if (!r) { cur = { address, missing: true, why: last?.message }; return; }
    skew[r.cluster] = r.now - Math.floor(Date.now() / 1000);
    r.name = LV.selfName(r.mintData);
    await LM.addMetaplexNames(read(r.cluster), [r]);
    cur = r;
    if (r.l.protocol) { r.proto = await LV.checkProtocol({ read: read(r.cluster), program: r.l.protocol.program }).catch((e) => ({ problem: e.message })); }
    r.facts = await factsOf(r.cluster, r.program);
    if (LV.phase(r.l, r.now) === "finalize") {
      const pin = pinOf(r.cluster), at = pin.alt || store.one(altKey(r.cluster));
      r.alt = await LV.readAlt({ read: read(r.cluster), pin, address: at }).catch((e) => ({ error: e.message, address: at }));
      r.short = await LV.rentShort({ read: read(r.cluster), pin, l: r.l }).catch(() => []);
      if (r.l.venue === LV.AMM) { r.prep = store.one(prepKey(r.cluster, address)); r.prepDone = await LV.ammPrepared({ read: read(r.cluster), pin, r, prep: r.prep }).catch(() => false); }
    }
    // a slot counts only with the checker's records verified here: signatures, this slot, the pinned build
    const props = (await getJson(`/api/programs/${r.program}?cluster=${r.cluster}`).catch(() => null))?.program?.properties || [], build = pinOf(r.cluster).programs.find((p) => p.program === r.program)?.build;
    r.verified = {};
    for (const [id] of SLOTS) { const pp = props.find((x2) => x2.slot === id && x2.record && x2.preflight); if (pp) { const v = await x.verifySlot(pp, id, build); if (v.ok) r.verified[id] = { ...pp, subject: pp.subject || "source" }; } }
  }
  function timeline(l, c) {
    const now = nowOn(c), p = LV.phase(l, now);
    const end = l.state === L.FINALIZED ? ["Finalized", l.opened] : p === "refund" || l.state === L.RECLAIMED ? ["Refunds open", l.raised < l.soft ? l.end : l.deadline] : ["Finalize deadline", l.deadline];
    const pts = [["Announced", l.announced], ["Presale opens", l.start], ["Presale closes", l.end], end];
    const at = pts.filter(([, t]) => t <= now).length;
    const big = { notice: ["Presale opens", l.start], open: ["Presale closes", l.end], finalize: ["Anyone can finalize. Refunds open", l.deadline] }[p];
    const msg = big ? `<div class="lclock"><span>${big[0]}</span><b class="num">${until(big[1], c)}</b><small>${date(big[1])}</small></div>`
      : `<div class="lclock"><span>${p === "claim" ? "Finalized" : p === "refund" ? "Refunds are open" : "Supply reclaimed by the launcher"}</span><b>${p === "claim" ? "Claims are open" : p === "refund" ? (l.raised < l.soft ? "Soft cap missed" : "Not finalized in time") : "Closed"}</b><small>${p === "refund" ? "Anyone can send any contributor's refund: the whole amount." : p === "claim" ? `The pool opened ${date(l.opened)}.` : ""}</small></div>`;
    return `<div class="card panel ltime"><h3><span class="tag">phases</span>Timeline</h3>${msg}
      <ol class="track">${pts.map(([name, t], i) => `<li class="${i < at ? "done" : ""} ${i === at - 1 ? "now" : ""}"><b>${name}</b><span class="num">${date(t)}</span></li>`).join("")}</ol>
      <p class="note">The notice between Announce and the window is at least ${span(pinOf(c).notice)} on ${esc(clusterName(c))}; the finalize window after it closes, ${span(pinOf(c).window)}. Times are the cluster's clock${cur?.chainClock ? " (read from its Clock sysvar)" : ""}.</p></div>`;
  }
  function raiseCard(r) {
    const l = r.l, qd = l.quoteDecimals, q = qsym(l), top = l.raised > l.hard ? l.raised : l.hard, at = (v) => Number((BigInt(v) * 1000n) / (top || 1n)) / 10;
    const used = l.state === L.FINALIZED ? l.used : LV.split(l).used, pr = price(used, l.tPresale, l.decimals, qd), over = l.raised > l.hard;
    return `<div class="card panel"><h3><span class="tag">raise</span>Raised against the caps</h3>
      <div class="lraised"><b class="num">${fmt(l.raised, qd)} ${q}</b><span>${pct(l.raised, l.hard)} of the hard cap · ${l.raised >= l.soft ? '<span class="good">soft cap met</span>' : `${pct(l.raised, l.soft)} of the soft cap`}</span></div>
      <div class="rbar" role="img" aria-label="Raised ${fmt(l.raised, qd)} of a hard cap of ${fmt(l.hard, qd)} ${q}"><i style="width:${Math.min(at(l.raised), at(l.hard))}%"></i>${over ? `<i class="over" style="left:${at(l.hard)}%;width:${at(l.raised) - at(l.hard)}%"></i>` : ""}${at(l.hard) - at(l.soft) < 22 ? `<b style="left:${at(l.soft)}%"></b><b class="hard" style="left:${at(l.hard)}%"><em>${l.soft === l.hard ? `soft = hard ${fmt(l.hard, qd, 2)}` : `soft ${fmt(l.soft, qd, 2)} · hard ${fmt(l.hard, qd, 2)}`}</em></b>` : `<b style="left:${at(l.soft)}%"><em>soft ${fmt(l.soft, qd, 2)}</em></b><b class="hard" style="left:${at(l.hard)}%"><em>hard ${fmt(l.hard, qd, 2)}</em></b>`}</div>
      <div class="lfacts">
        <div><span>${l.state === L.FINALIZED ? "Price paid" : "Price if it closed now"}</span><b class="num">${sig(pr)} ${q}</b><small>per token, the same for everyone</small></div>
        <div><span>Tokens for contributors</span><b class="num">${fmt(l.tPresale, l.decimals, 2)}</b><small>shared pro rata</small></div>
        <div><span>${over ? "Scaled to" : "Contributors"}</span><b class="num">${over ? pct(l.hard, l.raised) : Number(l.open).toLocaleString("en-US")}</b><small>${over ? "of each contribution is used; the rest is refunded" : "open receipts"}</small></div></div>
      <p class="note">${l.state === L.FINALIZED ? `Finalize used ${fmt(used, qd)} ${q}.` : "The price is what is used (the raise, at most the hard cap) divided by the contributors' tokens. Until the hard cap, every contribution raises it; above the hard cap it stays, and each contribution is scaled down with the rest refunded at claim."} Minimum contribution: ${l.quote ? "1 USDC" : "0.01 SOL"}.</p></div>`;
  }
  function stack(parts, total) { return `<div class="stack" role="img">${parts.filter(([, n]) => BigInt(n) > 0n).map(([label, n, color]) => `<i style="flex:${Number((BigInt(n) * 100000n) / (BigInt(total) || 1n))};background:${color}" title="${esc(label)}: ${pct(n, total)}"></i>`).join("")}</div>`; }
  function allocCard(r) {
    const l = r.l, supply = l.tPresale + l.tPool + l.tTeam + l.tProtocol, d = l.decimals, c = r.cluster;
    const terms = { 1: "Shared by contributors pro rata, at one price; claimed after Finalize.", 2: `With ${l.protocol ? pct(l.poolBps, 10000n) : "95%"} of what is used, into a new pool on ${esc(LV.VENUES[l.venue])} at the contributors' price.`,
      3: `Vests linearly over ${span(Number(l.vest))} from the pool's opening, to ${acct(l.team, c)}.`, 4: l.protocol ? `Handed at Finalize to the protocol's destination ${acct(l.protocol.destination, c)}.` : "" };
    return `<div class="card panel"><h3><span class="tag">tokens</span>The allocation table</h3>
      ${stack(l.table.map((e) => [KIND[e.kind][0], e.amount, KIND[e.kind][1]]), supply)}
      <div class="legend">${l.table.map((e) => `<span><i style="background:${KIND[e.kind][1]}"></i>${KIND[e.kind][0]} <b class="num">${pct(e.amount, supply)}</b></span>`).join("")}</div>
      <table class="t"><thead><tr><th>to</th><th>tokens</th><th>share</th><th class="hide-s">terms</th></tr></thead><tbody>${l.table.map((e) => `<tr><td><span class="sw" style="background:${KIND[e.kind][1]}"></span>${KIND[e.kind][0]}</td><td class="num">${fmt(e.amount, d, 2)}</td><td class="num">${pct(e.amount, supply)}</td><td class="hide-s"><small class="note">${terms[e.kind]}</small></td></tr>`).join("")}
        <tr class="sum"><td>Total</td><td class="num">${fmt(supply, d, 2)}</td><td class="num">100%</td><td class="hide-s"><small class="note">the whole supply, in the launch's vault since Announce</small></td></tr></tbody></table>
      <p class="note">Recorded at Announce and never changed. The program checked that the table adds up to the mint's whole supply, that the team gets at most a tenth, and that the pool's tokens are its share of the contributors' so that it opens at their price.</p></div>`;
  }
  function feeCard(r) {
    const l = r.l, s = LV.split(l), qd = l.quoteDecimals, q = qsym(l), fin = l.state === L.FINALIZED;
    const parts = [["Treasury", s.treasury, "var(--ink-2)"], ["$LEAN buyback", s.buyback, "var(--ink-3)"], ["Pool", s.pool, "var(--ok)"], ["Protocol", s.protocol, "var(--model)"]];
    return `<div class="card panel"><h3><span class="tag">fee</span>Where the raise goes at Finalize</h3>
      ${stack(parts, s.used)}
      <div class="lsplit">${parts.filter(([, n], i) => i < 3 || n > 0n).map(([label, n, color]) => `<div><i style="background:${color}"></i><span>${label}</span><b class="num">${fmt(n, qd)} ${q}</b><small>${pct(n, s.used)}</small></div>`).join("")}</div>
      <p class="note">${fin ? "As Finalize paid it" : `A preview at today's raise (${fmt(s.used, qd)} ${q} would be used)`}: exactly ⌊used / 20⌋ as the fee, ⌊fee / 2⌋ to the Lean Proofs treasury and the rest to a $LEAN buyback pot; ${l.protocol ? `${pct(l.poolBps, 10000n)} of what is used to the pool and the rest to the protocol` : "everything else to the pool"}. A raise above the hard cap is not used: it goes back to the contributors.</p></div>`;
  }
  function venueCard(r) {
    const l = r.l, c = r.cluster;
    const lp = l.lpMode ? `handed to the protocol's destination ${acct(l.protocol?.destination, c)}` : l.venue === LV.DAMM ? "locked for ever (the position cannot be withdrawn by anyone)" : "burned in Finalize (no one holds them)";
    return `<div class="card panel"><h3><span class="tag">venue</span>${esc(LV.VENUES[l.venue])}</h3><p class="note" style="font-size:14px;color:var(--ink-2)">${VENUE_NOTE[l.venue]}</p>
      <div class="facts"><div><span>Pool</span><b>${l.pool ? acct(l.pool, c) : "made at Finalize"}</b></div><div><span>LP</span><b>${lp}</b></div><div><span>Opening price</span><b>the contributors' price, to within rounding</b></div><div><span>Pool's tokens</span><b class="num">${fmt(l.tPool, l.decimals, 2)}</b></div></div>
      <p class="note">The venue's own program can be upgraded by its team: "burned" and "locked" mean this launch program never moves the LP, not that a venue's future code could not.</p></div>`;
  }
  function protoCard(r) {
    const l = r.l, p = l.protocol, c = r.cluster, chk = r.proto || {}, ok = chk.frozen && chk.hash === p.hash;
    return `<div class="card panel"><h3><span class="tag">handover</span>The protocol it pins</h3>
      <div class="msg ${ok ? "ok" : "bad"}">${chk.problem ? `This page could not read the protocol program: ${esc(chk.problem)}.` : ok ? "Read now: the program is frozen and its bytes hash to the pinned SHA-256. Finalize checks this again before anything moves." : `Read now: ${chk.frozen ? "" : `the program can still be upgraded${chk.authority ? ` (authority ${esc(short(chk.authority))})` : ""}; `}${chk.hash === p.hash ? "its bytes are the pinned ones." : "its bytes are not the pinned ones."} Finalize refuses unless the program is frozen and of exactly the pinned bytes; refunds then open at the deadline.`}</div>
      <div class="facts"><div><span>Program</span><b>${acct(p.program, c)}</b></div><div><span>Pinned SHA-256</span><b><code class="wrap">${esc(p.hash)}</code></b></div>
        <div><span>Destination</span><b>${acct(p.destination, c)}</b></div><div><span>Seed / bump</span><b><code>${esc(new TextDecoder().decode(p.seed) || "(none)")}</code> / ${p.destBump}</b></div>
        <div><span>Receives</span><b>${esc(protoWords(l, l.quoteDecimals, qsym(l)).join("; "))}</b></div></div>
      <p class="note">${l.mintMode ? "<b>This protocol receives the mint authority.</b> Whether it can mint, and how much, is its own property: read its row in the directory. " : "The mint authority was revoked before Announce: no one can make more of this token. "}What the protocol does with what it holds is not covered by the launch program's proofs. <a href="/p/${esc(p.program)}/${esc(c)}">Its row in the directory →</a></p></div>`;
  }
  function provenCard(r) {
    const c = r.cluster, f = r.facts || {}, v = r.verified || {}, n = Object.keys(v).length;
    return `<div class="card panel"><h3><span class="tag">proofs</span>What is proven</h3>
      <div class="kindband" style="border-left-color:var(--warn)"><div><b>Read by this page: ${factChip(f)} · ${n} slot${n === 1 ? "" : "s"} with a checker record it verified</b><p>The Fair Presale Standard's slots are stated in Lean over every successful run of the program's Lean source; the theorems for each instruction but Finalize are proven on Lean's three standard axioms, and Finalize's is in progress. Nothing is proven of the deployed bytes yet. A slot shows as checked only when this page has verified the checker's signed records for it (against the checker key in the market's config on chain), for this slot and for the build pinned in this site. ${dirLink(r.program, c, "The directory's row (its tier is the backend's) →")}</p></div></div>
      ${SLOTS.map(([id, title, text, thm]) => { const d = v[id]; return `<div class="prop"><span class="slot ${d ? esc(d.subject) : ""}">${id}</span><div><b>${esc(title)}</b><p>${esc(text)}</p>${thm ? `<div class="links"><code>${esc(thm)}</code><small class="note">LeanLaunch/Proofs/Slots.lean · statement in standard/FairPresale/Standard.lean</small></div>` : ""}</div>
        <div class="side2">${d ? `<span class="pill accepted">checked, signature verified</span><button class="linkbtn" data-record="${esc(d.record)}">signed record</button>` : id === "F2" ? (f.frozen && f.match ? `<span class="pill accepted">read: frozen, pinned build</span>` : `<span class="pill">${f.match === null ? "no build pinned" : "not met"}</span>`) : `<span class="pill">not checked yet</span>`}</div></div>`; }).join("")}
      <p class="note">Not proven: the compiled bytes against the source; the entrypoint's account walk (tested); Finalize's liveness beyond SOL refunds (F9).</p></div>`;
  }
  function chainCard(r) {
    const l = r.l, c = r.cluster, m = r.mint;
    return `<div class="card panel"><h3><span class="tag">on chain</span>Read by this page</h3><div class="facts">
      <div><span>Launch</span><b>${acct(r.address, c)}</b></div><div><span>Launch program</span><b>${acct(r.program, c)}</b></div><div><span>Launcher</span><b>${acct(l.launcher, c)}${l.launcher === me() ? ' <span class="chip">you</span>' : ""}</b></div>
      <div><span>Mint</span><b>${acct(l.mint, c)} <small class="note">${m.program === "2022" ? "Token-2022" : "SPL Token"}, ${l.decimals} decimals</small></b></div>
      <div><span>Mint authority</span><b class="${m.mintAuthority ? "warn" : "good"}">${m.mintAuthority ? `${m.mintAuthority === l.protocol?.destination ? "the protocol" : m.mintAuthority === r.auth ? "the launch (for the protocol)" : acct(m.mintAuthority, c)}` : "none: fixed supply"}</b></div>
      <div><span>Freeze authority</span><b class="${m.freezeAuthority ? "bad" : "good"}">${m.freezeAuthority ? acct(m.freezeAuthority, c) : "none"}</b></div>
      <div><span>Vault</span><b class="num">${fmt(r.vault.amount, l.decimals, 2)} ${acct(l.vault, c, "account")}</b></div>
      ${l.quoteVault ? `<div><span>USDC vault</span><b class="num">${fmt(r.quoteVault.amount, 6)} ${acct(l.quoteVault, c, "account")}</b></div>` : `<div><span>SOL held</span><b class="num">${fmt(r.lamports - l.base, 9)} SOL</b></div>`}
      <div><span>Authority</span><b>${acct(r.auth, c)} <small class="note">only the program signs for it</small></b></div>
      <div><span>Read</span><b>through ${esc(x.readNote(c))}: not from this site's backend</b></div></div></div>`;
  }
  // the connected wallet's part, and the actions open now
  function youCard(r) {
    const l = r.l, c = r.cluster, w = me(), p = LV.phase(l, r.now), q = qsym(l), qd = l.quoteDecimals;
    if (!w) return `<div class="card panel"><h3><span class="tag">you</span>Your part</h3><p class="note">Connect a wallet to contribute, or to see your contribution and claim.</p><button class="go" id="lConnect" type="button">Connect a wallet</button>${actions(r)}</div>`;
    const mine = r.receipts.reduce((n, x) => n + x.r.amount, 0n), sh = LV.shareOf(l, mine);
    const est = mine ? `<div class="facts"><div><span>You put in</span><b class="num">${fmt(mine, qd)} ${q}</b></div>
        ${p === "refund" || p === "reclaimed" ? `<div><span>Refund due</span><b class="num">${fmt(mine, qd)} ${q}</b></div>` : `<div><span>${l.state === L.FINALIZED ? "Your tokens" : "Your tokens if it closed now"}</span><b class="num">${fmt(sh.tokens, l.decimals, 2)} ${sym(r)}</b></div><div><span>Back to you (above the hard cap)</span><b class="num">${fmt(sh.back, qd)} ${q}</b></div>`}</div>` : `<p class="note">${p === "open" || p === "notice" ? "You have not contributed from this wallet." : "This wallet has no receipt in this launch."}</p>`;
    const form = p === "open" ? `<div class="field"><label for="lAmount">Contribute ${q}</label><div class="topup"><input id="lAmount" inputmode="decimal" placeholder="${l.quote ? "1.00" : "0.10"}" autocomplete="off"><button id="lMax" type="button">max</button></div></div><div id="lEst" class="lest"></div>
      <button class="go" id="lContribute" type="button">Contribute</button>
      <p class="note">What you put in stays in the launch until it ends: you claim tokens after Finalize (and the part above the hard cap back), or a full refund if the soft cap is missed or nobody finalizes by ${date(l.deadline)}. ${isTest(c) ? "Devnet: test funds." : "<b>Real funds.</b>"}</p>` : "";
    return `<div class="card panel"><h3><span class="tag">you</span>Your part</h3>${est}${form}${actions(r)}<div id="lMsg"></div></div>`;
  }
  function actions(r) {
    const l = r.l, w = me(), p = LV.phase(l, r.now), out = [];
    for (const x2 of r.receipts) {
      if (p === "claim") out.push(`<button class="go" data-claim="${esc(x2.address)}" type="button">Claim ${fmt(LV.shareOf(l, x2.r.amount).tokens, l.decimals, 2)} ${sym(r)}</button>`);
      if (LV.refundable(l, r.now)) out.push(`<button class="go" data-refund="${esc(x2.address)}" type="button">Refund ${fmt(x2.r.amount, l.quoteDecimals)} ${qsym(l)}</button>`);
    }
    if (p === "finalize") {
      const altOk = r.alt && !r.alt.error, amm = l.venue === LV.AMM, step = (n, title, done, body) => `<li class="${done ? "done" : ""}"><b>${n}. ${title}</b>${body}</li>`;
      out.push(`<h3 style="margin-top:6px"><span class="tag">anyone</span>Finalize</h3><p class="note">Finalize takes the 5% fee and puts the rest into a new pool on ${esc(LV.VENUES[l.venue])}. Anyone can send it${amm ? "" : "; the sender lends the venue's rent for the instruction and gets back what is not spent"}.</p>
        ${altOk ? "" : `<div class="msg warn">${esc(r.alt?.error || "The cluster's lookup table could not be read.")} Finalize is sent with it (a list of the builds' fixed addresses, frozen, so that the transaction fits). Anyone can make it: three transactions, about 0.003 SOL of rent that cannot be taken back.</div><button class="go ghost" id="lAlt" type="button">Make the lookup table</button>`}
        ${(r.short || []).map((x2) => `<div class="msg bad">Finalize would fail: ${esc(x2.what)} (${fmt(x2.amount, 9, 9)} SOL) goes to ${esc(short(x2.to))}, which holds nothing, and is below the ${fmt(M.rent(0), 9, 9)} SOL an empty account needs. Someone must first send that account at least ${fmt(M.rent(0) - x2.amount, 9, 9)} SOL.</div>`).join("")}
        <ol class="fsteps">${amm ? step(1, "Open the pool", r.prepDone, r.prepDone ? `<small>Opened: ${acct(r.prep.pool, r.cluster)} (empty until Finalize)</small>` : `<small>A fresh Lean AMM pool of 1% fee, its vaults and LP mint, made by your wallet (about 0.01 SOL of rent). Nobody can deposit before Finalize.</small><button class="go" id="lPrep" type="button"${altOk ? "" : " disabled"}>Open the pool</button>`) : ""}
          ${step(amm ? 2 : 1, "Finalize", false, `<button class="go" id="lFinalize" type="button"${altOk && (!amm || r.prepDone) ? "" : " disabled"}>Finalize</button>`)}</ol>`);
    }
    const due = l.state === L.FINALIZED && l.tTeam ? LV.vested(l, r.now).claimable : 0n;
    if (l.state === L.FINALIZED && l.tTeam) out.push(`<div class="vest"><span>Team vesting</span><div class="rbar mini"><i style="width:${Number(((l.teamClaimed + (due > 0n ? due : 0n)) * 1000n) / l.tTeam) / 10}%"></i></div><small>${fmt(l.teamClaimed, l.decimals, 2)} paid · ${fmt(due > 0n ? due : 0n, l.decimals, 2)} claimable now · fully vested ${date(l.opened + Number(l.vest))}</small></div>${due > 0n ? `<button class="go ghost" id="lTeam" type="button">Send the team's vested tokens</button>` : ""}`);
    if (w && w === l.launcher && l.state === L.ANNOUNCED && (r.now < l.start || LV.refundable(l, r.now))) out.push(`<button class="go ghost" id="lReclaim" type="button">Reclaim the supply (launcher)</button><p class="note">${r.now < l.start ? "Before the window opens: this cancels the launch." : "Refunds are open: the supply goes back to you; contributors take their refunds."}</p>`);
    return out.length ? `<div class="acts">${out.join("")}</div>` : "";
  }
  const covered = () => `<div class="card panel"><h3><span class="tag">limits</span>What is not covered</h3>${NOT_COVERED}<p class="note">Nothing here is advice. <a href="/#assumptions">What every proof on this site assumes</a>.</p></div>`;
  function renderLaunch(address, cluster) {
    const back = `<a class="back" href="/launch">← Launches</a>`;
    if (!cur || cur.address !== address) { $("launch").innerHTML = `${back}<div class="bhead"><h1 class="addr">${esc(address)}</h1></div><div class="empty-state"><span class="spin"></span>Reading the launch from the chain…</div>`; return; }
    if (cur.missing) { $("launch").innerHTML = `${back}<div class="bhead"><h1 class="addr">${esc(address)}</h1></div><div class="empty-state">This address is not a launch of a pinned launch program${cluster ? ` on ${esc(clusterName(cluster))}` : ""}.${cur.why && !/belongs to|no account|not an announced/.test(cur.why) ? ` (${esc(cur.why)})` : ""}</div>`; return; }
    const r = cur, l = r.l, c = r.cluster, p = LV.phase(l, r.now);
    $("launch").innerHTML = `${back}
      <div class="bhead"><h1>${tokName(r)}</h1>
        <div class="row">${phasePill(p)}${clusterChip(c)}<span class="chip">${esc(LV.VENUES[l.venue])}</span><span class="chip">${qsym(l)}</span>${l.protocol ? '<span class="chip">protocol handover</span>' : ""}${r.name ? '<span class="selfd"><i>name self-described</i></span>' : ""}</div>
        ${l.protocol ? protoBanner(l, l.quoteDecimals, qsym(l)) : ""}
        <div class="kindband" style="border-left-color:${isTest(c) ? "var(--warn)" : "var(--bad)"}"><div><b>${isTest(c) ? "Devnet: test tokens only." : "Mainnet: real funds."} ${r.facts?.frozen ? `The launch program is frozen${r.facts.match ? " and of the build pinned in this site" : r.facts.match === false ? ", <span class=\"bad\">and not the build pinned in this site</span>" : ", with no build pinned in this site"} (read now). It is under review.` : r.facts?.authority ? `The launch program can still be upgraded by ${esc(short(r.facts.authority))} (read now).` : "The launch program is under review."}${!isTest(c) && !(r.facts?.frozen && r.facts?.match) ? " This page sends nothing to it on mainnet." : ""}</b><p>Its rules are stated as the Fair Presale Standard and proven of its Lean source as listed below; its deployed bytes are tested, not proven. Nothing here is about the token's price. Check the mint address, not the name.</p></div></div></div>
      ${timeline(l, c)}
      <div class="bgrid" style="margin-top:22px"><div style="display:grid;gap:22px;min-width:0">
        ${raiseCard(r)}${allocCard(r)}${feeCard(r)}${venueCard(r)}${l.protocol ? protoCard(r) : ""}${provenCard(r)}${covered()}${chainCard(r)}</div>
        <aside class="side">${youCard(r)}</aside></div>`;
    wire(r);
  }
  // ---- sending: every transaction built by launchverify.js from a fresh direct read, shown in words first ----
  const shownOf = (l) => ({ mint: l.mint, quote: l.quote, venue: l.venue, start: l.start, end: l.end, soft: l.soft, hard: l.hard, tPresale: l.tPresale, tPool: l.tPool, team: l.team, protocol: l.protocol });
  function wire(r) {
    const l = r.l, c = r.cluster, w = me(), pin = pinOf(c), shown = shownOf(l), q = qsym(l), qd = l.quoteDecimals;
    const say = (cls, t) => { if ($("lMsg")) $("lMsg").innerHTML = t ? `<div class="msg ${cls}">${esc(t)}</div>` : ""; };
    const here = () => { const [v, a] = x.route(); return v === "launch" && String(a).startsWith(r.address); };
    const after = async () => { await x.sleep(2000); if (!here()) return; await loadLaunch(r.address, c); if (here()) renderLaunch(r.address, c); };
    const build = async (p) => { try { return await p; } catch (e) { say("bad", e.message); throw e; } };
    const facts = [["Launch", short(r.address)], ["Program", short(r.program)], ["Cluster", clusterName(c)]];
    if ($("lConnect")) $("lConnect").onclick = askWallet;
    const est = () => {
      const a = parse($("lAmount")?.value, qd), mine = r.receipts.reduce((n, x2) => n + x2.r.amount, 0n);
      if (!$("lEst")) return null;
      if (!a) { $("lEst").innerHTML = ""; return null; }
      const sh = LV.shareOf(l, mine + a, l.raised + a);
      $("lEst").innerHTML = `<div class="facts"><div><span>Your tokens if it closed then</span><b class="num">${fmt(sh.tokens, l.decimals, 2)} ${sym(r)}</b></div><div><span>Back to you</span><b class="num">${fmt(sh.back, qd)} ${q}</b></div><div><span>Price then</span><b class="num">${sig(price(sh.total, l.tPresale, l.decimals, qd))} ${q}</b></div></div>${a < LV.MIN[l.quote] ? `<div class="msg warn">At least ${l.quote ? "1 USDC" : "0.01 SOL"}.</div>` : ""}`;
      return { a, sh };
    };
    if ($("lAmount")) { $("lAmount").oninput = est; $("lMax").onclick = () => { const have = l.quote ? r.wallet?.usdc ?? 0n : (r.wallet?.lamports ?? 0n) - 20_000_000n; $("lAmount").value = fmt(have > 0n ? have : 0n, qd, qd).replace(/,/g, ""); est(); }; }
    if ($("lContribute")) $("lContribute").onclick = (e) => runButton(e.target, async () => {
      if (!w) return askWallet();
      const v = est(); if (!v) return say("bad", `Enter an amount of ${q}.`);
      say("", "");
      const existing = r.receipts[0]?.address || null, kp = existing ? null : Keypair.generate(), rc = existing || kp.publicKey.toBase58();
      const t = await build(LV.contributeTx({ read: read(c), pin, address: r.address, wallet: w, amount: v.a, receipt: existing ? null : rc, existing, shown }));
      if (!(await x.confirmTx(`Contribute ${fmt(v.a, qd)} ${q}`, [...facts, ["You send", `${fmt(v.a, qd)} ${q}`], ["Receipt", existing ? `your receipt ${short(existing)} (topped up)` : `a new account in your name (about ${fmt(M.rent(L.RECEIPT_SIZE), 9, 4)} SOL of rent, returned when you claim or are refunded)`],
        ["If it closed then", `${fmt(v.sh.tokens, l.decimals, 2)} ${sym(r)} for you, ${fmt(v.sh.back, qd)} ${q} back`],
        ...(l.protocol ? [["A protocol program", short(l.protocol.program)], ...protoWords(l, qd, q).map((w2) => ["It gets", w2])] : [])],
        `${l.protocol ? "This launch hands part of the raise and the supply to a protocol program; what that program does is its own code's, not covered by the launch program's proofs. " : ""}It cannot be withdrawn while the window is open. After it: tokens and any part above the hard cap at claim, or the whole amount back if the soft cap is missed or nobody finalizes by ${date(l.deadline)}.`))) return;
      if (kp) store.add(rKey(c, w), rc);
      await send(`Contribute ${fmt(v.a, qd)} ${q}`, t.ixs, kp ? [kp] : [], c, true);
      await after();
    });
    for (const b of document.querySelectorAll("[data-claim]")) b.onclick = (e) => runButton(e.target, async () => {
      const t = await build(LV.claimTx({ read: read(c), pin, address: r.address, wallet: w, receipt: b.dataset.claim, shown }));
      if (!(await x.confirmTx("Claim", [...facts, ["You receive", `${fmt(t.share.tokens, l.decimals, 2)} ${sym(r)}`], ["And back", `${fmt(t.share.back, qd)} ${q}`], ["Receipt", "closed; its rent returns to you"]]))) return;
      await send("Claim", t.ixs, [], c, true); await after();
    });
    for (const b of document.querySelectorAll("[data-refund]")) b.onclick = (e) => runButton(e.target, async () => {
      const t = await build(LV.refundTx({ read: read(c), pin, address: r.address, wallet: w, receipt: b.dataset.refund, shown }));
      if (!(await x.confirmTx("Refund", [...facts, ["You receive", `${fmt(t.amount, qd)} ${q}, all you put in`], ["Receipt", "closed; its rent returns to you"]]))) return;
      await send("Refund", t.ixs, [], c, true); await after();
    });
    if ($("lTeam")) $("lTeam").onclick = (e) => runButton(e.target, async () => {
      if (!w) return askWallet();
      const t = await build(LV.teamClaimTx({ read: read(c), pin, address: r.address, wallet: w, shown }));
      if (!(await x.confirmTx("Team claim", [...facts, ["Pays", `${fmt(t.due, l.decimals, 2)} ${sym(r)}`], ["To", `the team recipient ${short(l.team)}`]], "Anyone may send it: it pays only the team recipient fixed at Announce, only what has vested."))) return;
      await send("Team claim", t.ixs, [], c, true); await after();
    });
    if ($("lReclaim")) $("lReclaim").onclick = (e) => runButton(e.target, async () => {
      const t = await build(LV.reclaimTx({ read: read(c), pin, address: r.address, wallet: w, shown }));
      if (!(await x.confirmTx("Reclaim the supply", [...facts, ["You receive", `${fmt(r.vault.amount, l.decimals, 2)} ${sym(r)}, the whole vault`]], "The launch then takes nothing more; contributors, if any, take their refunds."))) return;
      await send("Reclaim", t.ixs, [], c, true); await after();
    });
    if ($("lAlt")) $("lAlt").onclick = (e) => runButton(e.target, async () => {
      if (!w) return askWallet();
      const slot = await x.slotOn(c), t = LV.altTxs({ pin, wallet: w, recentSlot: slot });
      if (!(await x.confirmTx("Make the lookup table", [["Cluster", clusterName(c)], ["Table", short(t.address)], ["Holds", "the builds' fixed addresses (token programs, venues, fee accounts)"], ["Transactions", "3: create, fill, freeze"]],
        "Frozen once made: no one, you included, can change or close it. It holds no funds; a Finalize names its accounts through it, and the launch program checks each of them."))) return;
      store.put(altKey(c), t.address);
      for (const [i, ixs] of t.txs.entries()) { if (i) await x.sleep(1500); await send(["Create the table", "Fill the table", "Freeze the table"][i], ixs, [], c, true); }
      await after();
    });
    if ($("lPrep")) $("lPrep").onclick = (e) => runButton(e.target, async () => {
      if (!w) return askWallet();
      const t = await build(LV.ammPrepareTx({ read: read(c), pin, address: r.address, wallet: w, shown }));
      if (!(await x.confirmTx("Step 1: open the pool", [...facts, ["Pool", short(t.pool)], ["LP mint", short(t.lpMint)], ["Fee tier", "1%"]], "Step 2, Finalize, then fills it. If you stop here, this page finds the pool again and offers step 2."))) return;
      store.put(prepKey(c, r.address), { pool: t.pool, lpMint: t.lpMint });
      await send("Open the pool", t.ixs, t.signers, c, true); await after();
    });
    if ($("lFinalize")) $("lFinalize").onclick = (e) => runButton(e.target, async () => {
      if (!w) return askWallet();
      const t = await build(LV.finalizeTx({ read: read(c), pin, address: r.address, wallet: w, alt: r.alt, prep: r.prep, shown }));
      const s = LV.split(t.read.l);
      if (!(await x.confirmTx("Finalize", [...facts, ["Fee", `${fmt(s.fee, qd)} ${q} (treasury ${fmt(s.treasury, qd)}, buyback ${fmt(s.buyback, qd)})`], ["To the pool", `${fmt(s.pool, qd)} ${q} and ${fmt(l.tPool, l.decimals, 2)} tokens`], ...(l.protocol ? [["To the protocol", `${fmt(s.protocol, qd)} ${q}`]] : [])]))) return;
      await send("Finalize", t.ixs, t.signers || [], c, true, r.alt); await after();
    });
  }

  // ------------------------------------------------------------------ announce a launch
  const STEPS = ["Token", "Allocation", "Currency", "Caps", "Venue", "Timing", "Protocol", "Review"];
  const W = { step: 0, mint: "", tok: null, teamPct: "0", team: "", handover: false, protoPct: "0", bps: "9000", quote: 0, soft: "", hard: "", venue: null, start: "", end: "", pp: "", pcheck: null, phash: "", seed: "", mintMode: 0, lpMode: 0, ack: false, cluster: null,
    tm: { mode: "new", program: "2022", name: "", symbol: "", uri: "", decimals: "6", supply: "1000000000", lock: true, made: null } };
  const localInput = (t) => new Date((t - new Date().getTimezoneOffset() * 60) * 1000).toISOString().slice(0, 16);
  const pctBps = (s) => { const v = parse(s, 2); return v == null ? null : v; }; // "2.5" → 250 (basis points)
  /** Everything the form holds, as the program will read it, and what is wrong with it, by step. */
  function plan() {
    if (W.quote === 1 && !LV.usdcOn(W.cluster)) W.quote = 0;
    const pin = pinOf(W.cluster), m = W.tok?.mint, supply = m?.supply ?? 0n, qd = W.quote ? 6 : 9, P = Array.from(STEPS, () => []);
    if (!m) P[0].push(W.tm.mode === "new" ? "Create the token (the button above), or choose one you already made." : "Name a token mint."); else P[0].push(...W.tok.problems); if (m && W.tok.unread && me()) P[0].push("Reading the token for this wallet…");
    const tb = pctBps(W.teamPct), pb = W.handover ? pctBps(W.protoPct) : 0n, bps = W.handover ? Number(pctBps(W.bps) ?? 0n) : 9500;
    if (tb == null || tb > 1000n) P[1].push("The team gets 0 to 10% of the supply.");
    if (W.handover && (pb == null || pb >= 9000n)) P[1].push("Give the protocol a share of the supply below 90%.");
    if (W.handover && !(bps > 0 && bps <= 9500)) P[1].push("The pool's share of the raise is between 0.01% and 95%.");
    const solved = m && tb != null && pb != null ? LV.solveTable(supply, (supply * tb) / 10000n, (supply * pb) / 10000n, bps) : null;
    if (m && !solved && !P[1].length) P[1].push("These shares leave nothing for contributors or the pool.");
    if (solved && solved.team > supply / 10n) P[1].push("The team's share comes to more than a tenth of the supply once rounded: lower it a little.");
    if (solved && solved.team > 0n && !M.isKey(W.team)) P[1].push("Name the team's recipient (a wallet).");
    if (solved && solved.presale < L.MIN_PRESALE) P[1].push(`Contributors must get at least ${L.MIN_PRESALE.toLocaleString("en-US")} base units of the token (the program's floor).`);
    if (solved && solved.pool < L.MIN_POOL) P[1].push(`The pool must get at least ${L.MIN_POOL.toLocaleString("en-US")} base units of the token (the program's floor).`);
    const soft = parse(W.soft, qd), hard = parse(W.hard, qd);
    if (!soft || !hard) P[3].push("Enter both caps."); else if (soft > hard) P[3].push("The soft cap is at most the hard cap.");
    if (!W.venue) P[4].push("Choose a venue.");
    if (W.venue === LV.DAMM && W.lpMode) P[4].push("Meteora DAMM v2 cannot hand the position to a protocol yet.");
    const start = W.start ? Math.floor(new Date(W.start).getTime() / 1000) : null, end = W.end ? Math.floor(new Date(W.end).getTime() / 1000) : null, now = nowOn(W.cluster);
    if (!start || !end) P[5].push("Choose when the window opens and closes.");
    else { if (start < now + pin.notice + 120) P[5].push(`The window opens at least ${span(pin.notice)} after Announce (plus a margin for the transaction).`); if (end <= start) P[5].push("The window closes after it opens.");
      if (start > now + Number(L.MAX_DELAY) - 300) P[5].push("The window must open within 30 days of Announce (with a few minutes' margin).");
      if (end - start > Number(L.MAX_LEN)) P[5].push("The window lasts at most 30 days."); }
    let protocol = null;
    if (W.handover) {
      const seed = new TextEncoder().encode(W.seed);
      if (seed.length > 32) P[6].push("The seed is at most 32 bytes.");
      if (!M.isKey(W.pp)) P[6].push("Name the protocol program.");
      else if (!W.pcheck) P[6].push("Reading the protocol program…");
      else if (W.pcheck.problem) P[6].push(`The protocol program: ${W.pcheck.problem}.`);
      else if (W.pcheck.size > L.MAX_PROTO) P[6].push(`The protocol program is ${W.pcheck.size.toLocaleString("en-US")} bytes: the launch program takes one of at most 1 MiB (1,048,576 bytes).`);
      else if (!W.pcheck.frozen) P[6].push("Announce checks the protocol program: it must be frozen (no upgrade authority) now.");
      else if (W.phash && W.phash.toLowerCase() !== W.pcheck.hash) P[6].push("The SHA-256 you expect is not the hash of the program's bytes on chain.");
      if (W.mintMode && m?.mintAuthority !== me()) P[6].push("To hand over the mint authority, this wallet must hold it now.");
      if (!P[6].length) { let bump = 255; try { bump = M.findProgramAddress([seed], W.pp)[1]; } catch {} protocol = { program: W.pp, hash: W.pcheck.hash, seed, destBump: bump, mintMode: W.mintMode, lpMode: W.lpMode, destination: LV.destination(seed, bump, W.pp) }; }
    }
    const table = solved ? [[LV.PRESALE, solved.presale], [LV.POOL, solved.pool], ...(solved.team ? [[LV.TEAM, solved.team]] : []), ...(solved.protocol ? [[LV.PROTOCOL, solved.protocol]] : [])] : [];
    if (!me()) P[7].push("Connect the wallet that holds the supply.");
    if (!pin.programs.some((p) => p.venue === W.venue) && W.venue) P[4].push("That venue's launch program is not deployed on this cluster.");
    // a SOL payment below the rent of an empty account into an empty account fails: the fee cuts and the protocol's share at the soft cap
    const warn = [], r0 = M.rent(0), at = (n) => `${fmt(n, 9, 9)} SOL`;
    if (W.quote === 0 && soft) {
      if (L.treasuryCut(soft) < r0) warn.push(`At the soft cap the treasury's cut is ${at(L.treasuryCut(soft))}, below the ${at(r0)} an empty account needs: Finalize fails if the treasury account holds nothing then.`);
      const pq = W.handover ? soft - L.fee(soft) - (soft * BigInt(bps)) / 10000n : 0n;
      if (W.handover && pq < r0) warn.push(`At the soft cap the protocol's share is ${at(pq)}, below the ${at(r0)} an empty account needs: Finalize fails unless its destination already holds SOL (someone can send it some first).`);
    }
    return { P, warn, supply, qd, solved, table, bps, soft, hard, start, end, protocol, m, team: solved?.team ? W.team : LV.NO_TEAM, burn: solved?.burn || 0n, ok: P.every((p) => !p.length) };
  }
  function renderNew(cluster) {
    if (!clusters().length) { $("launch").innerHTML = `<a class="back" href="/launch">← Launches</a><div class="bhead"><h1>Announce a launch</h1></div>${notDeployed()}`; return; }
    W.cluster = cluster || W.cluster || clusters()[0].cluster;
    if (!W.start) { const t = nowOn(W.cluster) + pinOf(W.cluster).notice + 3600; W.start = localInput(Math.ceil(t / 3600) * 3600); W.end = localInput(Math.ceil(t / 3600) * 3600 + 3 * 86400); }
    const pl = plan(), c = W.cluster;
    $("launch").innerHTML = `<a class="back" href="/launch">← Launches</a>
      <div class="bhead"><h1>Announce a launch</h1><div class="row">${clusterChip(c)}${clusters().filter((k) => k.cluster !== c).map((k) => `<a class="chip" style="text-decoration:none" href="/launch/new/${esc(k.cluster)}">switch to ${esc(clusterName(k.cluster))} →</a>`).join("")}</div></div>
      <div class="wiz"><ol class="steps wsteps" id="wSteps">${STEPS.map((s, i) => `<li class="${i === W.step ? "now" : pl.P[i].length ? "" : "done"}" data-step="${i}"><button type="button">${s}</button></li>`).join("")}</ol>
        <div class="card panel" id="wPanel">${stepHtml(pl)}
          <div class="msgs" id="wProblems">${problemsHtml(pl)}</div>
          <div class="frow wnav"><button class="go ghost" id="wBack" type="button"${W.step ? "" : " disabled"}>Back</button>${W.step < STEPS.length - 1 ? `<button class="go" id="wNext" type="button">Next: ${STEPS[W.step + 1]}</button>` : `<button class="go" id="wGo" type="button"${pl.ok && W.ack ? "" : " disabled"}>${pl.ok ? (W.ack ? "Announce: one transaction" : "Tick the box above") : "Fix what is listed"}</button>`}</div></div>
        <aside class="card panel wsum" id="wSum">${summaryHtml(pl)}</aside></div>`;
    wireNew();
  }
  const problemsHtml = (pl) => pl.P[W.step].map((t) => `<div class="msg ${/^Reading/.test(t) ? "" : "warn"}">${esc(t)}</div>`).join("") + ([3, 6, 7].includes(W.step) ? pl.warn.map((t) => `<div class="msg bad">${esc(t)}</div>`).join("") : "");
  const check = (ok, text) => `<div class="ck ${ok === true ? "good" : ok === false ? "bad" : "none"}"><i>${ok === true ? "✓" : ok === false ? "✗" : "·"}</i><span>${text}</span></div>`;
  function stepHtml(pl) {
    const t = W.tok, m = t?.mint, c = W.cluster, qn = W.quote ? "USDC" : "SOL", d = m?.decimals ?? 0, f = (n) => fmt(n, d, 2);
    const s = [
      () => `<h3><span class="tag">1 · token</span>The token</h3><div class="opts">${[["new", "Create a new token", "One transaction: a mint the launch program takes, its name and symbol, and the whole supply minted to this wallet."], ["old", "Use a token I made", "Name its mint. Its whole supply must be in this wallet's token account."]].map(([v, n, d2]) => `<button type="button" class="opt" data-tmode="${v}" aria-pressed="${W.tm.mode === v}"><b>${n}</b><span>${d2}</span></button>`).join("")}</div>
        ${W.tm.mode === "new" && !W.tm.made ? newTokenHtml() : `${W.tm.made && W.tm.made === W.mint ? `<div class="msg ok">Created: <code class="wrap">${esc(W.mint)}</code>. Announce moves its whole supply into the launch's vault, where only the program can move it.</div>` : `<p class="note">The mint of the token to launch. Its whole supply must be in this wallet's token account: Announce moves all of it into the launch's vault, where only the program can move it.</p>
        <div class="field"><label for="wMint">Mint address</label><input id="wMint" spellcheck="false" autocomplete="off" value="${esc(W.mint)}" placeholder="base58"></div>`}
        ${!m ? (W.mint && t?.problems ? `<div class="msg bad">${esc(t.problems.join("; "))}</div>` : "") : `<div class="cks">${check(true, `${m.program === "2022" ? "Token-2022" : "SPL Token"}, ${m.decimals} decimals${t.name?.name ? `, named “${esc(t.name.name)}”${t.name.symbol ? ` (${esc(t.name.symbol)})` : ""} by its maker${t.name.metaplex ? " (Metaplex metadata)" : ""}` : ""}`)}
          ${check(m.supply > 0n, `Supply ${f(m.supply)}`)}${check(!m.freezeAuthority ? true : m.freezeAuthority === me() ? null : false, m.freezeAuthority ? (m.freezeAuthority === me() ? "Freeze authority: yours. The Announce transaction revokes it first." : `Freeze authority ${esc(short(m.freezeAuthority))}: the program refuses a mint that can freeze accounts.`) : "No freeze authority")}
          ${check(!m.mintAuthority ? true : m.mintAuthority === me() ? null : false, m.mintAuthority ? (m.mintAuthority === me() ? `Mint authority: yours. The Announce transaction ${W.mintMode ? "moves it to the launch's authority, for the protocol" : "revokes it first: no one can ever make more"}.` : `Mint authority ${esc(short(m.mintAuthority))}: it must be revoked (or yours) first.`) : "No mint authority: the supply is fixed")}
          ${check(m.program !== "2022" || !m.extensions.some((e) => e !== "metadata pointer" && e !== "token metadata"), m.program === "2022" ? `Extensions: ${m.extensions.length ? esc(m.extensions.join(", ")) : "none"} (metadata pointer and token metadata only)` : "No extensions (SPL Token)")}
          ${check(me() ? t.held === m.supply : null, me() ? `This wallet holds ${f(t.held ?? 0n)} of it` : "Connect the wallet that holds the supply")}</div>`}`}`,
      () => `<h3><span class="tag">2 · supply</span>The allocation table</h3><p class="note">Who gets the supply (contributors at least 10<sup>6</sup> base units, the pool at least 10<sup>4</sup>). The pool's tokens follow from the contributors' so that the pool opens at the contributors' price; the table must add up to the whole supply exactly.</p>
        <div class="frow"><div class="field"><label for="wTeam">Team, % of supply (0 to 10)</label><input id="wTeam" inputmode="decimal" value="${esc(W.teamPct)}"></div>${pctBps(W.teamPct) ? `<div class="field"><label for="wTeamTo">Team recipient (vests over 182.5 days)</label><input id="wTeamTo" spellcheck="false" value="${esc(W.team)}" placeholder="a wallet"></div>` : `<p class="note" style="align-self:end">No team share: no one receives team tokens (Announce records the System program's address as the recipient).</p>`}</div>
        <label class="check"><input type="checkbox" id="wHand"${W.handover ? " checked" : ""}> <span>Hand part of the supply and of the raise to a protocol program (pinned by its id and the hash of its bytes; chosen in step 7)</span></label>
        ${W.handover ? `<div class="frow"><div class="field"><label for="wProto">Protocol, % of supply</label><input id="wProto" inputmode="decimal" value="${esc(W.protoPct)}"></div><div class="field"><label for="wBps">Pool's share of the raise, % (at most 95)</label><input id="wBps" inputmode="decimal" value="${esc(W.bps)}"></div></div><p class="note">Of what is used: 5% fee, ${esc(W.bps)}% to the pool, the rest (${(95 - Number(W.bps || 0)).toFixed(2)}%) to the protocol.</p>` : ""}
        ${pl.solved ? `${stack(pl.table.map(([k, n]) => [KIND[k][0], n, KIND[k][1]]), pl.supply)}<table class="t"><thead><tr><th>to</th><th>tokens</th><th>share</th></tr></thead><tbody>${pl.table.map(([k, n]) => `<tr><td><span class="sw" style="background:${KIND[k][1]}"></span>${KIND[k][0]}</td><td class="num">${f(n)}</td><td class="num">${pct(n, pl.supply)}</td></tr>`).join("")}
          <tr class="sum"><td>Total</td><td class="num">${f(pl.solved.supply)}</td><td class="num ${pl.table.reduce((a, [, n]) => a + n, 0n) === pl.solved.supply ? "good" : "bad"}">${pct(pl.table.reduce((a, [, n]) => a + n, 0n), pl.solved.supply)} ${pl.table.reduce((a, [, n]) => a + n, 0n) === pl.solved.supply ? "✓" : "✗"}</td></tr></tbody></table>
        ${pl.burn ? `<p class="note">This supply does not split exactly between contributors and the pool: the Announce transaction first burns ${pl.burn} base unit (${f(pl.burn)}) from your account, so that the table is the whole supply.</p>` : pl.solved.team > (pl.supply * (pctBps(W.teamPct) ?? 0n)) / 10000n ? `<p class="note">One base unit that the split cannot divide goes to the team: the program needs the table to add up exactly.</p>` : ""}` : m ? "" : `<p class="note">Choose the token first.</p>`}`,
      () => `<h3><span class="tag">3 · currency</span>What contributors pay in</h3><div class="opts">${[[0, "SOL", "Contributions are lamports in the launch account. A SOL refund always goes through (slot F8r)."], [1, "USDC", LV.usdcOn(c) ? "Contributions sit in a USDC account of the launch. USDC's issuer can freeze accounts: refunds and claims would then stop until it unfreezes them." : "Not on mainnet for now: the treasury that takes the fee has no USDC account it can spend, so the mainnet builds take SOL launches only."]].map(([v, n, d2]) => `<button type="button" class="opt" data-quote="${v}" aria-pressed="${W.quote === v}"${v === 1 && !LV.usdcOn(c) ? " disabled" : ""}><b>${n}</b><span>${d2}</span></button>`).join("")}</div>`,
      () => `<h3><span class="tag">4 · caps</span>Soft and hard caps (${qn})</h3><div class="frow"><div class="field"><label for="wSoft">Soft cap: below it, everyone is refunded</label><input id="wSoft" inputmode="decimal" value="${esc(W.soft)}" placeholder="${W.quote ? "10000" : "50"}"></div><div class="field"><label for="wHard">Hard cap: above it, contributions are scaled down</label><input id="wHard" inputmode="decimal" value="${esc(W.hard)}" placeholder="${W.quote ? "50000" : "250"}"></div></div>
        ${pl.solved && pl.soft && pl.hard ? `<div class="facts"><div><span>Price at the soft cap</span><b class="num">${sig(price(pl.soft, pl.solved.presale, d, pl.qd))} ${qn} a token</b></div><div><span>Price at the hard cap and above</span><b class="num">${sig(price(pl.hard, pl.solved.presale, d, pl.qd))} ${qn} a token</b></div><div><span>Fee at the hard cap</span><b class="num">${fmt(L.fee(pl.hard), pl.qd)} ${qn}</b></div></div>` : ""}
        <p class="note">Contributions are taken above the hard cap too: each is then used pro rata and the rest refunded at claim, so there is no race at the open. Minimum contribution: ${W.quote ? "1 USDC" : "0.01 SOL"}.</p>`,
      () => `<h3><span class="tag">5 · venue</span>Where the pool opens</h3><div class="opts">${[LV.AMM, LV.CPMM, LV.DAMM].map((v) => { const on = pinOf(c).programs.some((p) => p.venue === v); return `<button type="button" class="opt" data-venue="${v}" aria-pressed="${W.venue === v}"${on ? "" : " disabled"}><b>${LV.VENUES[v]}</b><span>${VENUE_NOTE[v]} ${v === LV.DAMM ? "The position is locked for ever in Finalize." : "The LP tokens are burned in Finalize."}${on ? "" : " Its launch program is not deployed on this cluster."}</span></button>`; }).join("")}</div>
        <p class="note">Each venue has its own build of the launch program. Raydium's and Meteora's programs can be upgraded by their teams; the Lean AMM copy the launch calls is frozen.</p>`,
      () => `<h3><span class="tag">6 · timing</span>The window</h3><div class="frow"><div class="field"><label for="wStart">Opens (your local time)</label><input id="wStart" type="datetime-local" value="${esc(W.start)}"></div><div class="field"><label for="wEnd">Closes</label><input id="wEnd" type="datetime-local" value="${esc(W.end)}"></div></div>
        ${pl.start && pl.end ? `<ol class="track">${[["Announce", nowOn(c)], ["Notice ends, window opens", pl.start], ["Window closes", pl.end], ["Finalize deadline", pl.end + pinOf(c).window]].map(([n, tt], i) => `<li class="${i ? "" : "done now"}"><b>${n}</b><span class="num">${date(tt)}</span></li>`).join("")}</ol>` : ""}
        <p class="note">The notice is at least <b>${span(pinOf(c).notice)}</b> on ${esc(clusterName(c))}: every term is public that long before anyone can contribute. The window opens within 30 days of Announce and lasts at most 30 days. After the window, anyone can finalize for ${span(pinOf(c).window)}; if nobody does, refunds open.</p>`,
      () => !W.handover ? `<h3><span class="tag">7 · protocol</span>No protocol handover</h3><p class="note">Nothing is handed to a program: the mint authority is revoked, the LP is ${W.venue === LV.DAMM ? "locked" : "burned"}, and the pool takes 95% of what is used. To pin a protocol, tick the box in the allocation step.</p>`
        : `<h3><span class="tag">7 · protocol</span>The protocol program</h3><p class="note">An executable program of the upgradeable loader, frozen, of at most 1 MiB, pinned by its id and the SHA-256 of its bytes. At Finalize the launch program checks on chain that it is frozen and still of exactly these bytes before handing anything over; otherwise Finalize fails and refunds open at the deadline.</p>
        <div class="field"><label for="wPp">Program id</label><input id="wPp" spellcheck="false" value="${esc(W.pp)}"></div><div id="wPcheck">${pcheckHtml()}</div>
        <div class="field"><label for="wHash">The SHA-256 you expect (optional: checked against the chain)</label><input id="wHash" spellcheck="false" value="${esc(W.phash)}" placeholder="hex, 64 characters"></div>
        <div class="field"><label for="wSeed">Destination seed (text, at most 32 bytes)</label><input id="wSeed" spellcheck="false" value="${esc(W.seed)}" placeholder="e.g. treasury"></div>
        ${pl.protocol ? `<div class="facts"><div><span>Destination</span><b><code class="wrap">${esc(pl.protocol.destination)}</code></b></div><div><span>Bump</span><b>${pl.protocol.destBump}</b></div></div>` : ""}
        <label class="check"><input type="checkbox" id="wMintMode"${W.mintMode ? " checked" : ""}> <span>Hand the mint authority to the protocol (it can then mint; whether and how much is its own property)</span></label>
        ${W.venue === LV.DAMM ? `<p class="note">On Meteora DAMM v2 the position is locked for ever: that build cannot hand it to a protocol.</p>` : `<label class="check"><input type="checkbox" id="wLpMode"${W.lpMode ? " checked" : ""}> <span>Hand the LP to the protocol instead of burning it</span></label>`}`,
      () => `<h3><span class="tag">8 · review</span>What will be on chain</h3>${reviewHtml(pl)}
        <label class="check"><input type="checkbox" id="wAck"${W.ack ? " checked" : ""}> <span>I understand that Announce moves the whole supply into the launch's vault and that none of these terms can be changed afterwards. I can take the supply back only before the window opens, or once refunds open.${isTest(c) ? "" : " This is mainnet."}</span></label>`,
    ];
    return s[W.step]();
  }
  /** The new token's form (step 1, "Create a new token"). */
  function newTokenHtml() {
    const tm = W.tm, d = Number(tm.decimals), sup = Number.isInteger(d) && d >= 0 && d <= 9 ? parse(tm.supply, d) : null;
    const P = LM.problems({ program: tm.program, name: tm.name, symbol: tm.symbol, uri: tm.uri, decimals: d, supply: sup ?? 0n });
    return `<h3 style="margin-top:14px;font-size:15px">Token program</h3><div class="opts">${[["2022", "Token-2022", "Name and symbol in the mint itself (the metadata extensions, the only ones the launch program takes)."], ["spl", "SPL Token", "The classic token program; name and symbol in a Metaplex metadata account (Metaplex takes its own small fee)."]].map(([v, n, d2]) => `<button type="button" class="opt" data-tprog="${v}" aria-pressed="${tm.program === v}"><b>${n}</b><span>${d2}</span></button>`).join("")}</div>
      <div class="frow"><div class="field"><label for="tName">Name (at most 32 bytes)</label><input id="tName" value="${esc(tm.name)}" placeholder="My Protocol"></div><div class="field"><label for="tSym">Symbol (at most 10)</label><input id="tSym" value="${esc(tm.symbol)}" placeholder="MYP"></div></div>
      <div class="field"><label for="tUri">Metadata URI (optional: a JSON with the image, as wallets read it)</label><input id="tUri" spellcheck="false" value="${esc(tm.uri)}" placeholder="https://… or ipfs://…"></div>
      <div class="frow"><div class="field"><label for="tDec">Decimals</label><input id="tDec" inputmode="numeric" value="${esc(tm.decimals)}"></div><div class="field"><label for="tSup">Supply, whole tokens (all of it is launched)</label><input id="tSup" inputmode="decimal" value="${esc(tm.supply)}"></div></div>
      <label class="check"><input type="checkbox" id="tLock"${tm.lock ? " checked" : ""}> <span>Lock the name, symbol and URI for ever (recommended: no one can change what the token says it is)</span></label>
      <div class="cks">${check(true, "No freeze authority: no one can freeze holders' accounts")}${check(true, "Mint authority: this wallet until Announce, which revokes it (or hands it to a pinned protocol): the supply is then fixed")}${check(true, `The whole supply, ${sup ? fmt(sup, d, 2) : "–"} tokens, minted to this wallet's account`)}</div>
      ${P.length ? P.map((t2) => `<div class="msg warn">${esc(t2)}</div>`).join("") : ""}
      <div class="frow"><button class="go" id="tGo" type="button"${P.length ? " disabled" : ""}>${me() ? "Create the token: one transaction" : "Connect a wallet to create it"}</button></div>`;
  }
  async function createTok() {
    const w = me(); if (!w) return askWallet();
    const tm = W.tm, d = Number(tm.decimals), c = W.cluster, kp = Keypair.generate(), mint = kp.publicKey.toBase58();
    let t;
    try { t = LM.createToken({ launcher: w, mint, program: tm.program, name: tm.name, symbol: tm.symbol, uri: tm.uri.trim(), decimals: d, supply: parse(tm.supply, d), lock: tm.lock }); }
    catch (e) { toast("The token", e.message, "bad"); return; }
    if (!(await x.confirmTx("Create the token", [["Cluster", clusterName(c)], ["Program", tm.program === "2022" ? "Token-2022" : "SPL Token"], ["Mint", short(mint)], ["Name", `${tm.name.trim()} (${tm.symbol.trim()})`],
      ["Supply", `${fmt(parse(tm.supply, d), d, 2)} tokens, ${d} decimals, to your account ${short(t.ata)}`], ["Freeze authority", "none"], ["Mint authority", "you, until Announce revokes it"], ["Name and symbol", tm.lock ? "locked for ever" : "changeable by you"],
      ["Rent", `about ${fmt(t.lamports, 9, 4)} SOL${tm.program === "spl" ? ", plus Metaplex's fee" : ""}`]], "Nothing is launched yet: Announce, at the end of this form, does that."))) return;
    await send("Create the token", t.ixs, [kp], c, true);
    W.mint = mint; tm.made = mint; W.tok = null;
    await readMint();
  }
  function pcheckHtml() {
    const k = W.pcheck;
    if (!M.isKey(W.pp)) return "";
    if (!k) return `<div class="msg"><span class="spin"></span>Reading the program from the chain…</div>`;
    if (k.problem) return `<div class="msg bad">${esc(k.problem)}</div>`;
    return `<div class="cks">${check(k.frozen ? true : null, k.frozen ? "Frozen: an executable program of the upgradeable loader, no upgrade authority" : `Upgradeable by ${esc(short(k.authority))}: Announce refuses it until it is frozen`)}
      ${check(W.phash ? W.phash.toLowerCase() === k.hash : true, `SHA-256 of its ${k.size.toLocaleString("en-US")} bytes on chain: <code class="wrap">${esc(k.hash)}</code>${W.phash ? (W.phash.toLowerCase() === k.hash ? " matches yours" : " is not the one you expect") : ""}`)}
      ${check(null, `What it does with what it receives is its own code's. ${dirLink(W.pp, W.cluster)}`)}</div>`;
  }
  function reviewHtml(pl) {
    const pin = pinOf(W.cluster), d = pl.m?.decimals ?? 0, qn = W.quote ? "USDC" : "SOL", p = pl.protocol, rows = [
      ["Currency", qn], ["Venue", W.venue ? LV.VENUES[W.venue] : "–"], ["Window opens", pl.start ? date(pl.start) : "–"], ["Window closes", pl.end ? date(pl.end) : "–"], ["Finalize deadline", pl.end ? date(pl.end + pin.window) : "–"],
      ["Soft cap", pl.soft ? `${fmt(pl.soft, pl.qd)} ${qn}` : "–"], ["Hard cap", pl.hard ? `${fmt(pl.hard, pl.qd)} ${qn}` : "–"], ["Pool's share of what is used", `${(pl.bps / 100).toFixed(2)}%`],
      ...pl.table.map(([k, n]) => [`Table: ${KIND[k][0].toLowerCase()}`, `${fmt(n, d, d)} (${n} base units)`]), ["Team recipient", pl.team === LV.NO_TEAM ? "none (no team share)" : short(pl.team)], ...(pl.burn ? [["Burned first", `${pl.burn} base unit, so that the table is the whole supply`]] : []), ["Team vesting", "182.5 days, linear, from the pool's opening"],
      ["Mint", W.mint ? short(W.mint) : "–"], ["Mint authority at Announce", W.mintMode ? "the launch's authority (for the protocol)" : "none"], ["Launcher", me() ? short(me()) : "–"],
      ["Protocol program", p ? short(p.program) : "none"], ...(p ? [["Its SHA-256", `${p.hash.slice(0, 16)}…`], ["Destination (derived on chain)", short(p.destination)], ["LP", p.lpMode ? "handed to the protocol" : W.venue === LV.DAMM ? "locked" : "burned"]] : [["LP", W.venue === LV.DAMM ? "locked for ever" : "burned"]])];
    return `<p class="note">Announce writes these into the launch account, once; anyone can read them there and no instruction changes them.</p><div class="facts disclose">${rows.map(([k, v]) => `<div><span>${esc(k)}</span><b>${esc(v)}</b></div>`).join("")}</div>
      <p class="note">The transaction: ${W.tok?.fixes?.length ? `${W.tok.fixes.map((f2) => f2.what).join(", ")}; ` : ""}create the launch account (${L.LAUNCH_SIZE} bytes, about ${fmt(M.rent(L.LAUNCH_SIZE), 9, 4)} SOL of rent) and the vault${W.quote ? " and the USDC vault" : ""}; then Announce, which moves the whole supply into the vault.</p>`;
  }
  function summaryHtml(pl) {
    const d = pl.m?.decimals ?? 0, qn = W.quote ? "USDC" : "SOL";
    return `<h3><span class="tag">disclosed</span>The launch so far</h3>${pl.solved ? stack(pl.table.map(([k, n]) => [KIND[k][0], n, KIND[k][1]]), pl.supply) : ""}
      <div class="facts"><div><span>Token</span><b>${W.mint ? `<code>${esc(short(W.mint))}</code>` : "–"}</b></div><div><span>Supply</span><b class="num">${pl.m ? fmt(pl.supply, d, 2) : "–"}</b></div>
      ${pl.table.map(([k, n]) => `<div><span>${KIND[k][0]}</span><b class="num">${pct(n, pl.supply)}</b></div>`).join("")}
      <div><span>Currency</span><b>${qn}</b></div><div><span>Caps</span><b class="num">${pl.soft && pl.hard ? `${fmt(pl.soft, pl.qd, 2)} – ${fmt(pl.hard, pl.qd, 2)} ${qn}` : "–"}</b></div><div><span>Venue</span><b>${W.venue ? LV.VENUES[W.venue] : "–"}</b></div>
      <div><span>Opens</span><b>${pl.start ? date(pl.start) : "–"}</b></div><div><span>Protocol</span><b>${W.handover ? (pl.protocol ? `<code>${esc(short(pl.protocol.program))}</code>` : "to choose") : "none"}</b></div><div><span>Fee</span><b>5% of what is used</b></div></div>
      <p class="note">${pl.P.filter((p) => !p.length).length} of ${STEPS.length} steps complete.</p>`;
  }
  function wireNew() {
    const rerender = () => renderNew(W.cluster);
    const soft = (id, k, delay = 0) => { const el = $(id); if (!el) return; el.oninput = () => { W[k] = el.value; clearTimeout(W.t); W.t = setTimeout(() => { const pos = el.selectionStart; rerender(); const n = $(id); if (n) { n.focus(); try { n.setSelectionRange(pos, pos); } catch {} } }, delay); }; };
    for (const li of document.querySelectorAll("#wSteps [data-step]")) li.onclick = () => { W.step = Number(li.dataset.step); rerender(); };
    if ($("wBack")) $("wBack").onclick = () => { W.step = Math.max(0, W.step - 1); rerender(); };
    if ($("wNext")) $("wNext").onclick = () => { W.step++; rerender(); scrollTo({ top: 0 }); };
    soft("wTeam", "teamPct", 250); soft("wTeamTo", "team", 400); soft("wProto", "protoPct", 250); soft("wBps", "bps", 250); soft("wSoft", "soft", 250); soft("wHard", "hard", 250); soft("wHash", "phash", 300); soft("wSeed", "seed", 300);
    for (const id of ["wStart", "wEnd"]) if ($(id)) $(id).onchange = () => { W[id === "wStart" ? "start" : "end"] = $(id).value; rerender(); };
    if ($("wMint")) $("wMint").oninput = () => { W.mint = $("wMint").value.trim(); clearTimeout(W.t); W.t = setTimeout(readMint, 350); };
    if ($("wPp")) $("wPp").oninput = () => { W.pp = $("wPp").value.trim(); W.pcheck = null; clearTimeout(W.t); W.t = setTimeout(readProto, 350); };
    if ($("wHand")) $("wHand").onchange = () => { W.handover = $("wHand").checked; if (!W.handover) { W.mintMode = 0; W.lpMode = 0; } rerender(); };
    if ($("wMintMode")) $("wMintMode").onchange = () => { W.mintMode = $("wMintMode").checked ? 1 : 0; readMint(); };
    if ($("wLpMode")) $("wLpMode").onchange = () => { W.lpMode = $("wLpMode").checked ? 1 : 0; rerender(); };
    if ($("wAck")) $("wAck").onchange = () => { W.ack = $("wAck").checked; rerender(); };
    for (const b of document.querySelectorAll("[data-quote]")) b.onclick = () => { W.quote = Number(b.dataset.quote); rerender(); };
    for (const b of document.querySelectorAll("[data-venue]")) b.onclick = () => { W.venue = Number(b.dataset.venue); if (W.venue === LV.DAMM) W.lpMode = 0; rerender(); };
    if ($("wGo")) $("wGo").onclick = (e) => runButton(e.target, announce);
    for (const b of document.querySelectorAll("[data-tmode]")) b.onclick = () => { W.tm.mode = b.dataset.tmode; W.tm.made = null; rerender(); };
    for (const b of document.querySelectorAll("[data-tprog]")) b.onclick = () => { W.tm.program = b.dataset.tprog; rerender(); };
    const tsoft = (id, k) => { const el = $(id); if (!el) return; el.oninput = () => { W.tm[k] = el.value; clearTimeout(W.t); W.t = setTimeout(() => { const pos = el.selectionStart; rerender(); const n = $(id); if (n) { n.focus(); try { n.setSelectionRange(pos, pos); } catch {} } }, 300); }; };
    tsoft("tName", "name"); tsoft("tSym", "symbol"); tsoft("tUri", "uri"); tsoft("tDec", "decimals"); tsoft("tSup", "supply");
    if ($("tLock")) $("tLock").onchange = () => { W.tm.lock = $("tLock").checked; rerender(); };
    if ($("tGo")) $("tGo").onclick = (e) => runButton(e.target, createTok);
  }
  async function readMint() {
    const seq = (W.seq = (W.seq || 0) + 1);
    if (!M.isKey(W.mint)) { W.tok = W.mint ? { problems: ["not an address"] } : null; return renderNew(W.cluster); }
    try { const t = await LV.readToken({ read: read(W.cluster), mint: W.mint, launcher: me(), mintMode: W.mintMode }); if (!t.name && t.mint?.program === "spl") t.name = LM.metaplexName((await read(W.cluster)([LM.metaplexAddress(W.mint)]).catch(() => []))[0], W.mint); if (seq === W.seq) { W.tok = t; W.tokFor = me(); } }
    catch (e) { if (seq === W.seq) W.tok = { problems: [e.message] }; }
    if (seq === W.seq && x.route()[0] === "launch") renderNew(W.cluster);
  }
  async function readProto() {
    const p = W.pp;
    if (!M.isKey(p)) return renderNew(W.cluster);
    renderNew(W.cluster);
    const k = await LV.checkProtocol({ read: read(W.cluster), program: p }).catch((e) => ({ problem: e.message }));
    if (W.pp !== p) return;
    W.pcheck = k;
    if (x.route()[0] === "launch") renderNew(W.cluster);
  }
  async function announce() {
    const w = me();
    if (!w) return askWallet();
    const pl = plan();
    if (!pl.ok) return;
    const kp = Keypair.generate(), c = W.cluster;
    let t;
    try {
      t = await LV.announceTx({ read: read(c), pin: pinOf(c), venue: W.venue, launcher: w, launch: kp.publicKey.toBase58(), mint: W.mint, now: nowOn(c),
        t: { quote: W.quote, start: pl.start, end: pl.end, soft: pl.soft, hard: pl.hard, bps: pl.bps, table: pl.table, team: pl.team, protocol: pl.protocol, burn: pl.burn } });
    } catch (e) { $("wProblems").innerHTML = `<div class="msg bad">${esc(e.message)}</div>`; return; }
    const d = pl.m.decimals;
    if (!(await x.confirmTx("Announce the launch", [["Cluster", clusterName(c)], ["Program", short(t.program)], ["Launch account", short(kp.publicKey.toBase58())], ["Moves", `${fmt(pl.supply, d, 2)} tokens, the whole supply, into the vault ${short(t.vault)}`],
      ...t.fixes.map((f) => ["Also", f.what]), ["Window", `${date(pl.start)} to ${date(pl.end)}`], ["Caps", `${fmt(pl.soft, pl.qd)} – ${fmt(pl.hard, pl.qd)} ${W.quote ? "USDC" : "SOL"}`]],
      "None of this can be changed after it is sent."))) return;
    await send("Announce", t.ixs, [kp], c, true);
    list = null;
    x.go(`/launch/${kp.publicKey.toBase58()}${clusters().length > 1 ? `/${c}` : ""}`);
  }

  // ------------------------------------------------------------------ the route
  function parseRoute(arg) {
    const [a = "", b = ""] = String(arg || "").split("/"), known = (k) => clusters().some((x2) => x2.cluster === k);
    if (!a) return { view: "list" };
    if (a === "new") return b && !known(b) ? { view: "bad" } : { view: "new", cluster: b || null };
    if (b && !known(b)) return { view: "bad" };
    return M.isKey(a) ? { view: "launch", address: a, cluster: b || null } : { view: "bad" };
  }
  async function show(arg, force = false) {
    if (!live) { $("launch").innerHTML = `<div class="empty-state"><span class="spin"></span>Reading the launch programs from the chain…</div>`; await checkLive(); if (x.route()[0] !== "launch") return; }
    if (!clusters().length && parseRoute(arg).view === "launch") { $("launch").innerHTML = `<a class="back" href="/launch">← Launches</a>${notDeployed()}`; return; }
    const r = parseRoute(arg), still = () => { const [v, a] = x.route(); return v === "launch" && (a || "") === (arg || ""); };
    if (r.view === "bad") { $("launch").innerHTML = `<a class="back" href="/launch">← Launches</a><div class="empty-state">That is not a launch's address${String(arg).includes("/") ? " on a cluster with a launch program" : ""}.</div>`; return; }
    if (r.view === "new") { if (force === true && $("wPanel")) return; if (force === "nav" || !$("wPanel")) renderNew(r.cluster); if (W.mint && (!W.tok || W.tokFor !== me())) readMint(); return; }
    if (r.view === "list") { if (!list) renderList(); if (!list || force) await loadList(); if (still()) renderList(); return; }
    if (force === true && (document.activeElement?.id === "lAmount" || $("lAmount")?.value || document.querySelector("dialog[open]"))) return;
    if (!cur || cur.address !== r.address) { cur = null; renderLaunch(r.address, r.cluster); }
    if (!cur || force || cur.who !== me()) { await loadLaunch(r.address, r.cluster); if (cur) cur.who = me(); }
    if (still()) renderLaunch(r.address, r.cluster);
  }
  const shown = (arg) => { const r = parseRoute(arg); return (r.view === "launch" ? (cur && !cur.missing && cur.address === r.address ? cur.cluster : r.cluster) : r.view === "new" ? W.cluster || r.cluster : null) || clusters().map((k) => k.cluster).join(" · ") || null; };
  return { show, shown, explainError: (n) => L.ERRORS[n] || null };
}
