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
  ["F7", "The LP as recorded", "The LP is locked for ever with its fee rights at the destination recorded at Announce (Raydium CPMM: Raydium's locking program and its fee key; Meteora DAMM v2: a permanently locked position and its NFT), or sent unlocked to it, or burned (Lean AMM), exactly as recorded.", "LeanLaunch.f7burn / f7lock"],
  ["F8", "What is owed is covered", "At every step the launch holds what it owes its receipts; receipts and counters move together; Finalize runs only on covering counters.", "LeanLaunch.f8a, f8b, f8f"],
  ["F8r", "A SOL refund always goes through", "A refundable SOL receipt can always be refunded in full.", "LeanLaunch.f8r"],
  ["F10", "The launcher's one power", "The launcher can only reclaim the supply, before the window opens or once refunds are open.", "LeanLaunch.f10"],
  ["F12", "The team's schedule", "The team receives at most ⌊team tokens · elapsed / 182.5 days⌋ from the pool's opening.", "LeanLaunch.f12"],
  ["H1", "Handover to the pinned program only", "What is handed over goes only to the destination of the protocol pinned at Announce, after Finalize finds that program frozen and of the pinned bytes.", "LeanLaunch.h1"],
  ["H2", "Nothing leaves before Finalize", "Before Finalize nothing leaves the vault or the purse but as the slots above say.", "LeanLaunch.h2"],
];
const NOT_COVERED = `<ul class="know">
  <li><b>Price.</b> What the token is worth before, at or after the pool opens. Nothing here is about price.</li>
  <li><b>The venues' own programs.</b> Raydium CPMM, Meteora DAMM v2 and the mainnet Lean AMM can be upgraded by their teams. "Burned" and "locked" mean the launch program never moves the LP; a venue's or Raydium's locking program's future code could treat it otherwise.</li>
  <li><b>The token programs.</b> Token-2022 can be upgraded by its maintainers; the proofs assume only the runtime's rule about calls.</li>
  <li><b>USDC's issuer.</b> Circle can freeze USDC accounts. If it freezes the launch's USDC vault or your account, refunds and claims of a USDC launch stop until it unfreezes them.</li>
  <li><b>Same-block bots.</b> Finalize is open to anyone on purpose. A bot can finalize and buy from the new pool in the same transaction.</li>
  <li><b>Metadata.</b> The token's name, symbol and image, and whoever can change them. This page shows a name only as its maker wrote it.</li>
  <li><b>A pinned protocol's own behaviour.</b> It is checked frozen and of the pinned bytes; what it then does with what it holds is its own property, proven in the directory or not at all.</li>
  <li><b>The compiled program.</b> The slots are stated and proven of the program's Lean source. Nothing is proven of its deployed bytes yet: they are tested.</li>
  <li><b>Front ends, wallets and keys</b>, this page included, and what contributors do with their tokens.</li></ul>`;
// the phases in plain words: what a visitor can do now
const PHASE = { notice: ["Starting soon", "warn"], open: ["Live", "good"], finalize: ["Ready to launch", "warn"], refund: ["Refunding", "bad"], claim: ["Launched", "good"], reclaimed: ["Cancelled", "none"] };
const KIND = { 1: ["Contributors", "var(--accent)"], 2: ["Pool", "var(--ok)"], 3: ["Team", "var(--warn)"], 4: ["Protocol", "var(--model)"] };
const VENUE_NOTE = { 1: "A frozen copy of the Lean AMM (build c4f6e7e8): a new pool with a 1% fee.", 2: "Raydium CPMM: a new pool of the fee tier the launch recorded.", 3: "Meteora DAMM v2: a new customizable pool over the whole price range, with the fees the launch recorded." };
// the venues for someone choosing one: what it is in a line, and why one would pick it
const VENUE_PICK = { 2: ["Raydium", "The most widely used pool on Solana, so wallets, Jupiter and charts pick it up. Choose its fee tier."],
  3: ["Meteora", "A Meteora DAMM v2 pool: set its fee yourself, with an anti-sniper fee at the start if you want."],
  1: ["Lean AMM", "A pool on the Lean AMM, whose own code is frozen too. 1% trading fee. Fewer apps list it."] };

export function launchPage(x) {
  const { $, esc, getJson, send, toast, askWallet, runButton, short, date, span } = x;
  const me = () => x.user()?.toBase58() ?? null;
  // where the launch pages live: under /launch on the proofs site, at the root of the launch app's own host
  // (launch.leanclient.app, `x.base` ""); the directory's pages are then on the proofs site (`x.proofs`)
  const B = x.base ?? "/launch", HOME = B || "/", PROOFS = x.proofs || "";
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
  const sym = (r) => (r.name?.symbol ? esc(r.name.symbol) : "tokens");
  const clusterChip = (c) => (isTest(c) ? `<span class="chip" title="Devnet: test tokens only">devnet · test tokens</span>` : `<span class="chip" style="background:var(--bad);color:#fff" title="Mainnet: real funds">mainnet · real funds</span>`);
  const phasePill = (p) => `<span class="lphase ${PHASE[p][1]}">${PHASE[p][0]}</span>`;
  /** A round badge with the token's first letters, coloured from its mint (no image is fetched). */
  const avatar = (name, mint, big = false) => { let h = 0; for (const ch of String(mint)) h = (h * 31 + ch.charCodeAt(0)) % 360;
    const s = String(name?.symbol || name?.name || "").replace(/[^\p{L}\p{N}]/gu, "").slice(0, 2).toUpperCase() || "?"; return `<span class="lav${big ? " big" : ""}" style="--h:${h}" aria-hidden="true">${esc(s)}</span>`; };
  const plainName = (r) => (r.name?.name ? esc(r.name.name) : `<span class="mono">${esc(short(r.l.mint))}</span>`);
  /** The launch program's state in words a visitor needs: frozen and the published build, or what is wrong. */
  const codeWord = (f) => (!f || f.problem ? ["·", "none", "Program not read yet"] : !f.frozen ? ["!", "bad", "The launch program can still be changed"] : f.match === false ? ["!", "bad", "The launch program is not the published build"]
    : f.match ? ["✓", "good", "Program frozen and matches the published code"] : ["✓", "good", "Program frozen"]);
  /** Who the LP's destination is, in words. */
  const whoOf = (l) => (l.lpToProtocol ? "the protocol program" : l.terms.lpDest === l.launcher ? "the creator" : `wallet ${short(l.terms.lpDest)}`);
  /** What happens to the LP, from the launch's recorded terms: a short label, a trust-strip item, a sentence. */
  const lpFate = (l) => {
    const t = l.terms, who = t.lpDest ? whoOf(l) : "";
    if (t.lpLock === 2) return { short: "LP burned", trust: ["✓", "good", "Pool LP burned at launch"], line: "the LP tokens are burned, so the liquidity cannot be pulled", bad: false };
    if (t.lpLock === 1) return { short: `LP unlocked, to ${who}`, trust: ["!", "bad", `${who[0].toUpperCase()}${who.slice(1)} can withdraw the pool's liquidity`], line: `the LP goes, unlocked, to ${who}, who can withdraw the liquidity at any time`, bad: true, who };
    return { short: "liquidity locked", trust: ["✓", "good", `Liquidity locked for ever; trading fees to ${who}`], line: `the liquidity is locked for ever, and its share of the trading fees goes to ${who} (who holds ${l.venue === LV.DAMM ? "the position's NFT" : "Raydium's fee key"})`, bad: false, who };
  };
  const lpWord = (l) => lpFate(l).short;
  const pctOf = (num, den) => `${(Number(num) / Number(den) * 100).toLocaleString("en-US", { maximumFractionDigits: 3 })}%`;
  /** The pool's trading fee in words: the Lean AMM's 1%; the CPMM tier read from the chain (`tier`); DAMM v2's terms. */
  const feeWords = (l, tier) => {
    const t = l.terms;
    if (l.venue === LV.AMM) return "1% trading fee";
    if (l.venue === LV.CPMM) return tier ? `${pctOf(tier.fee, 1_000_000)} trading fee (Raydium's tier ${tier.index})` : "Raydium's fee tier (not read yet)";
    const last = t.periods ? t.cliff - t.reduction * BigInt(t.periods) : t.cliff;
    return `${t.periods ? `${pctOf(t.cliff, 1e9)} at the opening, falling to ${pctOf(last, 1e9)} over ${span(t.periods * Number(t.period))}` : `${pctOf(t.cliff, 1e9)} trading fee`}${t.dynamicFee ? ", plus a dynamic fee when the price moves fast" : ""}${t.collect ? `; fees taken in ${qsym(l)} only` : ""}`;
  };
  /** How it works, for anyone: the four steps of every launch. */
  const days = (t) => { const n = Number(t); return n && n % 86400 === 0 ? `${n / 86400} day${n === 86400 ? "" : "s"}` : span(n); };
  const howHtml = (c) => `<ol class="lhow">
    <li><b>Announce</b><span>The creator locks the whole token supply in a vault and fixes every rule on chain. Nothing can change after that. The presale opens at least ${days(pinOf(c).notice)} later, so everyone can read the terms first.</span></li>
    <li><b>Contribute</b><span>Anyone sends ${pinOf(c).cluster === "mainnet-beta" ? "SOL" : "SOL or USDC"} while it is open. Everyone pays the same price in the end, so there is no rush to be first. If more than the maximum comes in, everyone's share is scaled down and the extra is sent back, unless the creator chose to stop at the maximum (first come, first served).</span></li>
    <li><b>Launch</b><span>When it closes, anyone can press Finalize. 95% of the money and a share of the tokens go into a new trading pool, and the LP is burned or locked so the liquidity cannot be pulled (a launch that hands it to a protocol says so in red). 5% is the fee: half to the Lean Proofs treasury, half buys back $LEAN.</span></li>
    <li><b>Claim, or get refunded</b><span>Contributors claim their tokens. If the minimum was not reached, or nobody finalized in time, everyone gets back 100% of what they put in.</span></li></ol>`;
  const notDeployed = () => `<div class="placeholder"><b>The launch program is not deployed yet.</b><span>${(live || []).some((k) => k.unread) ? "This page could not read the chain to see whether the launch programs pinned in its config are there; it tries again shortly." : "Its six builds (one per venue, for mainnet and devnet) are tested and their source-level proofs are in progress. This page found none of the program ids pinned in its config on chain (it reads them itself). When they are deployed, launches appear here, read from the chain."}</span><a class="go ghost" style="display:inline-grid;place-items:center;text-decoration:none;max-width:280px" href="${PROOFS}/">The directory</a></div>`;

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
  const dirLink = (program, c, text = "Its row in the directory →") => `<a href="${PROOFS}/p/${esc(program)}/${esc(c)}" title="The directory's listing comes from this site's backend; this page does not check it">${text}</a>`;
  /** What a protocol gets, in plain words. */
  const protoWords = (l, qd, q) => { const s2 = LV.split(l); return [`${l.state === L.FINALIZED ? "" : "at today's raise "}${fmt(s2.protocol, qd)} ${q} (${pct(10000n - 500n - l.poolBps, 10000n)} of what is used)`, l.tProtocol ? `${fmt(l.tProtocol, l.decimals, 2)} tokens (${pct(l.tProtocol, l.tPresale + l.tPool + l.tTeam + l.tProtocol)} of the supply)` : "",
    l.lpToProtocol ? (l.terms.lpLock === 1 ? "the LP: this program can withdraw the pool's liquidity" : "the LP's trading fees (the liquidity stays locked)") : "", l.mintMode ? "the mint authority: this program can mint more tokens" : ""].filter(Boolean); };
  /** A red banner when the LP goes unlocked to someone other than a pinned protocol (whose own banner says so). */
  const lpBanner = (l, small = false) => (l.terms.lpLock === 1 && !l.lpToProtocol ? `<div class="${small ? "lc-proto" : "msg bad lprotob"}"><b>⚠ The LP is not locked.</b> At launch it goes to ${esc(whoOf(l))}${small ? "" : ` (${esc(short(l.terms.lpDest))})`}, who can withdraw the pool's liquidity at any time.</div>` : "");
  const protoBanner = (l, qd, q) => `<div class="msg bad lprotob"><b>⚠ A protocol program receives part of this launch.</b> It is ${esc(short(l.protocol.program))}, pinned by the hash of its bytes. It gets ${esc(protoWords(l, qd, q).join("; "))}. What it then does is its own code's, not covered by the launch program's proofs.</div>`;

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
  const miniBar = (l) => { const top = l.raised > l.hard ? l.raised : l.hard; return `<div class="rbar mini"><i style="width:${Number((l.raised * 1000n) / (top || 1n)) / 10}%"></i><b style="left:${Number((l.soft * 1000n) / (top || 1n)) / 10}%" title="minimum"></b></div>`; };
  function card(r, c) {
    const l = r.l, p = LV.phase(l, nowOn(c)), q = qsym(l), qd = l.quoteDecimals, cw = codeWord(r.facts);
    const when = p === "notice" ? `Opens ${until(l.start, c)}` : p === "open" ? `Closes ${until(l.end, c)}` : p === "finalize" ? `Refunds open ${until(l.deadline, c)} if nobody launches it` : p === "claim" ? `Launched ${date(l.opened)}` : p === "refund" ? (l.raised < l.soft ? "Minimum not reached: refunds open" : "Not launched in time: refunds open") : "Cancelled by its creator";
    return `<a class="lcard card" href="${B}/${esc(r.address)}${clusters().length > 1 ? `/${esc(c)}` : ""}">
      <div class="lc-top">${avatar(r.name, l.mint)}<div class="lc-name">${plainName(r)}<small>${r.name?.symbol ? esc(r.name.symbol) : "no name"} · ${q}</small></div>${phasePill(p)}</div>
      <div class="lc-raise"><b class="num">${fmt(l.raised, qd, 2)} ${q}</b><small>raised · max ${fmt(l.hard, qd, 2)}</small></div>${miniBar(l)}
      <div class="lc-sub"><span class="${l.raised >= l.soft ? "good" : ""}">${l.raised >= l.soft ? "✓ Minimum reached" : `Minimum ${fmt(l.soft, qd, 2)} ${q}`}</span><span class="lc-when">${when}</span></div>
      ${l.terms.fill ? `<div class="lc-sub"><span>${LV.full(l) ? "Full" : "Stops at its maximum: first come, first served"}</span></div>` : ""}
      ${l.protocol ? `<div class="lc-proto"><b>⚠ A protocol program gets part of this launch:</b> ${esc(protoWords(l, qd, q).join("; "))}.</div>` : ""}${lpBanner(l, true)}
      <div class="lc-foot"><span>${esc(VENUE_PICK[l.venue]?.[0] || LV.VENUES[l.venue])}</span><span>${lpWord(l)}</span><span class="${cw[1]}">${cw[0]} ${cw[0] === "✓" ? "frozen code" : esc(cw[2].toLowerCase())}</span></div></a>`;
  }
  let net = null; // the cluster the list shows (mainnet first when it has the programs)
  function renderList() {
    if (!clusters().length) { $("launch").innerHTML = `${listHead()}${notDeployed()}`; return; }
    const cs = clusters().map((k) => k.cluster); if (!cs.includes(net)) net = cs[0];
    const groups = (list?.groups || []).filter((g) => g.cluster === net), all = groups.flatMap((g) => g.items.map((r) => ({ r, c: g.cluster, p: LV.phase(r.l, nowOn(g.cluster)) })));
    const sec = (title, ps, note) => { const xs = all.filter((e) => ps.includes(e.p)).sort((a, b) => (a.r.l.start - b.r.l.start) * (ps.includes("claim") ? -1 : 1)); return xs.length ? `<div class="sec"><h2>${title} <small>${xs.length}</small></h2>${note ? `<p class="lnote">${note}</p>` : ""}<div class="lgrid">${xs.map((e) => card(e.r, e.c)).join("")}</div></div>` : ""; };
    const unread = groups.flatMap((g) => g.unread || []), bad = unread.length ? `<div class="msg warn">${unread.length} account${unread.length === 1 ? "" : "s"} of the launch programs could not be read as a launch, and ${unread.length === 1 ? "is" : "are"} not listed (${esc(unread[0].error)}).</div>` : "";
    const none = bad + (live || []).filter((k) => !k.programs.length && !k.unread).map((k) => `<div class="msg">On ${esc(clusterName(k.cluster))} the launch programs are not deployed yet: nothing is listed or sent there.</div>`).join("");
    const errs = none + groups.filter((g) => g.error).map((g) => `<div class="msg warn">The ${esc(clusterName(g.cluster))} nodes did not answer the search for launches (${esc(g.error)}). A launch can still be opened by its address: <code>${esc(B)}/&lt;address&gt;</code>.</div>`).join("");
    const tabs = cs.length > 1 ? `<div class="nettabs" role="tablist">${cs.map((k) => `<button type="button" role="tab" data-net="${esc(k)}" aria-selected="${k === net}">${isTest(k) ? "Devnet <small>test tokens, no value</small>" : "Mainnet <small>real money</small>"}</button>`).join("")}</div>` : "";
    $("launch").innerHTML = `${listHead()}<div id="lbrowse" class="lbrowse"><h2>Presales</h2>${tabs}${findBox("lFind")}</div>${errs}
      ${!list ? `<div class="empty-state"><span class="spin"></span>Reading the launches from the chain…</div>` : !all.length ? `<div class="empty-state lempty"><b>No presale on ${esc(clusterName(net))} yet.</b><span>Be the first: it takes a few minutes.</span><a class="go" href="${B}/new/${esc(net)}">Launch your token</a></div>` : ""}
      ${sec("Live now", ["open"], "Open for contributions. Everyone ends up paying the same price.")}${sec("Starting soon", ["notice"], "The rules are fixed; contributions open at the time shown.")}
      ${sec("Ready to launch", ["finalize"], "The minimum was reached. Anyone can press Finalize to open the trading pool.")}${sec("Refunding", ["refund"], "Every contributor can take back 100% of what they put in.")}${sec("Launched", ["claim"], "Trading pool open; contributors claim their tokens.")}${sec("Cancelled", ["reclaimed"])}`;
    for (const b of document.querySelectorAll("[data-net]")) b.onclick = () => { net = b.dataset.net; renderList(); };
    wireFind("lFind");
  }
  const listHead = () => `<div class="lhero"><div class="lhero-t"><h1>Launch a token. Fairly.</h1>
      <p>A presale where everyone pays the same price, the rules cannot change once announced, and the money goes straight into a trading pool. If it does not reach its minimum, everyone gets their money back.</p>
      <div class="lhero-go"><a class="go" href="${B}/new${net ? `/${esc(net)}` : ""}">Launch your token</a><a class="go ghost" href="#lbrowse">Browse presales</a></div></div>
      <div class="card panel lhero-how"><h3>How it works</h3>${howHtml(net || clusters()[0]?.cluster || "mainnet-beta")}<p class="note">Every step is done by a frozen program, and its rules are written down in Lean and being proven (each launch lists what is proven so far). Nothing here says what a token is worth.</p></div></div>`;

  // ------------------------------------------------------------------ find a presale (by its address or its token's mint)
  /** The launch a pasted address names: a launch's own address, or the mint of a listed launch's token. */
  function findLaunch(text) {
    const a = String(text || "").trim();
    if (!M.isKey(a)) return { error: "That is not a Solana address. Paste the presale's address or its token's mint address." };
    for (const g of list?.groups || []) for (const r of g.items) if (r.address === a || String(r.l.mint) === a) return { href: `${B}/${r.address}${clusters().length > 1 ? `/${g.cluster}` : ""}` };
    return { href: `${B}/${a}` }; // not listed (yet): the launch page reads it and says what it is
  }
  const findBox = (id, label = "Check a presale") => `<form class="lfind" id="${id}"><input name="q" spellcheck="false" autocomplete="off" placeholder="Paste a presale or token address" aria-label="A presale's address or its token's mint address"><button class="go" type="submit">${esc(label)}</button><span class="lfind-msg" aria-live="polite"></span></form>`;
  const wireFind = (id) => { const f = $(id); if (!f) return; f.onsubmit = (e) => { e.preventDefault(); const r = findLaunch(f.q.value); if (r.error) f.querySelector(".lfind-msg").textContent = r.error; else x.go(r.href); }; };

  // ------------------------------------------------------------------ check: what this page reads for you
  async function renderCheck() {
    const cs = clusters().map((k) => k.cluster), progs = cs.flatMap((c) => pinOf(c).programs.map((p) => ({ c, p })));
    const row = ({ c, p }, f) => `<div class="lprog"><b>${esc(VENUE_PICK[p.venue]?.[0] || LV.VENUES[p.venue])}</b>${cs.length > 1 ? clusterChip(c) : ""}${acct(p.program, c)}${factChip(f)}${dirLink(p.program, c, "Proofs →")}</div>`;
    const draw = (fs) => { $("launch").innerHTML = `<a class="back" href="${HOME}">← Presales</a>
      <div class="bhead"><h1>Check a presale</h1><p class="lsub">Paste a presale's address, or its token's address. Its page shows what your browser read from the chain: no server in between.</p></div>
      ${findBox("cFind", "Check")}
      <div class="lcheck">
        <div class="card panel"><h3>What is checked on every presale</h3><ul class="know">
          <li><b>The code cannot change.</b> The launch program has no upgrade key, and its bytes are the published build (compared byte for byte).</li>
          <li><b>No new tokens, no freezing.</b> Nobody can freeze the token, the whole supply sits in a vault only the program can move, and nobody can mint more, unless the launch hands the mint authority to a pinned protocol program (its page says so in red).</li>
          <li><b>The rules are fixed.</b> Dates, minimum, maximum, the split between buyers, pool and team, the pool's fee and where its LP goes are written at Announce and never change.</li>
          <li><b>Your money back if it fails.</b> If the minimum is not reached, or nobody opens the pool in time, every buyer takes back 100% of what they put in.</li>
          <li><b>Where the liquidity goes.</b> Locked for ever (its trading fees to a named wallet or program), or burned. If a launch sends it unlocked, its page says so in red.</li>
          <li><b>A team share is capped and vested:</b> at most a tenth of the supply, paid out over six months from the pool's opening.</li></ul></div>
        <div class="card panel"><h3>The launch programs, read now</h3>${progs.map((e, i) => row(e, fs[i])).join("") || '<p class="note">No launch program is deployed here yet.</p>'}
          <p class="note">Each presale is run by one of these three programs (one per pool venue). "Frozen · pinned build" is read by your browser from two independent nodes that must agree.</p></div>
        <div class="card panel"><h3>What is not checked</h3>${covered()}</div>
      </div>`; wireFind("cFind"); };
    draw([]);
    const fs = await Promise.all(progs.map(({ c, p }) => factsOf(c, p.program)));
    if (x.route()[0] === "launch" && parseRoute(x.route()[1]).view === "check") draw(fs);
  }

  // ------------------------------------------------------------------ mine: the connected wallet's presales
  async function renderMine() {
    const w = me(), head = `<a class="back" href="${HOME}">← Presales</a><div class="bhead"><h1>My presales</h1><p class="lsub">Presales you bought into or launched, with what you can do now.</p></div>`;
    if (!w) { $("launch").innerHTML = `${head}<div class="empty-state lempty"><b>Connect your wallet</b><span>Your presales are read from the chain for the wallet you connect. Nothing is signed by connecting.</span><button class="go" id="mConnect" type="button">Connect a wallet</button></div>`; $("mConnect").onclick = askWallet; return; }
    if (!list) { $("launch").innerHTML = `${head}<div class="empty-state"><span class="spin"></span>Reading your presales from the chain…</div>`; await loadList(); }
    const mine = new Map(); // launch address → { amount, cluster }
    for (const k of clusters()) {
      let keys = store.get(rKey(k.cluster, w));
      for (const p of k.programs) keys = keys.concat(await scanOn(k.cluster, p.program, [{ dataSize: L.RECEIPT_SIZE }, { memcmp: { offset: 40, bytes: w } }]).catch(() => []));
      keys = [...new Set(keys)].filter(M.isKey);
      const accs = keys.length ? await read(k.cluster)(keys).catch(() => []) : [];
      accs.forEach((a, i) => { if (!a || !k.programs.some((p) => p.program === a.owner)) return; const rc = L.decodeReceipt(a.data, keys[i]); if (!rc || rc.contributor.toBase58() !== w) return;
        const id = rc.launch.toBase58(), m = mine.get(id) || { amount: 0n, cluster: k.cluster }; m.amount += rc.amount; mine.set(id, m); });
    }
    if (x.route()[0] !== "launch" || parseRoute(x.route()[1]).view !== "mine" || me() !== w) return;
    const all = (list?.groups || []).flatMap((g) => g.items.map((r) => ({ r, c: g.cluster })));
    const NEXT = { notice: "Opens soon: nothing to do yet.", open: "Open: you can add more until it closes.", finalize: "Minimum reached. Anyone can press Finalize to open the pool; then you claim your tokens.", claim: "Launched: claim your tokens.", refund: "Refunds are open: take your money back.", reclaimed: "Cancelled: take your money back." };
    const line = ({ r, c }, extra) => { const l = r.l, p = LV.phase(l, nowOn(c)); return `<a class="lmyrow card" href="${B}/${esc(r.address)}${clusters().length > 1 ? `/${esc(c)}` : ""}">${avatar(r.name, l.mint)}<div class="lc-name">${plainName(r)}<small>${esc(extra)}</small></div>${phasePill(p)}<span class="lmyrow-next ${p === "claim" || p === "refund" || p === "reclaimed" ? "act" : ""}">${esc(NEXT[p] || "")}</span></a>`; };
    const bought = all.filter((e) => mine.has(e.r.address)).map((e) => line(e, `You put in ${fmt(mine.get(e.r.address).amount, e.r.l.quoteDecimals)} ${qsym(e.r.l)}`));
    const made = all.filter((e) => String(e.r.l.launcher) === w).map((e) => line(e, `You launched it · ${fmt(e.r.l.raised, e.r.l.quoteDecimals, 2)} ${qsym(e.r.l)} raised`));
    $("launch").innerHTML = `${head}
      <div class="sec"><h2>Bought into <small>${bought.length}</small></h2>${bought.length ? `<div class="lmyrows">${bought.join("")}</div>` : `<div class="empty-state">No open contribution from this wallet. A contribution you claimed or refunded is settled and no longer listed. <a href="${HOME}#lbrowse">Browse presales →</a></div>`}</div>
      <div class="sec"><h2>Launched <small>${made.length}</small></h2>${made.length ? `<div class="lmyrows">${made.join("")}</div>` : `<div class="empty-state">You have not launched a token from this wallet. <a href="${B}/new">Launch one →</a></div>`}</div>`;
  }

  // ------------------------------------------------------------------ one launch
  let cur = null;
  const openDx = {}; // the detail sections the visitor opened, kept across re-renders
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
    // the pool's fee tier (CPMM, read from its config) and who holds the LP's fee rights once out
    if (r.l.venue === LV.CPMM && r.l.terms.config) { const [a] = await read(r.cluster)([r.l.terms.config]).catch(() => []); if (a && LV.cpmmConfigOk(a, LV.netOf(r.cluster))) r.tier = LV.cpmmTier(r.l.terms.config, a); }
    r.fee = await LV.feeRights({ read: read(r.cluster), pin: pinOf(r.cluster), r, wallet: me() }).catch(() => ({ kind: null }));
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
  /** The top of a launch: where it stands, the raise against its minimum and maximum, the price, the dates. */
  function heroCard(r) {
    const l = r.l, c = r.cluster, qd = l.quoteDecimals, q = qsym(l), p = LV.phase(l, r.now), top = l.raised > l.hard ? l.raised : l.hard, at = (v) => Number((BigInt(v) * 1000n) / (top || 1n)) / 10;
    const used = l.state === L.FINALIZED ? l.used : LV.split(l).used, pr = price(used, l.tPresale, l.decimals, qd), over = l.raised > l.hard;
    const st = { notice: ["Opens", until(l.start, c), date(l.start)], open: ["Closes", until(l.end, c), date(l.end)], finalize: ["Ready to launch. Refunds open", until(l.deadline, c), `${date(l.deadline)}, if nobody presses Finalize before`],
      claim: ["Launched", "Trading is open", `The pool opened ${date(l.opened)}. Contributors can claim their tokens.`], refund: ["Refunds are open", l.raised < l.soft ? "Minimum not reached" : "Not launched in time", "Everyone can take back 100% of what they put in."],
      reclaimed: ["Cancelled", "Supply taken back", "Its creator took the supply back before anyone could buy."] }[p];
    const end = l.state === L.FINALIZED ? ["Launched", l.opened] : p === "refund" || l.state === L.RECLAIMED ? ["Refunds open", l.raised < l.soft ? l.end : l.deadline] : ["Last day to launch", l.deadline];
    const pts = [["Announced", l.announced], ["Opens", l.start], ["Closes", l.end], end], now = nowOn(c), done = pts.filter(([, t]) => t <= now).length;
    return `<div class="card panel lhero2 ltime"><div class="lstatus ${PHASE[p][1]}"><span>${st[0]}</span><b class="num">${st[1]}</b><small>${st[2]}</small></div>
      <div class="lraised"><b class="num">${fmt(l.raised, qd)} ${q}</b><span>raised · ${l.raised >= l.soft ? '<span class="good">✓ minimum reached</span>' : `${pct(l.raised, l.soft)} of the ${fmt(l.soft, qd, 2)} ${q} minimum`}</span></div>
      <div class="rbar" role="img" aria-label="Raised ${fmt(l.raised, qd)} of a maximum of ${fmt(l.hard, qd)} ${q}"><i style="width:${Math.min(at(l.raised), at(l.hard))}%"></i>${over ? `<i class="over" style="left:${at(l.hard)}%;width:${at(l.raised) - at(l.hard)}%"></i>` : ""}${at(l.hard) - at(l.soft) < 22 ? `<b style="left:${at(l.soft)}%"></b><b class="hard" style="left:${at(l.hard)}%"><em>${l.soft === l.hard ? `min = max ${fmt(l.hard, qd, 2)}` : `min ${fmt(l.soft, qd, 2)} · max ${fmt(l.hard, qd, 2)}`}</em></b>` : `<b style="left:${at(l.soft)}%"><em>min ${fmt(l.soft, qd, 2)}</em></b><b class="hard" style="left:${at(l.hard)}%"><em>max ${fmt(l.hard, qd, 2)}</em></b>`}</div>
      <div class="lfacts">
        <div><span>${l.state === L.FINALIZED ? "Price paid" : "Price if it closed now"}</span><b class="num">${sig(pr)} ${q}</b><small>per ${sym(r)}, the same for everyone</small></div>
        <div><span>For contributors</span><b class="num">${fmt(l.tPresale, l.decimals, 2)}</b><small>${sym(r)}, shared by what each put in</small></div>
        <div><span>${over ? "Scaled to" : "Contributors"}</span><b class="num">${over ? pct(l.hard, l.raised) : Number(l.open).toLocaleString("en-US")}</b><small>${over ? "of each contribution is used; the rest is sent back" : "so far"}</small></div></div>
      <ol class="track">${pts.map(([name, t], i) => `<li class="${i < done ? "done" : ""} ${i === done - 1 ? "now" : ""}"><b>${name}</b><span class="num">${date(t)}</span></li>`).join("")}</ol></div>`;
  }
  /** What a visitor wants checked before sending money, each a fact this page read. */
  function trustHtml(r) {
    const l = r.l, m = r.mint, c = r.cluster, cw = codeWord(r.facts);
    const items = [cw, ["✓", "good", "Rules fixed on chain, unchangeable"],
      m.mintAuthority ? ["!", "bad", m.mintAuthority === l.protocol?.destination || m.mintAuthority === r.auth ? "A protocol program can mint more" : "Someone can still mint more"] : ["✓", "good", "No one can mint more"],
      m.freezeAuthority ? ["!", "bad", "Someone can freeze holders' tokens"] : ["✓", "good", "No one can freeze your tokens"],
      lpFate(l).trust,
      ["✓", "good", "100% refund if the minimum is missed"], ...(l.terms.fill ? [["·", "none", "Stops at its maximum: first come, first served"]] : [])];
    return `<div class="ltrust">${items.map(([i, k, t]) => `<span class="${k}"><i>${i}</i>${esc(t)}</span>`).join("")}</div>
      <p class="lnet">${isTest(c) ? "Devnet: test tokens only, worth nothing." : "<b>Mainnet: real funds.</b>"} The name is set by its creator: check the mint address, ${acct(l.mint, c)}.${!isTest(c) && !(r.facts?.frozen && r.facts?.match) ? ` <b class="bad">This page sends nothing to this launch program on mainnet: it is not frozen and of the build pinned in this site.</b>` : ""}</p>`;
  }
  /** This launch's rules as four steps, with its own numbers, and where it is now. */
  function howCard(r) {
    const l = r.l, qd = l.quoteDecimals, q = qsym(l), p = LV.phase(l, r.now), s2 = LV.split(l), used = l.state === L.FINALIZED ? l.used : s2.used, pr = price(used, l.tPresale, l.decimals, qd);
    const share = l.protocol ? pct(l.poolBps, 10000n) : "95%", supply = l.tPresale + l.tPool + l.tTeam + l.tProtocol;
    const steps = [
      ["Contribute", `${p === "notice" ? `From ${date(l.start)} to ${date(l.end)}` : `Until ${date(l.end)}`}, send at least ${l.quote ? "1 USDC" : "0.01 SOL"}. You can add more while it is open, but nothing can be taken out until it ends.${l.terms.fill ? ` It stops at ${fmt(l.hard, qd, 2)} ${q}: once full it closes early, and a contribution that would pass the maximum is taken only up to it.` : ""}`],
      ["Everyone pays the same price", `${fmt(l.tPresale, l.decimals, 2)} ${sym(r)} are shared in proportion to what each person put in. ${l.state === L.FINALIZED ? `Everyone paid ${sig(pr)} ${q} per token.` : `At today's total that is ${sig(pr)} ${q} per token.`} The price rises with each contribution up to the ${fmt(l.hard, qd, 2)} ${q} maximum${l.terms.fill ? "." : "; above it, everyone's share is scaled down and the extra is sent back."}`],
      ["Launch", `If at least ${fmt(l.soft, qd, 2)} ${q} comes in, anyone can press Finalize once it closes${l.terms.fill ? " (or as soon as it is full)" : ""}: ${share} of the money and ${fmt(l.tPool, l.decimals, 2)} ${sym(r)} open a ${esc(VENUE_PICK[l.venue]?.[0] || LV.VENUES[l.venue])} pool at that same price (${esc(feeWords(l, r.tier))}), and ${esc(lpFate(l).line)}. 5% is the fee.${l.tTeam ? ` The team's ${pct(l.tTeam, supply)} of the supply vests over ${span(Number(l.vest))} from then.` : " There is no team share."}${l.protocol ? " A protocol program gets the rest (see the red notice)." : ""}`],
      ["Or a full refund", `If less than ${fmt(l.soft, qd, 2)} ${q} comes in, or nobody presses Finalize by ${date(l.deadline)}, everyone gets back 100% of what they put in.`]];
    const now = { notice: 0, open: 0, finalize: 2, claim: 3, refund: 3, reclaimed: 3 }[p], skip = (i) => (p === "refund" || p === "reclaimed" ? i === 2 : p === "claim" ? i === 3 : false);
    return `<div class="card panel"><h3>How this presale works</h3><ol class="lhow mine">${steps.map(([t, d], i) => `<li class="${skip(i) ? "skip" : i < now || (p === "claim" && i === 2) ? "done" : i === now ? "now" : ""}"><b>${t}</b><span>${d}</span></li>`).join("")}</ol></div>`;
  }
  /** A folded section of the details. */
  const dx = (title, sub, body, open = false) => `<details class="ldx"${open ? " open" : ""}><summary><b>${title}</b><small>${sub}</small></summary><div class="ldx-b">${body}</div></details>`;
  function stack(parts, total) { return `<div class="stack" role="img">${parts.filter(([, n]) => BigInt(n) > 0n).map(([label, n, color]) => `<i style="flex:${Number((BigInt(n) * 100000n) / (BigInt(total) || 1n))};background:${color}" title="${esc(label)}: ${pct(n, total)}"></i>`).join("")}</div>`; }
  function allocCard(r) {
    const l = r.l, supply = l.tPresale + l.tPool + l.tTeam + l.tProtocol, d = l.decimals, c = r.cluster;
    const terms = { 1: "Shared by contributors pro rata, at one price; claimed after Finalize.", 2: `With ${l.protocol ? pct(l.poolBps, 10000n) : "95%"} of what is used, into a new pool on ${esc(LV.VENUES[l.venue])} at the contributors' price.`,
      3: `Vests linearly over ${span(Number(l.vest))} from the pool's opening, to ${acct(l.team, c)}.`, 4: l.protocol ? `Handed at Finalize to the protocol's destination ${acct(l.protocol.destination, c)}.` : "" };
    return `${stack(l.table.map((e) => [KIND[e.kind][0], e.amount, KIND[e.kind][1]]), supply)}
      <div class="legend">${l.table.map((e) => `<span><i style="background:${KIND[e.kind][1]}"></i>${KIND[e.kind][0]} <b class="num">${pct(e.amount, supply)}</b></span>`).join("")}</div>
      <table class="t"><thead><tr><th>to</th><th>tokens</th><th>share</th><th class="hide-s">terms</th></tr></thead><tbody>${l.table.map((e) => `<tr><td><span class="sw" style="background:${KIND[e.kind][1]}"></span>${KIND[e.kind][0]}</td><td class="num">${fmt(e.amount, d, 2)}</td><td class="num">${pct(e.amount, supply)}</td><td class="hide-s"><small class="note">${terms[e.kind]}</small></td></tr>`).join("")}
        <tr class="sum"><td>Total</td><td class="num">${fmt(supply, d, 2)}</td><td class="num">100%</td><td class="hide-s"><small class="note">the whole supply, in the launch's vault since Announce</small></td></tr></tbody></table>
      <p class="note">Recorded at Announce and never changed. The program checked that the table adds up to the mint's whole supply, that the team gets at most a tenth, and that the pool's tokens are its share of the contributors' so that it opens at their price.</p>`;
  }
  function feeCard(r) {
    const l = r.l, s = LV.split(l), qd = l.quoteDecimals, q = qsym(l), fin = l.state === L.FINALIZED;
    const parts = [["Treasury", s.treasury, "var(--ink-2)"], ["$LEAN buyback", s.buyback, "var(--ink-3)"], ["Pool", s.pool, "var(--ok)"], ["Protocol", s.protocol, "var(--model)"]];
    return `${stack(parts, s.used)}
      <div class="lsplit">${parts.filter(([, n], i) => i < 3 || n > 0n).map(([label, n, color]) => `<div><i style="background:${color}"></i><span>${label}</span><b class="num">${fmt(n, qd)} ${q}</b><small>${pct(n, s.used)}</small></div>`).join("")}</div>
      <p class="note">${fin ? "As Finalize paid it" : `A preview at today's raise (${fmt(s.used, qd)} ${q} would be used)`}: exactly ⌊used / 20⌋ as the fee, ⌊fee / 2⌋ to the Lean Proofs treasury and the rest to a $LEAN buyback pot; ${l.protocol ? `${pct(l.poolBps, 10000n)} of what is used to the pool and the rest to the protocol` : "everything else to the pool"}. A raise above the maximum is not used: it goes back to the contributors. The creator receives none of the raise.</p>`;
  }
  function venueCard(r) {
    const l = r.l, c = r.cluster, t = l.terms, f = lpFate(l);
    const lp = t.lpLock === 2 ? "burned in Finalize (no one holds it)" : t.lpLock === 1 ? `sent unlocked to ${acct(t.lpDest, c)}: it can withdraw the liquidity` : `locked for ever${l.venue === LV.CPMM ? " in Raydium's locking program" : " (a permanently locked position)"}; its fee rights to ${acct(t.lpDest, c)}`;
    return `<p class="note" style="font-size:14px;color:var(--ink-2)">${esc(VENUE_NOTE[l.venue])}</p>
      <div class="facts"><div><span>Pool</span><b>${l.pool ? acct(l.pool, c) : "made at Finalize"}</b></div><div><span>Trading fee</span><b>${esc(feeWords(l, r.tier))}</b></div><div><span>LP</span><b>${lp}</b></div>
        ${l.lpKey ? `<div><span>${l.venue === LV.DAMM ? "Position NFT" : t.lpLock === 0 ? "Fee key NFT" : "LP mint"}</span><b>${acct(l.lpKey, c)}</b></div>` : ""}
        ${l.venue === LV.CPMM && l.state === L.FINALIZED && !l.raw.lpDone ? `<div><span>LP</span><b class="warn">still with the launch: not yet locked or sent (anyone can do it below)</b></div>` : ""}
        <div><span>Opening price</span><b>the contributors' price, to within rounding</b></div><div><span>Pool's tokens</span><b class="num">${fmt(l.tPool, l.decimals, 2)}</b></div></div>
      ${f.bad ? `<div class="msg bad">${esc(f.line[0].toUpperCase() + f.line.slice(1))}.</div>` : ""}
      <p class="note">The venue's own program${l.venue === LV.CPMM ? " and Raydium's locking program" : ""} can be upgraded by their teams: "burned" and "locked" mean this launch program never moves the LP, not that a venue's future code could not.</p>`;
  }
  function protoCard(r) {
    const l = r.l, p = l.protocol, c = r.cluster, chk = r.proto || {}, ok = chk.frozen && chk.hash === p.hash;
    return `<div class="msg ${ok ? "ok" : "bad"}">${chk.problem ? `This page could not read the protocol program: ${esc(chk.problem)}.` : ok ? "Read now: the program is frozen and its bytes hash to the pinned SHA-256. Finalize checks this again before anything moves." : `Read now: ${chk.frozen ? "" : `the program can still be upgraded${chk.authority ? ` (authority ${esc(short(chk.authority))})` : ""}; `}${chk.hash === p.hash ? "its bytes are the pinned ones." : "its bytes are not the pinned ones."} Finalize refuses unless the program is frozen and of exactly the pinned bytes; refunds then open at the deadline.`}</div>
      <div class="facts"><div><span>Program</span><b>${acct(p.program, c)}</b></div><div><span>Pinned SHA-256</span><b><code class="wrap">${esc(p.hash)}</code></b></div>
        <div><span>Destination</span><b>${acct(p.destination, c)}</b></div><div><span>Seed / bump</span><b><code>${esc(new TextDecoder().decode(p.seed) || "(none)")}</code> / ${p.destBump}</b></div>
        <div><span>Receives</span><b>${esc(protoWords(l, l.quoteDecimals, qsym(l)).join("; "))}</b></div></div>
      <p class="note">${l.mintMode ? "<b>This protocol receives the mint authority.</b> Whether it can mint, and how much, is its own property: read its row in the directory. " : "The mint authority was revoked before Announce: no one can make more of this token. "}What the protocol does with what it holds is not covered by the launch program's proofs. <a href="/p/${esc(p.program)}/${esc(c)}">Its row in the directory →</a></p>`;
  }
  function provenCard(r) {
    const c = r.cluster, f = r.facts || {}, v = r.verified || {}, n = Object.keys(v).length;
    return `<div class="kindband" style="border-left-color:var(--warn)"><div><b>Read by this page: ${factChip(f)} · ${n} slot${n === 1 ? "" : "s"} with a checker record it verified</b><p>The Fair Presale Standard's slots are stated in Lean over every successful run of the program's Lean source; the theorems for each instruction but Finalize are proven on Lean's three standard axioms, and Finalize's is in progress. Nothing is proven of the deployed bytes yet. A slot shows as checked only when this page has verified the checker's signed records for it (against the checker key in the market's config on chain), for this slot and for the build pinned in this site. ${dirLink(r.program, c, "The directory's row (its tier is the backend's) →")}</p></div></div>
      ${SLOTS.map(([id, title, text, thm]) => { const d = v[id]; return `<div class="prop"><span class="slot ${d ? esc(d.subject) : ""}">${id}</span><div><b>${esc(title)}</b><p>${esc(text)}</p>${thm ? `<div class="links"><code>${esc(thm)}</code><small class="note">LeanLaunch/Proofs/Slots.lean · statement in standard/FairPresale/Standard.lean</small></div>` : ""}</div>
        <div class="side2">${d ? `<span class="pill accepted">checked, signature verified</span><button class="linkbtn" data-record="${esc(d.record)}">signed record</button>` : id === "F2" ? (f.frozen && f.match ? `<span class="pill accepted">read: frozen, pinned build</span>` : `<span class="pill">${f.match === null ? "no build pinned" : "not met"}</span>`) : `<span class="pill">not checked yet</span>`}</div></div>`; }).join("")}
      <p class="note">Not proven: the compiled bytes against the source; the entrypoint's account walk (tested); Finalize's liveness beyond SOL refunds (F9).</p>`;
  }
  function chainCard(r) {
    const l = r.l, c = r.cluster, m = r.mint;
    return `<div class="facts">
      <div><span>Launch</span><b>${acct(r.address, c)}</b></div><div><span>Launch program</span><b>${acct(r.program, c)}</b></div><div><span>Launcher</span><b>${acct(l.launcher, c)}${l.launcher === me() ? ' <span class="chip">you</span>' : ""}</b></div>
      <div><span>Mint</span><b>${acct(l.mint, c)} <small class="note">${m.program === "2022" ? "Token-2022" : "SPL Token"}, ${l.decimals} decimals</small></b></div>
      <div><span>Mint authority</span><b class="${m.mintAuthority ? "warn" : "good"}">${m.mintAuthority ? `${m.mintAuthority === l.protocol?.destination ? "the protocol" : m.mintAuthority === r.auth ? "the launch (for the protocol)" : acct(m.mintAuthority, c)}` : "none: fixed supply"}</b></div>
      <div><span>Freeze authority</span><b class="${m.freezeAuthority ? "bad" : "good"}">${m.freezeAuthority ? acct(m.freezeAuthority, c) : "none"}</b></div>
      <div><span>Vault</span><b class="num">${fmt(r.vault.amount, l.decimals, 2)} ${acct(l.vault, c, "account")}</b></div>
      ${l.quoteVault ? `<div><span>USDC vault</span><b class="num">${fmt(r.quoteVault.amount, 6)} ${acct(l.quoteVault, c, "account")}</b></div>` : `<div><span>SOL held</span><b class="num">${fmt(r.lamports - l.base, 9)} SOL</b></div>`}
      <div><span>Authority</span><b>${acct(r.auth, c)} <small class="note">only the program signs for it</small></b></div>
      <div><span>Read</span><b>through ${esc(x.readNote(c))}: not from this site's backend</b></div></div>`;
  }
  // the connected wallet's part, and the actions open now
  function youCard(r) {
    const l = r.l, c = r.cluster, w = me(), p = LV.phase(l, r.now), q = qsym(l), qd = l.quoteDecimals;
    const head = { notice: "Opens soon", open: "Join this presale", finalize: "Ready to launch", claim: "Your tokens", refund: "Your refund", reclaimed: "Cancelled" }[p];
    const promise = `<ul class="lpromise"><li>Locked until the presale ends, ${date(l.end)}${l.terms.fill ? ", or until it is full" : ""}.</li><li>100% back if less than ${fmt(l.soft, qd, 2)} ${q} comes in.</li><li>${l.terms.fill ? `It stops at ${fmt(l.hard, qd, 2)} ${q}: only what fits under the maximum is taken.` : `Above the ${fmt(l.hard, qd, 2)} ${q} maximum, the extra comes back to you.`}</li><li>${isTest(c) ? "Devnet: test funds." : "<b>Real funds.</b>"}</li></ul>`;
    if (!w) return `<div class="card panel you"><h3>${head}</h3><p class="note">${p === "open" ? "Connect a wallet to contribute." : p === "notice" ? `Contributions open ${until(l.start, c)}. Connect a wallet to be ready.` : "Connect a wallet to see your contribution, and claim or refund it."}</p><button class="go" id="lConnect" type="button">Connect a wallet</button>${p === "open" || p === "notice" ? promise : ""}${actions(r)}</div>`;
    const mine = r.receipts.reduce((n, x) => n + x.r.amount, 0n), sh = LV.shareOf(l, mine);
    const est = mine ? `<div class="facts lmine"><div><span>You put in</span><b class="num">${fmt(mine, qd)} ${q}</b></div>
        ${p === "refund" || p === "reclaimed" ? `<div><span>Refund due</span><b class="num">${fmt(mine, qd)} ${q}</b></div>` : `<div><span>${l.state === L.FINALIZED ? "Your tokens" : p === "finalize" ? "Your tokens at launch" : "Your tokens if it closed now"}</span><b class="num">${fmt(sh.tokens, l.decimals, 2)} ${sym(r)}</b></div>${l.terms.fill ? "" : `<div><span>Back to you (above the max)</span><b class="num">${fmt(sh.back, qd)} ${q}</b></div>`}`}</div>` : `<p class="note">${p === "open" ? "" : p === "notice" ? `Contributions open ${until(l.start, c)}.` : "This wallet did not contribute to this launch."}</p>`;
    const quick = l.quote ? ["10", "50", "100", "500"] : ["0.1", "0.5", "1", "5"];
    const form = p === "open" ? `<div class="field"><label for="lAmount">${mine ? "Add more" : "Amount"}</label><div class="lamt"><input id="lAmount" inputmode="decimal" placeholder="0.00" autocomplete="off"><span>${q}</span></div></div>
      <div class="lquick">${quick.map((v) => `<button type="button" data-amt="${v}">${v}</button>`).join("")}<button id="lMax" type="button">Max</button></div>
      <div id="lEst" class="lest"></div>
      <button class="go" id="lContribute" type="button">Contribute</button>${promise}` : "";
    return `<div class="card panel you"><h3>${head}</h3>${est}${form}${actions(r)}<div id="lMsg"></div></div>`;
  }
  function actions(r) {
    const l = r.l, w = me(), p = LV.phase(l, r.now), out = [], c = r.cluster;
    for (const x2 of r.receipts) {
      if (p === "claim") out.push(`<button class="go" data-claim="${esc(x2.address)}" type="button">Claim ${fmt(LV.shareOf(l, x2.r.amount).tokens, l.decimals, 2)} ${sym(r)}</button>`);
      if (LV.refundable(l, r.now)) out.push(`<button class="go" data-refund="${esc(x2.address)}" type="button">Refund ${fmt(x2.r.amount, l.quoteDecimals)} ${qsym(l)}</button>`);
    }
    if (p === "finalize") {
      const altOk = r.alt && !r.alt.error, amm = l.venue === LV.AMM, step = (n, title, done, body) => `<li class="${done ? "done" : ""}"><b>${n}. ${title}</b>${body}</li>`;
      out.push(`<p class="note">The minimum was reached. Finalize takes the 5% fee, puts the rest into a new ${esc(VENUE_PICK[l.venue]?.[0] || LV.VENUES[l.venue])} pool and opens trading. <b>Anyone can press it</b>, you included${amm ? "" : ": the sender lends the pool's rent for a moment and gets back what is not spent"}. If nobody does by ${date(l.deadline)}, refunds open instead.</p>
        ${altOk ? "" : `<div class="msg warn">${esc(r.alt?.error || "The cluster's lookup table could not be read.")} Finalize is sent with it (a list of the builds' fixed addresses, frozen, so that the transaction fits). Anyone can make it: three transactions, about 0.003 SOL of rent that cannot be taken back.</div><button class="go ghost" id="lAlt" type="button">Make the lookup table</button>`}
        ${(r.short || []).map((x2) => `<div class="msg bad">Finalize would fail: ${esc(x2.what)} (${fmt(x2.amount, 9, 9)} SOL) goes to ${esc(short(x2.to))}, which holds nothing, and is below the ${fmt(M.rent(0), 9, 9)} SOL an empty account needs. Someone must first send that account at least ${fmt(M.rent(0) - x2.amount, 9, 9)} SOL.</div>`).join("")}
        <ol class="fsteps">${amm ? step(1, "Open the pool", r.prepDone, r.prepDone ? `<small>Opened: ${acct(r.prep.pool, r.cluster)} (empty until Finalize)</small>` : `<small>A fresh Lean AMM pool of 1% fee, its vaults and LP mint, made by your wallet (about 0.01 SOL of rent). Nobody can deposit before Finalize.</small><button class="go" id="lPrep" type="button"${altOk ? "" : " disabled"}>Open the pool</button>`) : ""}
          ${step(amm ? 2 : 1, "Finalize", false, `<button class="go" id="lFinalize" type="button"${altOk && (!amm || r.prepDone) ? "" : " disabled"}>Finalize</button>`)}</ol>`);
    }
    if (l.venue === LV.CPMM && l.state === L.FINALIZED && !l.raw.lpDone) out.push(`<div class="msg warn">The pool is open, but its LP still waits with the launch: it has to be ${l.terms.lpLock === 0 ? "locked" : "sent to its destination"}, as recorded. Anyone can do it (about 0.03 SOL of rent).</div><button class="go" id="lLock" type="button">${l.terms.lpLock === 0 ? "Lock the LP" : "Send the LP"}</button>`);
    if (r.fee?.kind === "feeKey" || r.fee?.kind === "position") out.push(r.fee.held ? `<h3 style="margin-top:6px">Trading fees</h3><p class="note">This wallet holds the launch's ${r.fee.kind === "feeKey" ? "fee key" : "position NFT"}: it collects the ${r.fee.kind === "feeKey" ? "locked LP's share of the pool's fees" : "position's fees"}.</p><button class="go" id="lFees" type="button">Claim trading fees</button>`
      : `<p class="note">Trading fees go to whoever holds this launch's ${r.fee.kind === "feeKey" ? "fee key" : "position NFT"} (${acct(r.fee.mint, c, "its mint")}): at launch, ${esc(whoOf(l))}.</p>`);
    const due = l.state === L.FINALIZED && l.tTeam ? LV.vested(l, r.now).claimable : 0n;
    if (l.state === L.FINALIZED && l.tTeam) out.push(`<div class="vest"><span>Team vesting</span><div class="rbar mini"><i style="width:${Number(((l.teamClaimed + (due > 0n ? due : 0n)) * 1000n) / l.tTeam) / 10}%"></i></div><small>${fmt(l.teamClaimed, l.decimals, 2)} paid · ${fmt(due > 0n ? due : 0n, l.decimals, 2)} claimable now · fully vested ${date(l.opened + Number(l.vest))}</small></div>${due > 0n ? `<button class="go ghost" id="lTeam" type="button">Send the team's vested tokens</button>` : ""}`);
    if (w && w === l.launcher && l.state === L.ANNOUNCED && (r.now < l.start || LV.refundable(l, r.now))) out.push(`<button class="go ghost" id="lReclaim" type="button">Reclaim the supply (launcher)</button><p class="note">${r.now < l.start ? "Before the window opens: this cancels the launch." : "Refunds are open: the supply goes back to you; contributors take their refunds."}</p>`);
    return out.length ? `<div class="acts">${out.join("")}</div>` : "";
  }
  const covered = () => `${NOT_COVERED}<p class="note">Nothing here is advice. <a href="${PROOFS}/#assumptions">What every proof on this site assumes</a>.</p>`;
  function renderLaunch(address, cluster) {
    const back = `<a class="back" href="${HOME}">← Launches</a>`;
    if (!cur || cur.address !== address) { $("launch").innerHTML = `${back}<div class="bhead"><h1 class="addr">${esc(address)}</h1></div><div class="empty-state"><span class="spin"></span>Reading the launch from the chain…</div>`; return; }
    if (cur.missing) { $("launch").innerHTML = `${back}<div class="bhead"><h1 class="addr">${esc(address)}</h1></div><div class="empty-state">This address is not a launch of a pinned launch program${cluster ? ` on ${esc(clusterName(cluster))}` : ""}.${cur.why && !/belongs to|no account|not an announced/.test(cur.why) ? ` (${esc(cur.why)})` : ""}</div>`; return; }
    const r = cur, l = r.l, c = r.cluster, p = LV.phase(l, r.now), qd = l.quoteDecimals, q = qsym(l), supply = l.tPresale + l.tPool + l.tTeam + l.tProtocol, nv = Object.keys(r.verified || {}).length;
    $("launch").innerHTML = `${back}
      <div class="bhead lhead">${avatar(r.name, l.mint, true)}<div><h1>${plainName(r)}${r.name?.symbol ? ` <small>${esc(r.name.symbol)}</small>` : ""}</h1>
        <div class="row">${phasePill(p)}${clusterChip(c)}<span class="chip">${esc(VENUE_PICK[l.venue]?.[0] || LV.VENUES[l.venue])}</span><span class="chip">${q}</span>${l.protocol ? '<span class="chip">protocol handover</span>' : ""}</div></div></div>
      ${l.protocol ? protoBanner(l, qd, q) : ""}${lpBanner(l)}
      <div class="bgrid"><div class="lcol">
        ${heroCard(r)}${trustHtml(r)}${howCard(r)}
        <h2 class="ldh">The details</h2>
        <div class="ldxs">
        ${dx("Who gets the tokens", l.table.map((e) => `${KIND[e.kind][0]} ${pct(e.amount, supply)}`).join(" · "), allocCard(r))}
        ${dx("Where the money goes", l.protocol ? `5% fee · ${pct(l.poolBps, 10000n)} to the pool · the rest to the protocol` : "5% fee · 95% into the pool · none to the creator", feeCard(r))}
        ${dx("The trading pool", `${esc(LV.VENUES[l.venue])} · ${esc(feeWords(l, r.tier))} · ${esc(lpWord(l))}`, venueCard(r))}
        ${l.protocol ? dx("The protocol program it pins", "Read this before contributing", protoCard(r), true) : ""}
        ${dx("What is proven", `${codeWord(r.facts)[2]} · ${nv} of ${SLOTS.length} rules with a checked proof record`, provenCard(r))}
        ${dx("Risks: what this does not cover", "Price, the venues' own code, bots, metadata and more", covered())}
        ${dx("On-chain accounts", "Every address, read straight from the chain", chainCard(r))}</div></div>
        <aside class="side">${youCard(r)}</aside></div>`;
    for (const d of document.querySelectorAll("#launch details.ldx")) d.ontoggle = () => { openDx[d.querySelector("summary b").textContent] = d.open; };
    for (const d of document.querySelectorAll("#launch details.ldx")) if (openDx[d.querySelector("summary b").textContent]) d.open = true;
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
      const got = LV.takes(l, a), sh = LV.shareOf(l, mine + got, l.raised + got);
      $("lEst").innerHTML = `<div class="lget"><span>${mine ? "In all you would get about" : "You would get about"}</span><b class="num">${fmt(sh.tokens, l.decimals, 2)} ${sym(r)}</b><small>if it closed at that total (price ${sig(price(sh.total, l.tPresale, l.decimals, qd))} ${q}). More contributions mean fewer tokens per ${q}.${sh.back ? ` ${fmt(sh.back, qd)} ${q} would come back to you.` : ""}</small></div>${got < a ? `<div class="msg warn">Only ${fmt(got, qd)} ${q} fits under the maximum: that much is taken, the rest stays in your wallet.</div>` : ""}${a < LV.MIN[l.quote] ? `<div class="msg warn">At least ${l.quote ? "1 USDC" : "0.01 SOL"}.</div>` : ""}`;
      return { a, sh, got };
    };
    for (const b of document.querySelectorAll("[data-amt]")) b.onclick = () => { $("lAmount").value = b.dataset.amt; est(); };
    if ($("lAmount")) { $("lAmount").oninput = est; $("lMax").onclick = () => { const have = l.quote ? r.wallet?.usdc ?? 0n : (r.wallet?.lamports ?? 0n) - 20_000_000n; $("lAmount").value = fmt(have > 0n ? have : 0n, qd, qd).replace(/,/g, ""); est(); }; }
    if ($("lContribute")) $("lContribute").onclick = (e) => runButton(e.target, async () => {
      if (!w) return askWallet();
      const v = est(); if (!v) return say("bad", `Enter an amount of ${q}.`);
      say("", "");
      const existing = r.receipts[0]?.address || null, kp = existing ? null : Keypair.generate(), rc = existing || kp.publicKey.toBase58();
      const t = await build(LV.contributeTx({ read: read(c), pin, address: r.address, wallet: w, amount: v.a, receipt: existing ? null : rc, existing, shown }));
      if (!(await x.confirmTx(`Contribute ${fmt(v.a, qd)} ${q}`, [...facts, ["You send", v.got < v.a ? `${fmt(v.got, qd)} ${q}: only that fits under the maximum (you asked for ${fmt(v.a, qd)})` : `${fmt(v.a, qd)} ${q}`], ["Receipt", existing ? `your receipt ${short(existing)} (topped up)` : `a new account in your name (about ${fmt(M.rent(L.RECEIPT_SIZE), 9, 4)} SOL of rent, returned when you claim or are refunded)`],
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
      if (!(await x.confirmTx("Finalize", [...facts, ["Fee", `${fmt(s.fee, qd)} ${q} (treasury ${fmt(s.treasury, qd)}, buyback ${fmt(s.buyback, qd)})`], ["To the pool", `${fmt(s.pool, qd)} ${q} and ${fmt(l.tPool, l.decimals, 2)} tokens`], ["Trading fee", feeWords(l, r.tier)], ["The LP", lpFate(l).line], ...(l.protocol ? [["To the protocol", `${fmt(s.protocol, qd)} ${q}`]] : [])]))) return;
      await send("Finalize", t.ixs, t.signers || [], c, true, r.alt);
      // CPMM with a protocol: LockLp did not fit Finalize's transaction, and goes right after it
      if (t.later) { await x.sleep(1500); await send(l.terms.lpLock === 0 ? "Lock the LP" : "Send the LP", t.later.ixs, t.later.signers, c, true, r.alt); }
      await after();
    });
    if ($("lLock")) $("lLock").onclick = (e) => runButton(e.target, async () => {
      if (!w) return askWallet();
      const t = await build(LV.lockLpTx({ read: read(c), pin, address: r.address, wallet: w, shown }));
      if (!(await x.confirmTx(l.terms.lpLock === 0 ? "Lock the LP" : "Send the LP", [...facts, ["The LP", lpFate(l).line], ["To", l.terms.lpDest ? short(l.terms.lpDest) : "–"], ["You pay", "the new accounts' rent (about 0.03 SOL)"]],
        "It does only what the launch recorded at Announce, and only once."))) return;
      await send(l.terms.lpLock === 0 ? "Lock the LP" : "Send the LP", t.ixs, t.signers, c, true, r.alt); await after();
    });
    if ($("lFees")) $("lFees").onclick = (e) => runButton(e.target, async () => {
      if (!w) return askWallet();
      const t = await build(LV.feesTx({ read: read(c), pin, address: r.address, wallet: w }));
      if (!(await x.confirmTx("Claim trading fees", [...facts, ["From", t.kind === "feeKey" ? "Raydium's locking program (your fee key)" : "the Meteora position (your NFT)"], ["To", "your own token accounts of the two mints (made if missing)"]],
        "The liquidity itself does not move."))) return;
      await send("Claim trading fees", t.ixs, [], c, true); await after();
    });
  }

  // ------------------------------------------------------------------ announce a launch
  const STEPS = ["Token", "Presale", "Pool & team", "Launch"];
  // plan() checks eight things (token, allocation, currency, caps, venue, timing, protocol, review): the step each is shown on
  const GROUP = [0, 2, 1, 1, 2, 1, 2, 3];
  const W = { step: 0, mint: "", tok: null, teamPct: "0", team: "", handover: false, protoPct: "0", bps: "9000", quote: 0, soft: "", hard: "", venue: null, start: "", end: "", len: 3 * 86400, openPick: "earliest", lenPick: "3", pAdv: false, tmAdv: false, pp: "", pcheck: null, phash: "", seed: "", mintMode: 0, ack: false, cluster: null,
    // the pool and LP terms: stop at the maximum; the LP locked (0), unlocked (1) or burned (2) and to whom; the fee
    fill: 0, lp: null, lpTo: "me", lpOther: "", tier: null, tiers: null, dfee: "1", anti: false, aStart: "25", aMin: "10", dyn: false, qOnly: true,
    tm: { mode: "new", program: "2022", name: "", symbol: "", uri: "", decimals: "6", supply: "1000000000", lock: true, made: null } };
  const localInput = (t) => new Date((t - new Date().getTimezoneOffset() * 60) * 1000).toISOString().slice(0, 16);
  const pctBps = (s) => { const v = parse(s, 2); return v == null ? null : v; }; // "2.5" → 250 (basis points)
  /** Everything the form holds, as the program will read it, and what is wrong with it, by step. */
  function plan() {
    if (W.quote === 1 && !LV.usdcOn(W.cluster)) W.quote = 0;
    const pin = pinOf(W.cluster), m = W.tok?.mint, supply = m?.supply ?? 0n, qd = W.quote ? 6 : 9, P = Array.from({ length: 8 }, () => []);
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
    if (!soft || !hard) P[3].push("Enter the minimum and the maximum."); else if (soft > hard) P[3].push("The minimum must not be more than the maximum.");
    if (!W.venue) P[4].push("Choose where it trades.");
    const start = W.start ? Math.floor(new Date(W.start).getTime() / 1000) : null, end = W.end ? Math.floor(new Date(W.end).getTime() / 1000) : null, now = nowOn(W.cluster);
    if (!start || !end) P[5].push("Choose when the presale opens and closes.");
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
      if (!P[6].length) { let bump = 255; try { bump = M.findProgramAddress([seed], W.pp)[1]; } catch {} protocol = { program: W.pp, hash: W.pcheck.hash, seed, destBump: bump, mintMode: W.mintMode, destination: LV.destination(seed, bump, W.pp) }; }
    }
    const table = solved ? [[LV.PRESALE, solved.presale], [LV.POOL, solved.pool], ...(solved.team ? [[LV.TEAM, solved.team]] : []), ...(solved.protocol ? [[LV.PROTOCOL, solved.protocol]] : [])] : [];
    if (!me()) P[7].push("Connect your wallet.");
    if (!pin.programs.some((p) => p.venue === W.venue) && W.venue) P[4].push("That venue's launch program is not deployed on this cluster.");
    // a SOL payment below the rent of an empty account into an empty account fails: the fee cuts and the protocol's share at the soft cap
    const warn = [], r0 = M.rent(0), at = (n) => `${fmt(n, 9, 9)} SOL`;
    if (W.quote === 0 && soft) {
      if (L.treasuryCut(soft) < r0) warn.push(`At the soft cap the treasury's cut is ${at(L.treasuryCut(soft))}, below the ${at(r0)} an empty account needs: Finalize fails if the treasury account holds nothing then.`);
      const pq = W.handover ? soft - L.fee(soft) - (soft * BigInt(bps)) / 10000n : 0n;
      if (W.handover && pq < r0) warn.push(`At the soft cap the protocol's share is ${at(pq)}, below the ${at(r0)} an empty account needs: Finalize fails unless its destination already holds SOL (someone can send it some first).`);
    }
    // the pool and LP terms (Announce's 196–304), as the program's poolTerms takes them
    const venue = W.venue, lpLock = venue == null ? 0 : W.lp ?? (venue === LV.AMM ? 2 : 0);
    if (venue === LV.AMM ? lpLock === 0 : lpLock === 2) P[4].push("Choose what happens to the LP.");
    let lpDest = null;
    if (lpLock !== 2) {
      lpDest = W.lpTo === "proto" ? protocol?.destination ?? null : W.lpTo === "other" ? W.lpOther.trim() : me();
      if (!M.isKey(lpDest)) P[4].push(W.lpTo === "proto" ? "The LP goes to your protocol program: choose it first (Advanced, below)." : W.lpTo === "other" ? "Name the wallet the LP goes to." : "Connect your wallet: the LP's fee rights go to it.");
    }
    const terms = { fill: W.fill, lpLock, lpDest: M.isKey(lpDest) ? lpDest : null };
    if (venue === LV.CPMM) { terms.config = W.tier; if (!W.tier) P[4].push(W.tiers ? "Choose a fee tier." : "Reading Raydium's fee tiers…"); }
    if (venue === LV.DAMM) {
      const base = parse(W.dfee, 7), start = W.anti ? parse(W.aStart, 7) : null, mins = Math.floor(Number(W.aMin));
      if (base == null || base === 0n) P[4].push("Enter the trading fee.");
      else {
        terms.cliff = base; terms.collect = W.qOnly ? 1 : 0;
        if (W.anti) {
          if (start == null || start <= base || !(mins >= 1 && mins <= 1440)) P[4].push("The anti-sniper fee starts above the trading fee and lasts 1 to 1,440 minutes.");
          else Object.assign(terms, { cliff: start, periods: mins, period: 60, reduction: (start - base) / BigInt(mins) });
        }
        if (W.dyn) Object.assign(terms, { dynamicFee: 1, ...L.dynamicFeeTerms(base) });
      }
    }
    if (venue && !P[4].length && L.checkPoolTerms(venue, terms)) P[4].push("These pool settings are out of the program's bounds: a trading fee from 0.01% to 10%, an anti-sniper fee starting at most at 50% and lasting at most a day.");
    const S = STEPS.map((_, i) => P.flatMap((ps, j) => (GROUP[j] === i ? ps : [])));
    return { P, S, warn, supply, qd, solved, table, bps, soft, hard, start, end, protocol, terms, m, team: solved?.team ? W.team : LV.NO_TEAM, burn: solved?.burn || 0n, ok: P.every((p) => !p.length) };
  }
  const toUnix = (v) => (v ? Math.floor(new Date(v).getTime() / 1000) : null);
  /** The presale's opening from a preset: as soon as the notice allows, or in n days, on the hour; the close keeps the length. */
  function setOpen(k) { const c = W.cluster, now = nowOn(c), t = k === "earliest" ? Math.ceil((now + pinOf(c).notice + 1800) / 3600) * 3600 : Math.ceil((now + Number(k) * 86400) / 3600) * 3600; W.start = localInput(t); W.end = localInput(t + W.len); W.openPick = k; }
  function setLen(d) { W.len = Number(d) * 86400; W.end = localInput(toUnix(W.start) + W.len); W.lenPick = d; }
  /** CPMM's fee tiers on the wizard's cluster, read from the chain (a scan of CPMM's 236-byte accounts); the default
   * the build's own config (index 0, 0.25%) when it is open. */
  function loadTiers() {
    const c = W.cluster, net = LV.netOf(c);
    if (W.tiersBusy === c) return;
    W.tiersBusy = c;
    // the cluster's known tiers (launch.js NETS[...].cpmmTiers), read directly; a scan of CPMM's accounts only without them
    (net.cpmmTiers?.length ? Promise.resolve(net.cpmmTiers.map(String)) : scanOn(c, String(net.cpmm), [{ dataSize: 236 }])).then((addrs) => LV.cpmmTiers({ read: read(c), pin: pinOf(c), addresses: addrs.slice(0, 200) })).catch(() => []).then((ts) => {
      W.tiersBusy = null;
      if (W.cluster !== c) return;
      W.tiers = ts; W.tiersFor = c;
      if (!ts.some((t) => t.address === W.tier)) W.tier = (ts.find((t) => t.address === String(net.cpmmConfig)) || ts.find((t) => t.fee === 2500) || ts[0])?.address ?? null;
      if (x.route()[0] === "launch" && $("wPanel")) renderNew(W.cluster);
    });
  }
  function renderNew(cluster) {
    if (!clusters().length) { $("launch").innerHTML = `<a class="back" href="${HOME}">← Launches</a><div class="bhead"><h1>Launch your token</h1></div>${notDeployed()}`; return; }
    W.cluster = cluster || W.cluster || clusters()[0].cluster;
    if (W.venue == null) W.venue = [LV.CPMM, LV.DAMM, LV.AMM].find((v) => pinOf(W.cluster).programs.some((p) => p.venue === v)) ?? null;
    if (!W.start) setOpen("earliest");
    W.far = Math.max(W.far || 0, W.step);
    if (W.tiersFor && W.tiersFor !== W.cluster) { W.tiers = null; W.tier = null; W.tiersFor = null; }
    if (W.venue === LV.CPMM && !W.tiers) loadTiers();
    const pl = plan(), c = W.cluster;
    $("launch").innerHTML = `<a class="back" href="${HOME}">← Launches</a>
      <div class="bhead"><h1>Launch your token</h1><p class="lsub">Four steps. Nothing is sent until the last one, and each transaction is shown to you in plain words before your wallet signs it.</p>
        <div class="row">${clusterChip(c)}${clusters().filter((k) => k.cluster !== c).map((k) => `<a class="chip" style="text-decoration:none" href="${B}/new/${esc(k.cluster)}">switch to ${esc(clusterName(k.cluster))}${isTest(k.cluster) ? " (free test run)" : ""} →</a>`).join("")}</div></div>
      <ol class="wsteps2" id="wSteps">${STEPS.map((s, i) => `<li class="${i === W.step ? "now" : i <= W.far && !pl.S[i].length ? "done" : ""}" data-step="${i}"><button type="button"><i>${i !== W.step && i <= W.far && !pl.S[i].length ? "✓" : i + 1}</i><span>${s}</span></button></li>`).join("")}</ol>
      <div class="wiz2"><div class="card panel" id="wPanel">${stepHtml(pl)}
          <div class="msgs" id="wProblems">${problemsHtml(pl)}</div>
          <div class="frow wnav"><button class="go ghost" id="wBack" type="button"${W.step ? "" : " disabled"}>Back</button>${W.step < STEPS.length - 1 ? `<button class="go" id="wNext" type="button">Next: ${STEPS[W.step + 1]}</button>` : `<button class="go" id="wGo" type="button"${pl.ok && W.ack ? "" : " disabled"}>${pl.ok ? (W.ack ? "Announce the launch" : "Tick the box above") : "Fix what is listed"}</button>`}</div></div>
        <aside class="card panel wsum" id="wSum">${summaryHtml(pl)}</aside></div>`;
    wireNew();
  }
  const problemsHtml = (pl) => pl.S[W.step].map((t) => `<div class="msg ${/^Reading/.test(t) ? "" : "warn"}">${esc(t)}</div>`).join("") + ([1, 2, 3].includes(W.step) ? pl.warn.map((t) => `<div class="msg bad">${esc(t)}</div>`).join("") : "");
  const check = (ok, text) => `<div class="ck ${ok === true ? "good" : ok === false ? "bad" : "none"}"><i>${ok === true ? "✓" : ok === false ? "✗" : "·"}</i><span>${text}</span></div>`;
  const pick = (attr, cur, opts) => `<div class="lquick">${opts.map(([v, label]) => `<button type="button" ${attr}="${esc(v)}" aria-pressed="${String(cur) === String(v)}">${label}</button>`).join("")}</div>`;
  function stepHtml(pl) {
    const t = W.tok, m = t?.mint, c = W.cluster, qn = W.quote ? "USDC" : "SOL", d = m?.decimals ?? 0, f = (n) => fmt(n, d, 2), pin = pinOf(c);
    const s = [
      () => `<h3>Your token</h3><div class="opts two">${[["new", "Create a new token", "Made for you in one transaction: a name, a symbol and a supply."], ["old", "I already have a token", "Paste its mint address. Your wallet must hold its whole supply."]].map(([v, n, d2]) => `<button type="button" class="opt" data-tmode="${v}" aria-pressed="${W.tm.mode === v}"><b>${n}</b><span>${d2}</span></button>`).join("")}</div>
        ${W.tm.mode === "new" && !W.tm.made ? newTokenHtml() : `${W.tm.made && W.tm.made === W.mint ? `<div class="msg ok">Token created: <code class="wrap">${esc(W.mint)}</code>. Next, set up the presale. When you announce, its whole supply moves into the launch's vault, where only the program can move it.</div>` : `<div class="field"><label for="wMint">Mint address</label><input id="wMint" spellcheck="false" autocomplete="off" value="${esc(W.mint)}" placeholder="the token's mint address"></div>
        <p class="note">Your wallet must hold the whole supply: Announce moves all of it into the launch's vault, where only the program can move it.</p>`}
        ${!m ? (W.mint && t?.problems ? `<div class="msg bad">${esc(t.problems.join("; "))}</div>` : "") : `<div class="cks">${check(true, `${m.program === "2022" ? "Token-2022" : "SPL Token"}, ${m.decimals} decimals${t.name?.name ? `, named “${esc(t.name.name)}”${t.name.symbol ? ` (${esc(t.name.symbol)})` : ""} by its maker${t.name.metaplex ? " (Metaplex metadata)" : ""}` : ""}`)}
          ${check(m.supply > 0n, `Supply ${f(m.supply)}`)}${check(!m.freezeAuthority ? true : m.freezeAuthority === me() ? null : false, m.freezeAuthority ? (m.freezeAuthority === me() ? "Freeze authority: yours. The Announce transaction revokes it first." : `Freeze authority ${esc(short(m.freezeAuthority))}: the program refuses a mint that can freeze accounts.`) : "No freeze authority")}
          ${check(!m.mintAuthority ? true : m.mintAuthority === me() ? null : false, m.mintAuthority ? (m.mintAuthority === me() ? `Mint authority: yours. The Announce transaction ${W.mintMode ? "moves it to the launch's authority, for the protocol" : "revokes it first: no one can ever make more"}.` : `Mint authority ${esc(short(m.mintAuthority))}: it must be revoked (or yours) first.`) : "No mint authority: the supply is fixed")}
          ${check(m.program !== "2022" || !m.extensions.some((e) => e !== "metadata pointer" && e !== "token metadata"), m.program === "2022" ? `Extensions: ${m.extensions.length ? esc(m.extensions.join(", ")) : "none"} (metadata pointer and token metadata only)` : "No extensions (SPL Token)")}
          ${check(me() ? t.held === m.supply : null, me() ? `This wallet holds ${f(t.held ?? 0n)} of it` : "Connect the wallet that holds the supply")}</div>`}`}`,
      () => `<h3>The presale</h3>
        <div class="field"><label>Contributors pay in</label><div class="opts two">${[[0, "SOL", "Refunds in SOL always go through."], [1, "USDC", LV.usdcOn(c) ? "A stable price. Circle, USDC's issuer, can freeze accounts, which would stop refunds and claims." : "Not on mainnet for now: the treasury that takes the fee has no USDC account it can spend, so the mainnet builds take SOL launches only."]].map(([v, n, d2]) => `<button type="button" class="opt" data-quote="${v}" aria-pressed="${W.quote === v}"${v === 1 && !LV.usdcOn(c) ? " disabled" : ""}><b>${n}</b><span>${d2}</span></button>`).join("")}</div></div>
        <div class="frow"><div class="field"><label for="wSoft">Minimum to launch (${qn})</label><input id="wSoft" inputmode="decimal" value="${esc(W.soft)}" placeholder="${W.quote ? "10000" : "50"}"><small class="hint">If less comes in, nothing launches and everyone is refunded. (The soft cap.)</small></div>
          <div class="field"><label for="wHard">Maximum (${qn})</label><input id="wHard" inputmode="decimal" value="${esc(W.hard)}" placeholder="${W.quote ? "50000" : "250"}"><small class="hint">${W.fill ? "The presale stops here. (The hard cap.)" : "More can come in, but above this everyone's share is scaled down and the extra sent back. (The hard cap.)"}</small></div></div>
        <div class="field"><label>When the maximum is reached</label><div class="opts two">${[[0, "Keep accepting, scale everyone down", "Recommended. No race at the opening: everyone gets a fair share and the extra is sent back."], [1, "Stop: first come, first served", "It closes as soon as it is full and can launch right away. Bots can fill it in the first seconds."]].map(([v, n, d2]) => `<button type="button" class="opt" data-fill="${v}" aria-pressed="${W.fill === v}"><b>${n}</b><span>${d2}</span></button>`).join("")}</div></div>
        ${pl.solved && pl.soft && pl.hard ? `<div class="facts"><div><span>Token price at the minimum</span><b class="num">${sig(price(pl.soft, pl.solved.presale, d, pl.qd))} ${qn}</b></div><div><span>Token price at the maximum and above</span><b class="num">${sig(price(pl.hard, pl.solved.presale, d, pl.qd))} ${qn}</b></div><div><span>Fee at the maximum (5%)</span><b class="num">${fmt(L.fee(pl.hard), pl.qd)} ${qn}</b></div></div>` : ""}
        <h3 class="sub">When</h3>
        <div class="frow"><div class="field"><label for="wStart">Opens</label>${pick("data-open", W.openPick, [["earliest", `Soonest (${span(pin.notice)} notice)`], ["2", "In 2 days"], ["7", "In a week"]])}<input id="wStart" type="datetime-local" value="${esc(W.start)}"></div>
          <div class="field"><label for="wEnd">Closes</label>${pick("data-len", W.lenPick, [["1", "After 1 day"], ["3", "After 3 days"], ["7", "After a week"]])}<input id="wEnd" type="datetime-local" value="${esc(W.end)}"></div></div>
        ${pl.start && pl.end ? `<ol class="track">${[["Announce", nowOn(c)], ["Opens", pl.start], ["Closes", pl.end], ["Last day to launch", pl.end + pin.window]].map(([n, tt], i) => `<li class="${i ? "" : "done now"}"><b>${n}</b><span class="num">${date(tt)}</span></li>`).join("")}</ol>` : ""}
        <p class="note">Times are your local time. The notice is at least <b>${span(pin.notice)}</b> on ${esc(clusterName(c))}: everyone can read your terms before anyone can contribute. The presale opens within 30 days and lasts at most 30 days. After it closes, anyone can finalize for ${span(pin.window)}; if nobody does, refunds open. Minimum contribution: ${W.quote ? "1 USDC" : "0.01 SOL"}.</p>`,
      () => `<h3>Where it trades</h3><div class="opts">${[LV.CPMM, LV.DAMM, LV.AMM].map((v) => { const on = pin.programs.some((p) => p.venue === v); return `<button type="button" class="opt" data-venue="${v}" aria-pressed="${W.venue === v}"${on ? "" : " disabled"}><b>${VENUE_PICK[v][0]}${v === LV.CPMM ? ' <span class="rec">Recommended</span>' : ""}</b><span>${VENUE_PICK[v][1]}${on ? "" : " Not deployed on this network."}</span></button>`; }).join("")}</div>
        ${W.venue ? poolHtml(pl) : ""}
        <h3 class="sub">Team share <small>optional</small></h3>
        <p class="note">Up to 10% of the supply for you or your team, paid out evenly over 182.5 days (about 6 months) after launch. <b>You receive none of the money raised:</b> 95% goes into the pool, 5% is the fee.</p>
        <div class="frow"><div class="field"><label for="wTeam">Team, % of supply (0 to 10)</label><input id="wTeam" inputmode="decimal" value="${esc(W.teamPct)}"></div>${pctBps(W.teamPct) ? `<div class="field"><label for="wTeamTo">Paid to (a wallet)</label><input id="wTeamTo" spellcheck="false" value="${esc(W.team)}" placeholder="a wallet address"></div>` : `<p class="note" style="align-self:end">No team share: no one receives team tokens.</p>`}</div>
        ${pl.solved ? `<h3 class="sub">Who gets the supply</h3>${stack(pl.table.map(([k, n]) => [KIND[k][0], n, KIND[k][1]]), pl.supply)}<table class="t"><thead><tr><th>to</th><th>tokens</th><th>share</th></tr></thead><tbody>${pl.table.map(([k, n]) => `<tr><td><span class="sw" style="background:${KIND[k][1]}"></span>${KIND[k][0]}</td><td class="num">${f(n)}</td><td class="num">${pct(n, pl.supply)}</td></tr>`).join("")}
          <tr class="sum"><td>Total</td><td class="num">${f(pl.solved.supply)}</td><td class="num ${pl.table.reduce((a, [, n]) => a + n, 0n) === pl.solved.supply ? "good" : "bad"}">${pct(pl.table.reduce((a, [, n]) => a + n, 0n), pl.solved.supply)} ${pl.table.reduce((a, [, n]) => a + n, 0n) === pl.solved.supply ? "✓" : "✗"}</td></tr></tbody></table>
          <p class="note">The pool gets just enough tokens that it opens at the price contributors paid.${pl.burn ? ` This supply does not split exactly, so the Announce transaction first burns ${pl.burn} base unit (${f(pl.burn)}) from your account.` : ""}</p>` : m ? "" : `<p class="note">Choose the token first.</p>`}
        <details class="wadv" id="pAdv"${W.handover || W.pAdv ? " open" : ""}><summary>Advanced: hand part of the launch to a protocol program</summary>
          <label class="check"><input type="checkbox" id="wHand"${W.handover ? " checked" : ""}> <span>Hand part of the supply and of the raise to a protocol program (pinned by its id and the hash of its bytes)</span></label>
          ${W.handover ? `<div class="frow"><div class="field"><label for="wProto">Protocol, % of supply</label><input id="wProto" inputmode="decimal" value="${esc(W.protoPct)}"></div><div class="field"><label for="wBps">Pool's share of the raise, % (at most 95)</label><input id="wBps" inputmode="decimal" value="${esc(W.bps)}"></div></div><p class="note">Of what is used: 5% fee, ${esc(W.bps)}% to the pool, the rest (${(95 - Number(W.bps || 0)).toFixed(2)}%) to the protocol.</p>${protoHtml(pl)}` : ""}</details>`,
      () => `<h3>Check and launch</h3>${plainHtml(pl)}
        ${dx("Everything that goes on chain", "Exactly what Announce writes; none of it can change", reviewHtml(pl), true)}
        <label class="check"><input type="checkbox" id="wAck"${W.ack ? " checked" : ""}> <span>I understand that Announce moves the whole supply into the launch's vault and that none of these terms can be changed afterwards. I can take the supply back only before the presale opens, or once refunds open.${isTest(c) ? "" : " This is mainnet."}</span></label>`,
    ];
    return s[W.step]();
  }
  /** The pool's fee and the LP's fate (step "Pool & team"), for the venue chosen. */
  function poolHtml(pl) {
    const v = W.venue, lp = pl.terms.lpLock, fee = v === LV.CPMM
      ? (W.tiers ? (W.tiers.length ? `<div class="lquick">${W.tiers.map((t) => `<button type="button" data-tier="${esc(t.address)}" aria-pressed="${W.tier === t.address}">${esc(pctOf(t.fee, 1_000_000))}</button>`).join("")}</div><small class="hint">Raydium's fee tiers, read from the chain. Most launches use 0.25% or 1%. The liquidity's share of these fees goes to whoever holds the LP's fee rights.</small>` : `<div class="msg warn">No Raydium fee tier open to new pools was found on this network.</div>`) : `<div class="msg"><span class="spin"></span>Reading Raydium's fee tiers…</div>`)
      : v === LV.DAMM ? `<div class="field"><label for="wDFee">Trading fee, %</label><input id="wDFee" inputmode="decimal" value="${esc(W.dfee)}">${pick("data-dfee", W.dfee, [["0.25", "0.25%"], ["1", "1%"], ["2", "2%"], ["5", "5%"]])}<small class="hint">From 0.01% to 10%.</small></div>
        <label class="check"><input type="checkbox" id="wAnti"${W.anti ? " checked" : ""}> <span><b>Anti-sniper fee:</b> start higher, then fall to the trading fee minute by minute. Bots buying in the first moments pay more.</span></label>
        ${W.anti ? `<div class="frow"><div class="field"><label for="wAStart">Starting fee, % (at most 50)</label><input id="wAStart" inputmode="decimal" value="${esc(W.aStart)}"></div><div class="field"><label for="wAMin">Falls over, minutes (at most 1,440)</label><input id="wAMin" inputmode="numeric" value="${esc(W.aMin)}"></div></div>` : ""}
        <label class="check"><input type="checkbox" id="wDyn"${W.dyn ? " checked" : ""}> <span><b>Dynamic fee:</b> Meteora adds a little when the price moves fast (at most a fifth of the trading fee).</span></label>
        <label class="check"><input type="checkbox" id="wQOnly"${W.qOnly ? " checked" : ""}> <span><b>Collect fees in ${W.quote ? "USDC" : "SOL"} only</b> (recommended): fee earners are paid in ${W.quote ? "USDC" : "SOL"}, not in your token.</span></label>`
      : `<p class="note">The Lean AMM's pools take a fixed 1% trading fee.</p>`;
    const lpOpts = (v === LV.AMM ? [[2, "Burned", "No one holds the LP: the liquidity can never be pulled, and its fees stay in the pool."], [1, "Unlocked, to a wallet", "Whoever you name can withdraw the liquidity at any time. Buyers see this in red."]]
      : [[0, "Locked for ever", "Recommended. No one can ever pull the liquidity, and its share of the trading fees goes, for ever, to the wallet or program you choose."], [1, "Unlocked, to a wallet", "Whoever you name can withdraw the liquidity at any time. Buyers see this in red."]]);
    const to = lp === 2 ? "" : `<div class="field"><label>${lp === 0 ? "Its trading fees go to" : "The LP goes to"}</label><div class="lquick">${[...(W.handover ? [["proto", "Your protocol program"]] : []), ["me", "Your wallet"], ["other", "Another wallet"]].map(([k, n]) => `<button type="button" data-lpto="${k}" aria-pressed="${W.lpTo === k}">${n}</button>`).join("")}</div>
        ${W.lpTo === "other" ? `<input id="wLpOther" spellcheck="false" value="${esc(W.lpOther)}" placeholder="a wallet address">` : ""}
        <small class="hint">${W.lpTo === "proto" ? `Recommended when your program is built to ${lp === 0 ? `claim fees with the ${v === LV.DAMM ? "position NFT" : "fee key NFT"}` : "hold the LP"}: this page cannot check that it is. It goes to your program's destination ${pl.protocol ? esc(short(pl.protocol.destination)) : "(choose the program below)"}.` : W.lpTo === "me" ? `${me() ? esc(short(me())) : "Connect your wallet"}: ${lp === 0 ? `it receives ${v === LV.DAMM ? "the position's NFT" : "Raydium's fee key NFT"}, which collects the fees (it can be passed on).` : "it receives the LP tokens."}` : "Any wallet."}</small></div>`;
    return `<h3 class="sub">Trading fee</h3>${fee}
      <h3 class="sub">Liquidity</h3><div class="opts two">${lpOpts.map(([k, n, d2]) => `<button type="button" class="opt" data-lp="${k}" aria-pressed="${lp === k}"><b>${n}</b><span>${d2}</span></button>`).join("")}</div>${to}
      ${lp === 1 ? `<div class="msg bad">Unlocked: the LP's holder can remove the pool's liquidity at any time after launch. Every page showing this launch says so in red.</div>` : ""}`;
  }
  /** The protocol program's fields (in the advanced part of "Pool & team"). */
  function protoHtml(pl) {
    return `<p class="note">An executable program of the upgradeable loader, frozen, of at most 1 MiB, pinned by its id and the SHA-256 of its bytes. At Finalize the launch program checks on chain that it is frozen and still of exactly these bytes before handing anything over; otherwise Finalize fails and refunds open at the deadline.</p>
      <div class="field"><label for="wPp">Program id</label><input id="wPp" spellcheck="false" value="${esc(W.pp)}"></div><div id="wPcheck">${pcheckHtml()}</div>
      <div class="field"><label for="wHash">The SHA-256 you expect (optional: checked against the chain)</label><input id="wHash" spellcheck="false" value="${esc(W.phash)}" placeholder="hex, 64 characters"></div>
      <div class="field"><label for="wSeed">Destination seed (text, at most 32 bytes)</label><input id="wSeed" spellcheck="false" value="${esc(W.seed)}" placeholder="e.g. treasury"></div>
      ${pl.protocol ? `<div class="facts"><div><span>Destination</span><b><code class="wrap">${esc(pl.protocol.destination)}</code></b></div><div><span>Bump</span><b>${pl.protocol.destBump}</b></div></div>` : ""}
      <label class="check"><input type="checkbox" id="wMintMode"${W.mintMode ? " checked" : ""}> <span>Hand the mint authority to the protocol (it can then mint; whether and how much is its own property)</span></label>
      <p class="note">To give the protocol the LP or its trading fees, choose "Your protocol program" under Liquidity above.</p>`;
  }
  /** The planned launch as the display helpers take a launch (lpFate, feeWords), and its CPMM tier. */
  const planned = (pl) => ({ l: { venue: W.venue, quote: W.quote, launcher: me(), terms: { ...pl.terms, cliff: BigInt(pl.terms.cliff ?? 0), reduction: BigInt(pl.terms.reduction ?? 0), period: BigInt(pl.terms.period ?? 0), periods: pl.terms.periods ?? 0 },
    lpToProtocol: W.lpTo === "proto" && !!pl.protocol && pl.terms.lpDest === pl.protocol.destination }, tier: (W.tiers || []).find((t) => t.address === W.tier) });
  /** The launch in a few sentences, with its own numbers. */
  function plainHtml(pl) {
    if (!pl.solved || !pl.soft || !pl.hard || !pl.start || !pl.end || !W.venue) return `<p class="note">Fill in the steps before this one first: what is missing is listed below.</p>`;
    const d = pl.m.decimals, qn = W.quote ? "USDC" : "SOL", nm = W.tok?.name, sy = nm?.symbol ? esc(nm.symbol) : "tokens", pp = (k) => pl.table.find(([x2]) => x2 === k)?.[1] || 0n;
    return `<div class="lplain"><p>You launch <b>${fmt(pl.supply, d, 2)} ${sy}</b>${nm?.name ? ` (“${esc(nm.name)}”)` : ""}: <b>${pct(pp(LV.PRESALE), pl.supply)}</b> to contributors, <b>${pct(pp(LV.POOL), pl.supply)}</b> into the pool${pp(LV.TEAM) ? `, <b>${pct(pp(LV.TEAM), pl.supply)}</b> to your team over about 6 months` : ""}${pp(LV.PROTOCOL) ? `, <b>${pct(pp(LV.PROTOCOL), pl.supply)}</b> to the protocol program` : ""}.</p>
      <p>The presale runs from <b>${date(pl.start)}</b> to <b>${date(pl.end)}</b>, in ${qn}. It launches if at least <b>${fmt(pl.soft, pl.qd)} ${qn}</b> comes in; ${W.fill ? `it stops at <b>${fmt(pl.hard, pl.qd)} ${qn}</b> (first come, first served) and can launch as soon as it is full` : `above <b>${fmt(pl.hard, pl.qd)} ${qn}</b>, contributions are scaled down`}. The token's price will be between <b>${sig(price(pl.soft, pl.solved.presale, d, pl.qd))}</b> and <b>${sig(price(pl.hard, pl.solved.presale, d, pl.qd))} ${qn}</b>.</p>
      <p>At launch, ${W.handover ? `${(pl.bps / 100).toFixed(2)}%` : "95%"} of the money opens a <b>${VENUE_PICK[W.venue][0]}</b> pool (${esc(feeWords(planned(pl).l, planned(pl).tier))}), and ${pl.terms.lpLock !== 2 && !pl.terms.lpDest ? "the LP goes to the destination you name" : esc(lpFate(planned(pl).l).line)}. 5% is the fee. <b>You receive none of the money raised</b>${pl.terms.lpLock === 0 && pl.terms.lpDest === me() ? ", but you earn the locked liquidity's trading fees" : ""}.</p>
      <p>You can cancel and take the whole supply back before the presale opens, or once refunds open.</p></div>`;
  }
  /** The new token's form (step 1, "Create a new token"): name, symbol, supply and picture link; the rest under "Advanced". */
  function newTokenHtml() {
    const tm = W.tm, d = Number(tm.decimals), sup = Number.isInteger(d) && d >= 0 && d <= 9 ? parse(tm.supply, d) : null;
    const P = LM.problems({ program: tm.program, name: tm.name, symbol: tm.symbol, uri: tm.uri, decimals: d, supply: sup ?? 0n });
    return `<div class="frow"><div class="field"><label for="tName">Name</label><input id="tName" value="${esc(tm.name)}" placeholder="My Protocol" maxlength="32"></div><div class="field"><label for="tSym">Symbol</label><input id="tSym" value="${esc(tm.symbol)}" placeholder="MYP" maxlength="10"></div></div>
      <div class="field"><label for="tSup">Total supply</label><input id="tSup" inputmode="decimal" value="${esc(tm.supply)}">${pick("data-tsup", tm.supply, [["1000000", "1 million"], ["100000000", "100 million"], ["1000000000", "1 billion"]])}<small class="hint">All of it goes into the launch: a share to contributors, a share to the pool, and your team share if you set one.</small></div>
      <div class="field"><label for="tUri">Picture and description link <small>optional</small></label><input id="tUri" spellcheck="false" value="${esc(tm.uri)}" placeholder="https://… or ipfs://…"><small class="hint">A link to a small metadata JSON file with the token's image and description, the format wallets read. Leave it empty if you have none: the token works the same, wallets just show no picture.</small></div>
      <details class="wadv" id="tAdv"${W.tmAdv ? " open" : ""}><summary>Advanced: token standard, decimals, locking the name</summary>
        <div class="opts two">${[["2022", "Token-2022", "Name and symbol stored in the token itself."], ["spl", "SPL Token", "The classic program; name and symbol in a Metaplex account (Metaplex takes a small fee)."]].map(([v, n, d2]) => `<button type="button" class="opt" data-tprog="${v}" aria-pressed="${tm.program === v}"><b>${n}</b><span>${d2}</span></button>`).join("")}</div>
        <div class="field"><label for="tDec">Decimals</label><input id="tDec" inputmode="numeric" value="${esc(tm.decimals)}"></div>
        <label class="check"><input type="checkbox" id="tLock"${tm.lock ? " checked" : ""}> <span>Lock the name, symbol and link for ever (recommended: no one can change what the token says it is)</span></label></details>
      <div class="cks">${check(true, "No freeze authority: no one can freeze holders' accounts")}${check(true, "Mint authority: this wallet until Announce, which revokes it (or hands it to a pinned protocol): the supply is then fixed")}${check(true, `The whole supply, ${sup ? fmt(sup, d, 2) : "–"} tokens, minted to this wallet's account`)}${tm.lock && !tm.uri.trim() ? check(null, "No picture link: with the name locked, wallets will never show a picture for this token.") : ""}</div>
      ${P.length ? P.map((t2) => `<div class="msg warn">${esc(t2)}</div>`).join("") : ""}
      <button class="go" id="tGo" type="button"${P.length ? " disabled" : ""}>${me() ? "Create the token" : "Connect a wallet to create it"}</button>`;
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
      ["Protocol program", p ? short(p.program) : "none"], ...(p ? [["Its SHA-256", `${p.hash.slice(0, 16)}…`], ["Destination (derived on chain)", short(p.destination)], ] : []),
      ["When the maximum is reached", W.fill ? "it stops (first come, first served)" : "contributions are scaled down"], ["Trading fee", W.venue ? feeWords(planned(pl).l, planned(pl).tier) : "–"],
      ...(W.venue === LV.CPMM ? [["Raydium config", pl.terms.config ? short(pl.terms.config) : "–"]] : []),
      ["LP", pl.terms.lpLock === 2 ? "burned" : pl.terms.lpLock === 1 ? "sent unlocked" : "locked for ever, its fee rights sent"], ["LP's destination", pl.terms.lpDest ? short(pl.terms.lpDest) : pl.terms.lpLock === 2 ? "none" : "–"]];
    return `<p class="note">Announce writes these into the launch account, once; anyone can read them there and no instruction changes them.</p><div class="facts disclose">${rows.map(([k, v]) => `<div><span>${esc(k)}</span><b>${esc(v)}</b></div>`).join("")}</div>
      <p class="note">The transaction: ${W.tok?.fixes?.length ? `${W.tok.fixes.map((f2) => f2.what).join(", ")}; ` : ""}create the launch account (${L.LAUNCH_SIZE} bytes, about ${fmt(M.rent(L.LAUNCH_SIZE), 9, 4)} SOL of rent) and the vault${W.quote ? " and the USDC vault" : ""}; then Announce, which moves the whole supply into the vault.</p>`;
  }
  function summaryHtml(pl) {
    const d = pl.m?.decimals ?? 0, qn = W.quote ? "USDC" : "SOL", nm = W.tok?.name, pin = pinOf(W.cluster), done = pl.S.filter((x2) => !x2.length).length;
    return `<div class="wtok">${W.mint ? avatar(nm, W.mint) : avatar(null, "·")}<div><b>${nm?.name ? esc(nm.name) : W.mint ? `<code>${esc(short(W.mint))}</code>` : "No token yet"}</b><small>${nm?.symbol ? esc(nm.symbol) : "your launch"}</small></div></div>
      ${pl.solved ? stack(pl.table.map(([k, n]) => [KIND[k][0], n, KIND[k][1]]), pl.supply) : ""}
      <div class="facts"><div><span>Supply</span><b class="num">${pl.m ? fmt(pl.supply, d, 2) : "–"}</b></div>
      ${pl.table.map(([k, n]) => `<div><span>${KIND[k][0]}</span><b class="num">${pct(n, pl.supply)}</b></div>`).join("")}
      <div><span>Minimum – maximum</span><b class="num">${pl.soft && pl.hard ? `${fmt(pl.soft, pl.qd, 2)} – ${fmt(pl.hard, pl.qd, 2)} ${qn}` : "–"}</b></div>
      <div><span>Opens</span><b>${pl.start ? date(pl.start) : "–"}</b></div><div><span>Closes</span><b>${pl.end ? date(pl.end) : "–"}</b></div>
      <div><span>Trades on</span><b>${W.venue ? VENUE_PICK[W.venue][0] : "–"}</b></div>${W.handover ? `<div><span>Protocol</span><b>${pl.protocol ? `<code>${esc(short(pl.protocol.program))}</code>` : "to choose"}</b></div>` : ""}<div><span>Fee</span><b>5% of the raise</b></div></div>
      <h3 class="sub">What happens next</h3>
      <ol class="lhow small"><li><span>You announce: the supply moves into a vault only the program controls.</span></li><li><span>After the ${span(pin.notice)} notice, the presale opens.</span></li><li><span>When it closes, anyone presses Finalize: the pool opens and contributors claim.</span></li><li><span>If the minimum is missed, everyone is refunded and you can take the supply back.</span></li></ol>
      <p class="note">${done} of ${STEPS.length} steps complete.</p>`;
  }
  function wireNew() {
    const rerender = () => renderNew(W.cluster);
    const soft = (id, k, delay = 0) => { const el = $(id); if (!el) return; el.oninput = () => { W[k] = el.value; clearTimeout(W.t); W.t = setTimeout(() => { const pos = el.selectionStart; rerender(); const n = $(id); if (n) { n.focus(); try { n.setSelectionRange(pos, pos); } catch {} } }, delay); }; };
    for (const li of document.querySelectorAll("#wSteps [data-step]")) li.onclick = () => { W.step = Number(li.dataset.step); rerender(); };
    if ($("wBack")) $("wBack").onclick = () => { W.step = Math.max(0, W.step - 1); rerender(); };
    if ($("wNext")) $("wNext").onclick = () => { W.step++; rerender(); scrollTo({ top: 0 }); };
    soft("wTeam", "teamPct", 250); soft("wTeamTo", "team", 400); soft("wProto", "protoPct", 250); soft("wBps", "bps", 250); soft("wSoft", "soft", 250); soft("wHard", "hard", 250); soft("wHash", "phash", 300); soft("wSeed", "seed", 300);
    if ($("wStart")) $("wStart").onchange = () => { W.start = $("wStart").value; W.openPick = null; if (toUnix(W.start)) W.end = localInput(toUnix(W.start) + W.len); rerender(); };
    if ($("wEnd")) $("wEnd").onchange = () => { W.end = $("wEnd").value; W.lenPick = null; if (toUnix(W.end) && toUnix(W.start)) W.len = toUnix(W.end) - toUnix(W.start); rerender(); };
    for (const b of document.querySelectorAll("[data-open]")) b.onclick = () => { setOpen(b.dataset.open); rerender(); };
    for (const b of document.querySelectorAll("[data-len]")) b.onclick = () => { setLen(b.dataset.len); rerender(); };
    for (const [id, k] of [["tAdv", "tmAdv"], ["pAdv", "pAdv"]]) if ($(id)) $(id).ontoggle = () => { W[k] = $(id).open; };
    if ($("wMint")) $("wMint").oninput = () => { W.mint = $("wMint").value.trim(); clearTimeout(W.t); W.t = setTimeout(readMint, 350); };
    if ($("wPp")) $("wPp").oninput = () => { W.pp = $("wPp").value.trim(); W.pcheck = null; clearTimeout(W.t); W.t = setTimeout(readProto, 350); };
    if ($("wHand")) $("wHand").onchange = () => { W.handover = $("wHand").checked; W.pAdv = true; if (!W.handover) { W.mintMode = 0; if (W.lpTo === "proto") W.lpTo = "me"; } else W.lpTo = "proto"; rerender(); };
    if ($("wMintMode")) $("wMintMode").onchange = () => { W.mintMode = $("wMintMode").checked ? 1 : 0; readMint(); };
    for (const b of document.querySelectorAll("[data-fill]")) b.onclick = () => { W.fill = Number(b.dataset.fill); rerender(); };
    for (const b of document.querySelectorAll("[data-tier]")) b.onclick = () => { W.tier = b.dataset.tier; rerender(); };
    for (const b of document.querySelectorAll("[data-lp]")) b.onclick = () => { W.lp = Number(b.dataset.lp); rerender(); };
    for (const b of document.querySelectorAll("[data-lpto]")) b.onclick = () => { W.lpTo = b.dataset.lpto; rerender(); };
    for (const b of document.querySelectorAll("[data-dfee]")) b.onclick = () => { W.dfee = b.dataset.dfee; rerender(); };
    soft("wLpOther", "lpOther", 400); soft("wDFee", "dfee", 300); soft("wAStart", "aStart", 300); soft("wAMin", "aMin", 300);
    for (const [id, k] of [["wAnti", "anti"], ["wDyn", "dyn"], ["wQOnly", "qOnly"]]) if ($(id)) $(id).onchange = () => { W[k] = $(id).checked; rerender(); };    if ($("wAck")) $("wAck").onchange = () => { W.ack = $("wAck").checked; rerender(); };
    for (const b of document.querySelectorAll("[data-quote]")) b.onclick = () => { W.quote = Number(b.dataset.quote); rerender(); };
    for (const b of document.querySelectorAll("[data-venue]")) b.onclick = () => { W.venue = Number(b.dataset.venue); W.lp = null; rerender(); };
    if ($("wGo")) $("wGo").onclick = (e) => runButton(e.target, announce);
    for (const b of document.querySelectorAll("[data-tmode]")) b.onclick = () => { W.tm.mode = b.dataset.tmode; W.tm.made = null; rerender(); };
    for (const b of document.querySelectorAll("[data-tprog]")) b.onclick = () => { W.tm.program = b.dataset.tprog; rerender(); };
    for (const b of document.querySelectorAll("[data-tsup]")) b.onclick = () => { W.tm.supply = b.dataset.tsup; rerender(); };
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
        t: { quote: W.quote, start: pl.start, end: pl.end, soft: pl.soft, hard: pl.hard, bps: pl.bps, table: pl.table, team: pl.team, protocol: pl.protocol, burn: pl.burn, terms: pl.terms } });
    } catch (e) { $("wProblems").innerHTML = `<div class="msg bad">${esc(e.message)}</div>`; return; }
    const d = pl.m.decimals;
    if (!(await x.confirmTx("Announce the launch", [["Cluster", clusterName(c)], ["Program", short(t.program)], ["Launch account", short(kp.publicKey.toBase58())], ["Moves", `${fmt(pl.supply, d, 2)} tokens, the whole supply, into the vault ${short(t.vault)}`],
      ...t.fixes.map((f) => ["Also", f.what]), ["Window", `${date(pl.start)} to ${date(pl.end)}`], ["Caps", `${fmt(pl.soft, pl.qd)} – ${fmt(pl.hard, pl.qd)} ${W.quote ? "USDC" : "SOL"}${W.fill ? ", stopping at the maximum" : ""}`],
      ["Trading fee", feeWords(planned(pl).l, planned(pl).tier)], ["The LP", lpFate(planned(pl).l).line]],
      "None of this can be changed after it is sent."))) return;
    await send("Announce", t.ixs, [kp], c, true);
    list = null;
    x.go(`${B}/${kp.publicKey.toBase58()}${clusters().length > 1 ? `/${c}` : ""}`);
  }

  // ------------------------------------------------------------------ the route
  function parseRoute(arg) {
    const [a = "", b = ""] = String(arg || "").split("/"), known = (k) => clusters().some((x2) => x2.cluster === k);
    if (!a) return { view: "list" };
    if ((a === "mine" || a === "check") && !b) return { view: a };
    if (a === "new") return b && !known(b) ? { view: "bad" } : { view: "new", cluster: b || null };
    if (b && !known(b)) return { view: "bad" };
    return M.isKey(a) ? { view: "launch", address: a, cluster: b || null } : { view: "bad" };
  }
  async function show(arg, force = false) {
    if (!live) { $("launch").innerHTML = `<div class="empty-state"><span class="spin"></span>Reading the launch programs from the chain…</div>`; await checkLive(); if (x.route()[0] !== "launch") return; }
    if (!clusters().length && parseRoute(arg).view === "launch") { $("launch").innerHTML = `<a class="back" href="${HOME}">← Launches</a>${notDeployed()}`; return; }
    const r = parseRoute(arg), still = () => { const [v, a] = x.route(); return v === "launch" && (a || "") === (arg || ""); };
    if (r.view === "bad") { $("launch").innerHTML = `<a class="back" href="${HOME}">← Launches</a><div class="empty-state">That is not a launch's address${String(arg).includes("/") ? " on a cluster with a launch program" : ""}.</div>`; return; }
    if (r.view === "new") { if (force === true && $("wPanel")) return; if (force === "nav" || !$("wPanel")) renderNew(r.cluster); if (W.mint && (!W.tok || W.tokFor !== me())) readMint(); return; }
    if (r.view === "check") { if (force !== true) await renderCheck(); return; }
    if (r.view === "mine") { if (force === true && $("mConnect") == null && list) return; await renderMine(); return; }
    if (r.view === "list") { if (force === true && document.activeElement?.closest?.(".lfind")) return; if (!list) renderList(); if (!list || force) await loadList(); if (still()) renderList(); return; }
    if (force === true && (document.activeElement?.id === "lAmount" || $("lAmount")?.value || document.querySelector("dialog[open]"))) return;
    if (!cur || cur.address !== r.address) { cur = null; renderLaunch(r.address, r.cluster); }
    if (!cur || force || cur.who !== me()) { await loadLaunch(r.address, r.cluster); if (cur) cur.who = me(); }
    if (still()) renderLaunch(r.address, r.cluster);
  }
  const shown = (arg) => { const r = parseRoute(arg); return (r.view === "launch" ? (cur && !cur.missing && cur.address === r.address ? cur.cluster : r.cluster) : r.view === "new" ? W.cluster || r.cluster : null) || clusters().map((k) => k.cluster).join(" · ") || null; };
  return { show, shown, explainError: (n) => L.ERRORS[n] || null };
}
