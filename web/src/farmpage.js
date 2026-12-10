// The reference farm's app (DESIGN.md §9.10, §9.11): `/farms` lists the farms opened on the reference farm program,
// mainnet's first when the program is deployed there, devnet's marked as test; `/farms/<farm address>[/<cluster>]` is
// one farm (its terms read from its cluster's chain, the connected wallet's position, pending rewards computed as
// the program computes them, Stake, Claim, Claim and exit, Exit); `/farms/open[/<cluster>]` opens a farm. The farm
// programs are the ones pinned in the site's config.js (`farms`), not the backend's; every account is read from
// the nodes the page asks directly (config.js `verify`; the backend's relay only if they do not answer, and then
// the page says so and builds nothing); every transaction is built by farmverify.js from its own direct read and
// signed by the visitor's wallet; nothing is held for anyone. The program is under review.
import { Keypair } from "@solana/web3.js";
import * as M from "./market.js";
import * as F from "./farm.js";
import * as FV from "./farmverify.js";

/** Mints this page names: mainnet's by these addresses and nothing else; every other mint is shown by its address
 * and marked unverified (a token's own name is whatever its maker wrote). */
export const VERIFIED = { "mainnet-beta": { B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111: "$LEAN", LSoLDHpfdqaM4DSe76EX5Yj72ZT14UgLQFb7964QCib: "lSOL",
  So11111111111111111111111111111111111111112: "SOL", EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v: "USDC" } };
/** The clusters the reference farm is on, mainnet first: [{ cluster, program, superseded, token2022, demo, stake_mint,
 * reward_mint, faucet }]. The programs are the ones pinned in config.js (`pins`, FV.pinnedFarm); of the backend's
 * /api/config `farm` only hints are taken (the demo farm, devnet's test mints, the faucet), only on devnet, and only
 * when the backend names the pinned program. */
export function farmClusters(pins, api) {
  return Object.keys(pins || {}).map((cluster) => {
    const p = FV.pinnedFarm(pins, cluster, api);
    if (!p.program) return null;
    const named = api?.farm?.clusters?.[cluster], hints = cluster !== "mainnet-beta" && named?.program === p.program ? { demo: named.demo || null, stake_mint: named.stake_mint || null, reward_mint: named.reward_mint || null, faucet: !!named.faucet } : {};
    return { cluster, ...hints, program: p.program, superseded: p.superseded, token2022: p.token2022, problem: p.problem };
  }).filter(Boolean).sort((a, b) => (b.cluster === "mainnet-beta") - (a.cluster === "mainnet-beta"));
}
/** What follows `/farms/` → { view: "list" | "open" | "farm" | "bad", address, cluster (null: not said) }. */
export function parseRoute(arg, clusters) {
  const [a = "", c = ""] = String(arg || "").split("/"), cluster = clusters.some((k) => k.cluster === c) ? c : null;
  if (c && !cluster) return { view: "bad" };
  if (!a || clusters.some((k) => k.program === a)) return { view: "list" };
  if (a === "open") return { view: "open", cluster };
  return M.isKey(a) ? { view: "farm", address: a, cluster } : { view: "bad" };
}
/** A mint's name for the page: [text, verified]. */
export function nameOf(mint, cluster, cfg) {
  if (!mint) return ["–", false];
  const v = VERIFIED[cluster]?.[mint];
  if (v) return [v, true];
  if (cfg && mint === cfg.stake_mint) return ["test stake token", true];
  if (cfg && mint === cfg.reward_mint) return ["test reward token", true];
  return [`${mint.slice(0, 4)}…${mint.slice(-4)} (unverified)`, false];
}

export function farmPage(x) {
  const { $, esc, getJson, send, toast, askWallet, runButton, short, date, span } = x;
  const C = () => x.config(), me = () => x.user()?.toBase58() ?? null;
  const clusters = () => farmClusters(x.farmPins, C());
  const cfgOf = (c) => clusters().find((k) => k.cluster === c) || null;
  // the cluster of the page being shown: every helper below takes a cluster and defaults to it
  let K = null;
  const prog = (c = K) => cfgOf(c)?.program || null;
  const isTest = (c = K) => c !== "mainnet-beta";
  const clusterName = (c) => (c === "mainnet-beta" ? "mainnet" : c);
  const rawRpc = (method, params, c = K) => x.rawRpc(method, params, c);
  // the nodes asked directly (config.js `verify`); the relay only for what is shown when they do not answer
  const direct = (c = K) => x.readerOn(c);
  const unchecked = {}; // cluster → why the page fell back to the relay for what it shows
  const pinOf = (c = K) => { const k = cfgOf(c); return k ? { program: k.program, superseded: k.superseded, token2022: k.token2022 } : null; };
  const b64 = (s) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0));
  const num = (n) => Number(n).toLocaleString("en-US");
  const explorer = (kind, id, c = K) => `https://solscan.io/${kind}/${id}${c === "devnet" ? "?cluster=devnet" : ""}`;
  const acct = (a, text, c = K) => (a ? `<a href="${explorer("account", a, c)}" target="_blank" rel="noopener"><code>${esc(text || short(a))}</code></a>` : "–");
  const hrefOf = (address, c) => `/farms/${address}${clusters().length > 1 ? `/${c}` : ""}`;
  const store = { get: (k) => { try { return JSON.parse(localStorage.getItem(k) || "[]"); } catch { return []; } }, add: (k, v) => { try { localStorage.setItem(k, JSON.stringify([...new Set([...store.get(k), v])].slice(-50))); } catch {} } };

  // ---- amounts of a token with `d` decimals ----
  function fmt(units, d, digits = 6) {
    if (units == null) return "–";
    const u = BigInt(units), base = 10n ** BigInt(d), whole = u / base;
    const frac = d ? (u % base).toString().padStart(d, "0").slice(0, digits).replace(/0+$/, "") : "";
    return whole.toLocaleString("en-US") + (frac ? "." + frac : "");
  }
  function parse(text, d) {
    const t = String(text).trim().replace(/,/g, "");
    if (!/^\d*\.?\d*$/.test(t) || t === "" || t === ".") return null;
    const [w, f = ""] = t.split(".");
    if (f.length > d) return null;
    return BigInt(w || "0") * 10n ** BigInt(d) + BigInt((f + "0".repeat(d)).slice(0, d) || "0");
  }
  /** What this page calls a mint: a verified name (mainnet's few, devnet's two test tokens), or its address, "unverified". */
  const tokenName = (mint, c = K) => nameOf(mint, c, cfgOf(c))[0];

  // ---- the chain's clock: the slot, read every few seconds and run forward in between at the network's recent pace ----
  const clocks = {};
  const clockOf = (c = K) => (clocks[c] ||= { slot: null, at: 0, pace: 0.4 });
  async function readClock(c = K) {
    const clock = clockOf(c);
    try { const d = await x.clockOn(c)(); clock.slot = d.slot; clock.pace = d.pace; clock.direct = true; clock.at = Date.now(); return; } catch (e) { clock.direct = false; unchecked[c] = e.message; }
    const slot = await rawRpc("getSlot", [{ commitment: "confirmed" }], c);
    clock.slot = BigInt(slot); clock.at = Date.now();
    if (!clock.paced) {
      clock.paced = true;
      try { const s = await rawRpc("getRecentPerformanceSamples", [4], c); const n = s.reduce((a, r) => a + r.numSlots, 0), t = s.reduce((a, r) => a + r.samplePeriodSecs, 0); if (n > 0 && t > 0) clock.pace = t / n; } catch {}
    }
  }
  const slotNow = (c = K) => { const clock = clockOf(c); return clock.slot == null ? null : clock.slot + BigInt(Math.floor((Date.now() - clock.at) / 1000 / clock.pace)); };
  /** The time a slot falls at, estimated from the slot now and the recent pace (unix seconds). */
  const timeOf = (slot, c = K) => { const clock = clockOf(c); return clock.slot == null ? null : Math.floor(clock.at / 1000 + Number(BigInt(slot) - clock.slot) * clock.pace); };
  const when = (slot, c = K) => { const t = timeOf(slot, c); return t == null ? "" : `about ${date(t)}`; };

  /** Accounts for what the page shows: from the nodes asked directly; if they do not answer, through the relay, and
   * the cluster is marked `unchecked` (the page says so; every transaction is still built from a direct read). */
  async function accounts(keys, c = K) {
    const out = [];
    try { for (let i = 0; i < keys.length; i += 100) out.push(...(await direct(c)(keys.slice(i, i + 100)))); delete unchecked[c]; return out; } catch (e) { unchecked[c] = e.message; out.length = 0; }
    for (let i = 0; i < keys.length; i += 100) out.push(...(await rawRpc("getMultipleAccounts", [keys.slice(i, i + 100), { encoding: "base64", commitment: "confirmed" }], c)).value);
    return out.map((a) => (a ? { owner: a.owner, lamports: a.lamports, data: b64(a.data[0]) } : null));
  }
  const mintOf = FV.mintOf;
  /** A token account of the right token program, decoded; null otherwise. */
  const tokOf = (acc, mint) => (acc && acc.owner === mint.tokenProgram ? F.decodeTokenAccount(acc.data) : null);
  /** What a Token-2022 mint carries, in words: its extensions; those the farm program does not allow (it takes
   * metadata and group extensions only: farm.js `extensionAllowed`, the program's own rule) and, of them, those
   * through which someone else can take, block or shrink a holding. */
  const extLine = (m) => (m.program !== "2022" ? "" : `Token-2022${m.extensions.length ? `, extensions: ${m.extensions.map((e) => (m.refusedExtensions.includes(e) ? `<b class="bad">${esc(e)}</b>` : esc(e))).join(", ")}` : ", no extensions"}.${m.riskyExtensions.length ? ` <b class="bad">Through ${esc(m.riskyExtensions.join(", "))} someone other than the holder can take, block or shrink a holding, a vault's included.</b>` : ""}${m.refusedExtensions.length ? ` <b class="bad">The farm program takes a Token-2022 mint with metadata and group extensions only: not this one.</b>` : ""}`);

  const COVERED = `<a href="/#assumptions">Read what is and is not covered.</a>`;
  const wording = (c = K) => (isTest(c)
    ? `<div class="kindband" style="border-left-color:var(--warn)"><div><b>Devnet beta, test tokens only. The farm program is under review.</b>
    <p>The standard's seven properties are proven of its Lean source so far; the proof that the deployed bytes do what that source says is in progress, so today the compiled program is tested, not proven. Nothing here has any value: the tokens are devnet test tokens.</p></div></div>`
    : `<div class="kindband" style="border-left-color:var(--bad)"><div><b>Real funds. This program is frozen and under review.</b>
    <p>Its properties are proven of the Lean source; the proof of the deployed bytes is in progress, so today the compiled program is tested, not proven. Nothing here is advice, and no proof covers a token's price or its mint's powers. ${COVERED}</p></div></div>`);
  const KNOW = `<ul class="know">
    <li><b>The clock is the slot.</b> Rewards are paid per slot, not per second; every time on this page is an estimate from the network's recent pace.</li>
    <li><b>Exit returns your stake only.</b> Rewards you have not claimed are forfeited by an Exit. "Claim and exit" sends a Claim and then an Exit in one transaction.</li>
    <li><b>There is no partial withdrawal.</b> To take part of a stake out: exit, then stake what should stay.</li>
    <li><b>Rewards released while nobody is staked belong to nobody.</b> They stay in the reward vault for ever, as does what rounding leaves.</li>
    <li><b>The budget cannot be taken back.</b> Whoever opens a farm deposits the whole reward budget, and no one, the opener included, can ever withdraw it or change the farm.</li>
    <li><b>Rent is not returned.</b> A position is an account you create (about 0.0016 SOL) and a farm likewise; the program has no instruction to close them.</li>
    <li><b>The tokens keep their own powers.</b> A mint's freeze authority can freeze a vault or your account (an exit then fails), and a mint authority can make more of a token. A Token-2022 mint can carry extensions (a transfer fee, a permanent delegate, a hook): the page lists them.</li>
  </ul>`;
  const REVIEW = `<span class="chip" style="box-shadow:inset 0 0 0 1.5px var(--warn);background:transparent;color:var(--warn-ink)">under review</span>`;
  const clusterChip = (c) => (isTest(c) ? `<span class="chip" title="Devnet: test tokens only">devnet beta · test tokens only</span>` : `<span class="chip" style="background:var(--bad);color:#fff" title="Mainnet: real funds">mainnet · real funds</span>`);
  /** `c`: the page's cluster; null for a page of both (the list). */
  /** What the program does not protect from (farm/README.md), in plain words. */
  const NOT_PROTECTED = `<ul class="know">
    <li><b>A freeze authority.</b> If either token's mint has one, it can freeze a vault or your own account. A frozen stake vault stops every exit, for everyone.</li>
    <li><b>The stake token's mint authority.</b> Whoever can make more of the stake token can mint it, stake it and take most of the rewards.</li>
    <li><b>A change of the Token-2022 program.</b> Its maintainers can upgrade it; what was tested is how it behaves today. A farm whose stake token is an SPL Token does not need Token-2022 to exit.</li>
    <li><b>Forgetting to claim.</b> An Exit forfeits rewards not claimed: send Claim and Exit together ("Claim and exit").</li>
    <li><b>Rewards with nobody staked.</b> What the schedule releases while nobody is staked stays in the reward vault for ever.</li>
    <li><b>The compiled program.</b> What is proven is proven of the Lean source. Nothing is proven of the program's deployed bytes yet: they are tested.</li>
    <li><b>Price.</b> Nothing here says what a token is worth.</li>
  </ul>`;
  const head = (title, backHref, backText, extra = "", c = K) => `<a class="back" href="${backHref}">← ${backText}</a>
    <div class="bhead"><h1 class="${title.length > 30 ? "addr" : ""}">${esc(title)}</h1>
      <div class="row">${c ? clusterChip(c) : ""}${REVIEW}${extra}</div>
      ${c ? wording(c) : clusters().map((k) => wording(k.cluster)).join("")}</div>`;
  const noProgram = () => `<a class="back" href="/">← The directory</a><div class="empty-state">The reference farm is not deployed on this cluster.</div>`;

  // ------------------------------------------------------------------ the list

  let list = null; // { groups: [{ cluster, program, farms, mints, error }], demo }
  async function loadList() {
    const j = await getJson("/api/farms");
    const groups = [];
    for (const k of clusters()) {
      const c = k.cluster, g = { cluster: c, program: k.program, farms: [], mints: new Map(), error: j.errors?.[c] || null };
      try {
        await readClock(c);
        // the backend's scan names the addresses; each is read again, and kept only if it is a pinned program's farm
        const named = [...new Set(j.farms.filter((f) => (f.cluster || C().cluster) === c && M.isKey(f.address)).map((f) => f.address))], progs = FV.programsOf(pinOf(c));
        g.farms = (await accounts(named, c)).map((a, i) => ({ address: named[i], a })).filter((e) => e.a && progs.includes(e.a.owner))
          .map((e) => ({ address: e.address, superseded: e.a.owner !== k.program, f: (e.a.owner !== k.program ? F.legacy : F).decodeFarm(e.a.data) })).filter((e) => e.f);
        const vaults = await accounts(g.farms.flatMap((e) => [e.f.stakeVault, e.f.rewardVault]), c);
        g.farms.forEach((e, i) => { e.sv = vaults[2 * i] && F.decodeTokenAccount(vaults[2 * i].data); e.rv = vaults[2 * i + 1] && F.decodeTokenAccount(vaults[2 * i + 1].data); });
        const mintKeys = [...new Set(g.farms.flatMap((e) => [e.sv?.mint, e.rv?.mint]).filter(Boolean))], ms = await accounts(mintKeys, c);
        g.mints = new Map(mintKeys.map((m, i) => [m, mintOf(m, ms[i])]));
        g.farms.sort((a, b) => a.superseded - b.superseded || (b.address === j.demo) - (a.address === j.demo) || Number(b.f.end - a.f.end));
      } catch (e) { g.error = `the ${clusterName(c)} node did not answer: ${e.message}`; }
      groups.push(g);
    }
    list = { groups, demo: j.demo };
  }
  const uncheckedNote = (c) => (unchecked[c] ? `<div class="msg warn">The nodes this page asks directly did not answer (${esc(unchecked[c])}): what is shown was read through the backend and is not checked. Nothing is sent until the page can read the chain itself.</div>` : "");
  const status = (f, s) => (s == null ? "" : s < f.start ? "not started" : s >= f.end ? "ended" : "running");
  function renderList() {
    if (!clusters().length) { $("farm").innerHTML = noProgram(); return; }
    const flag = (m) => (m?.freezeAuthority ? ' <small class="bad">freeze authority</small>' : "") + (m?.riskyExtensions?.length ? ' <small class="bad">risky extension</small>' : m?.refusedExtensions?.length ? ' <small class="bad">extension not allowed</small>' : "");
    const row = (g) => (e) => {
      const c = g.cluster, sm = g.mints.get(e.sv?.mint), rm = g.mints.get(e.rv?.mint), st = status(e.f, slotNow(c));
      return `<tr><td><a href="${hrefOf(e.address, c)}"><code>${short(e.address)}</code></a>${e.address === list.demo ? ' <span class="chip">demo</span>' : ""}</td>
        <td>${esc(tokenName(e.sv?.mint, c))}${flag(sm)}</td><td>${esc(tokenName(e.rv?.mint, c))}${flag(rm)}</td>
        <td class="hide-s num">${rm?.decimals != null ? fmt(e.f.rate, rm.decimals) : esc(String(e.f.rate))} a slot</td><td class="num">${sm?.decimals != null ? fmt(e.f.total, sm.decimals, 2) : esc(String(e.f.total))}</td>
        <td><span class="${st === "running" ? "good" : "note"}">${st}</span><br><small class="note hide-s">ends ${when(e.f.end, c)}</small></td></tr>`;
    };
    const table = (g, farms) => `<table class="t"><thead><tr><th>farm</th><th>stake</th><th>reward</th><th class="hide-s">rate</th><th>staked</th><th>schedule</th></tr></thead><tbody>${farms.map(row(g)).join("")}</tbody></table>`;
    const group = (k) => {
      const c = k.cluster, g = list?.groups.find((y) => y.cluster === c);
      return `<div class="card panel"><h3><span class="tag">${isTest(c) ? "devnet · test" : "mainnet"}</span>Farms on <code>${short(k.program)}</code> ${clusterChip(c)}</h3>
          ${!g ? `<p class="note">Reading the chain…</p>` : g.farms.some((e) => !e.superseded) ? table(g, g.farms.filter((e) => !e.superseded))
            : `<p class="note">${g.error ? "" : "No farm is open on this program yet."}</p>`}
          ${g && g.farms.some((e) => e.superseded) ? `<details class="more" style="margin-top:4px"><summary style="color:var(--ink);font-size:16px">Farms on a superseded program <small style="color:var(--ink-3);font-weight:400">${g.farms.filter((e) => e.superseded).length}</small></summary><p class="note" style="margin:8px 0">An earlier program of the reference farm, frozen; positions there can still claim and exit.</p>${table(g, g.farms.filter((e) => e.superseded))}</details>` : ""}
          ${g?.error ? `<div class="msg warn">${esc(g.error)}. A farm can still be opened by its address: <code>/farms/&lt;farm address&gt;/${esc(c)}</code>.</div>` : ""}
          ${uncheckedNote(c)}
          <p class="note">Every account of the program that is a farm, read from ${esc(clusterName(c))}. Anyone can open one: a listing here says nothing about a farm's tokens${isTest(c) ? "" : ", and a token shown by its address is unverified"}. <a href="/p/${esc(k.program)}/${esc(c)}">What is proven about the program</a>.</p></div>`;
    };
    $("farm").innerHTML = `${head("Farms on the reference program", "/", "The directory", "", null)}
      <div class="bgrid"><div style="display:grid;gap:18px;min-width:0">
        ${clusters().map(group).join("")}
        <div class="card panel"><h3><span class="tag">before using it</span>What the program does and does not do</h3>${KNOW}</div></div>
        <div class="side"><div class="card panel"><h3><span class="tag">permissionless</span>Open a farm</h3>
          <p class="note">Any two token mints the program takes, a total of rewards, a start and a length in days, hours and minutes. The whole reward budget is deposited when the farm opens and can never be withdrawn by anyone.</p>
          ${clusters().map((k) => `<a class="go${isTest(k.cluster) && clusters().length > 1 ? " ghost" : ""}" style="display:grid;place-items:center;text-decoration:none" href="/farms/open${clusters().length > 1 ? `/${k.cluster}` : ""}">Open a farm${clusters().length > 1 ? ` on ${clusterName(k.cluster)}${isTest(k.cluster) ? " (test)" : ""}` : ""}</a>`).join("")}</div></div></div>`;
  }

  // ------------------------------------------------------------------ one farm

  let cur = null; // { address, f, sv, rv, stakeMint, rewardMint, positions: [{ address, p }], balances: { stake, reward, sol }, faucet }
  const posKey = (c, w) => `farm.positions.${c}.${w}`;
  /** `cluster` null: the address is looked for on each configured cluster, mainnet first. */
  async function loadFarm(address, cluster) {
    let r = null, c = cluster, lastError = null;
    const w = me();
    for (const k of cluster ? [cfgOf(cluster)].filter(Boolean) : clusters()) {
      // the positions to look at: what the backend's scan finds, and the ones this browser remembers having created
      // (a public node may refuse the scan); each is read from the chain and kept only if it is this wallet's here
      let scan = { positions: [] };
      if (w) scan = await getJson(`/api/farms/positions?owner=${w}&cluster=${k.cluster}`).catch(() => ({ positions: [], error: "the backend did not answer the scan for positions" }));
      const named = [...scan.positions.map((q) => q.address), ...store.get(posKey(k.cluster, w))].filter(M.isKey);
      try {
        r = await FV.readFarm({ read: (keys) => accounts(keys, k.cluster), pin: pinOf(k.cluster), address, wallet: w, positions: named });
        r.scanError = scan.error || null; c = k.cluster; break;
      } catch (e) { lastError = e; if (cluster && !/belongs to|no account|not a farm/.test(e.message)) throw e; }
    }
    if (!r) { cur = { address, cluster: cluster || null, missing: true, why: lastError?.message || null }; return; }
    await readClock(c); // (every read below names the farm's cluster: the page shown may have changed meanwhile)
    const next = { address, cluster: c, program: r.program, superseded: r.superseded, f: r.f, sv: r.sv, rv: r.rv, stakeMint: r.stakeMint, rewardMint: r.rewardMint, authority: r.authority,
      positions: r.positions, balances: r.wallet && { stake: r.wallet.stake, reward: r.wallet.reward, sol: r.wallet.lamports, stakeAta: r.wallet.stakeAta, rewardAta: r.wallet.rewardAta }, faucet: null, wallet: w, scanError: r.scanError };
    if (w && isTest(c) && cfgOf(c)?.faucet && C().farm?.faucet?.mint === r.sv.mint) next.faucet = await getJson(`/api/faucet?wallet=${w}`).catch(() => null);
    cur = next;
  }
  /** What a Claim landing now would pay the position, as the program computes it; null if it would fail. */
  const pendingNow = (q) => (cur && !cur.missing && q && slotNow(cur.cluster) != null ? (cur.superseded ? F.legacy : F).pending(cur.f, q.p, slotNow(cur.cluster)) : null);
  function renderFarm(address, cluster = null) {
    if (!clusters().length) { $("farm").innerHTML = noProgram(); return; }
    const back = ["/farms", "Farms on the reference program"];
    if (!cur || cur.address !== address) { $("farm").innerHTML = `${head(address, ...back, "", cluster)}<div class="empty-state">Reading the farm from the chain…</div>`; return; }
    if (cur.missing) { $("farm").innerHTML = `${head(address, ...back, "", cluster)}<div class="empty-state">This address is not a farm of the reference program${cluster ? ` <code>${short(prog(cluster))}</code> on ${esc(clusterName(cluster))}` : ` on ${clusters().map((k) => esc(clusterName(k.cluster))).join(" or ")}`}.${cur.why && !/belongs to|no account|not a farm/.test(cur.why) ? ` (${esc(cur.why)})` : ""}</div>`; return; }
    K = cur.cluster;
    const clock = clockOf();
    const { f, sv, rv, stakeMint: sm, rewardMint: rm } = cur, s = slotNow(), sd = sm.decimals ?? 0, rd = rm.decimals ?? 0;
    const budget = F.budget(f), released = F.released(f, s ?? f.start), st = status(f, s), q = cur.positions[0] || null;
    const perDay = BigInt(Math.round(86400 / clock.pace)) * f.rate;
    const mintFact = (m, what) => `<div><span>${what}</span><b>${esc(tokenName(m.address))} ${acct(m.address, "mint")}</b></div>
      ${m.program === "2022" ? `<div><span>its token program</span><b>${extLine(m)}</b></div>` : ""}
      <div><span>its freeze authority</span><b class="${m.freezeAuthority ? "bad" : "good"}">${m.freezeAuthority ? `${acct(m.freezeAuthority)}: it can freeze the vault` : "none"}</b></div>
      <div><span>its mint authority</span><b class="${m.mintAuthority ? "warn" : "good"}">${m.mintAuthority ? `${acct(m.mintAuthority)}: it can make more` : "none: fixed supply"}</b></div>`;
    const w = me(), bal = cur.balances;
    const posHtml = !w ? `<p class="note">Connect a wallet to see your position and to stake.</p><button class="go" id="fConnect" type="button">Connect a wallet</button>`
      : `<div class="facts"><div><span>Staked</span><b class="num">${q ? fmt(q.p.amount, sd) : "0"} ${esc(tokenName(sm.address))}</b></div>
          <div><span>Pending rewards</span><b class="num" id="fPending">–</b></div>
          <div><span>In your wallet</span><b class="num">${fmt(bal?.stake ?? 0n, sd)} ${esc(tokenName(sm.address))}</b></div>
          <div><span>Rewards in your wallet</span><b class="num">${fmt(bal?.reward ?? 0n, rd)} ${esc(tokenName(rm.address))}</b></div>
          ${q ? `<div><span>Position account</span><b>${acct(q.address)}</b></div>` : ""}</div>
        <p class="note" id="fPendingNote">Pending rewards are computed here the way the program computes them, for the slot the network is at now; a Claim pays what the program computes at the slot it lands in.</p>
        ${cur.positions.length > 1 ? `<p class="note">This wallet has ${cur.positions.length} positions in this farm; the largest is shown. The others: ${cur.positions.slice(1).map((o) => acct(o.address)).join(", ")}.</p>` : ""}
        ${cur.scanError ? "" : `<p class="note">Your position is found from the chain: the ${esc(clusterName(K))} program's accounts are searched for this wallet's, so it shows in any browser and at any address of this site.</p>`}
        ${cur.scanError ? `<p class="note">The ${esc(clusterName(K))} node did not answer the search for this wallet's positions, so only positions created in this browser are shown. One made elsewhere is still on chain, and still yours.</p>` : ""}
        ${bal && bal.sol < 5_000_000n ? (isTest() ? `<div class="msg warn">This wallet has almost no devnet SOL for fees and rent. Get some from <a href="https://faucet.solana.com" target="_blank" rel="noopener">faucet.solana.com</a> (devnet).</div>` : `<div class="msg warn">This wallet has almost no SOL for fees and rent.</div>`) : ""}
        <div class="field"><label for="fAmount">Stake ${esc(tokenName(sm.address))}${q ? "" : " (creates your position account: about 0.0016 SOL of rent, not returned)"}</label>
          <div class="topup"><input id="fAmount" inputmode="decimal" placeholder="0.0" autocomplete="off"><button id="fMax" type="button">max</button></div></div>
        <button class="go" id="fStake" type="button"${cur.superseded ? ' disabled title="This farm is on a superseded program: stake in a farm of the program in force"' : st === "ended" ? ' title="The schedule has ended: a stake earns nothing now"' : ""}>Stake</button>
        ${cur.superseded ? `<p class="note">New stakes are not taken here: this farm's program is superseded. Claim and exit work as before.</p>` : ""}
        <div class="frow"><button class="go ghost" id="fClaim" type="button"${q ? "" : " disabled"}>Claim</button><button class="go ghost" id="fClaimExit" type="button"${q ? "" : " disabled"}>Claim and exit</button></div>
        <button class="linkbtn bad" id="fExit" type="button"${q ? "" : " hidden"}>Exit only (forfeits unclaimed rewards)</button>
        <div id="fMsg"></div>
        ${cur.faucet ? `<hr class="rule"><h3><span class="tag">test tokens</span>Get test stake tokens</h3>
          <p class="note">${fmt(cur.faucet.amount, sd)} ${esc(tokenName(sm.address))} per wallet per day, minted to your wallet's token account (created first if it is not there: about 0.002 SOL of rent, yours). Devnet test tokens: they are worth nothing.</p>
          <button class="go ghost" id="fFaucet" type="button">Get test tokens</button><div id="fFaucetMsg">${faucetLine(cur.faucet)}</div>` : ""}`;
    const oldNote = cur.superseded ? `<div class="kindband" style="border-left-color:var(--warn);margin-bottom:18px"><div><b>This farm is on a superseded program.</b><p>The reference farm has a newer program (<code>${short(prog())}</code>); this farm's program <code>${short(cur.program)}</code> is frozen and still runs. A position here can claim and exit as before. <a href="/farms">The farms on the program in force</a>.</p></div></div>` : "";
    $("farm").innerHTML = `${head(address, ...back, (st ? `<span class="chip">${st}</span>` : "") + (cur.superseded ? '<span class="chip">superseded program</span>' : ""))}${oldNote}
      <div class="bgrid"><div style="display:grid;gap:18px;min-width:0">
        ${uncheckedNote(K)}
        <div class="card panel"><h3><span class="tag">read from the chain</span>The farm's terms</h3>
          <div class="facts">${mintFact(sm, "Stake token")}${mintFact(rm, "Reward token")}
            <div><span>Rate</span><b class="num">${fmt(f.rate, rd)} a slot <small class="note">(about ${fmt(perDay, rd, 2)} a day at the recent pace)</small></b></div>
            <div><span>Starts</span><b class="num">${when(f.start)} <small class="note">slot ${num(f.start)}</small></b></div>
            <div><span>Ends</span><b class="num">${when(f.end)} <small class="note">slot ${num(f.end)}</small></b></div>
            <div><span>Slot now</span><b class="num" id="fSlot">${s == null ? "–" : num(s)}</b></div>
            <div><span>Budget (deposited when it opened)</span><b class="num">${fmt(budget, rd)}</b></div>
            <div><span>Released by the schedule so far</span><b class="num" id="fReleased">${fmt(released, rd, 2)}</b></div>
            <div><span>Budget left to release</span><b class="num" id="fLeft">${fmt(budget - released, rd, 2)}</b></div>
            <div><span>Paid to stakers</span><b class="num">${fmt(f.paid, rd)}</b></div>
            <div><span>Total staked</span><b class="num">${fmt(f.total, sd)}</b></div>
            <div><span>Reward vault</span><b class="num">${fmt(rv.amount, rd)} ${acct(f.rewardVault, "account")}</b></div>
            <div><span>Stake vault</span><b class="num">${fmt(sv.amount, sd)} ${acct(f.stakeVault, "account")}</b></div>
            <div><span>Vault authority</span><b>${acct(cur.authority)}</b></div>
            <div><span>Farm account</span><b>${acct(address)}</b></div></div>
          <p class="note">The clock is the slot: the times are estimates at ${clock.pace.toFixed(2)} s a slot. Only the program can sign for the vault authority. Nothing above can be changed by anyone; there is no owner. <a href="/p/${esc(cur.program)}/${esc(K)}">What is proven about the program</a>.</p></div>
        <div class="card panel"><h3><span class="tag">before using it</span>What the program does and does not do</h3>${KNOW}</div>
        <div class="card panel"><h3><span class="tag">limits</span>What the program does not protect you from</h3>${NOT_PROTECTED}</div></div>
        <div class="side"><div class="card panel"><h3><span class="tag">you</span>Your position</h3>${posHtml}</div></div></div>`;
    tick();
    if (!w) { $("fConnect").onclick = askWallet; return; }
    const say = (cls, text) => { $("fMsg").innerHTML = text ? `<div class="msg ${cls}">${esc(text)}</div>` : ""; };
    // every transaction is built by farmverify.js from a read of the nodes asked directly, against what is shown
    const pin = pinOf(), shown = { program: cur.program, f: cur.f, stakeMint: sm.address, rewardMint: rm.address };
    // after a transaction: read again and show, unless the visitor has gone to another page meanwhile
    const here = () => { const [v, a] = x.route(); return v === "farm" && String(a).startsWith(address); };
    const c = K, after = async () => { await x.sleep(2500); if (!here()) return; await loadFarm(address, c); if (here()) renderFarm(address, c); else cur = null; };
    const built = async (p) => { try { return await p; } catch (e) { say("bad", e.message); throw e; } };
    $("fMax").onclick = () => { $("fAmount").value = fmt(bal?.stake ?? 0n, sd, sd).replace(/,/g, ""); };
    $("fStake").onclick = (e) => runButton(e.target, async () => {
      const amount = parse($("fAmount").value, sd);
      if (amount == null || amount <= 0n) return say("bad", `Enter an amount of ${tokenName(sm.address)} (at most ${sd} decimals).`);
      if (amount > (bal?.stake ?? 0n)) return say("bad", `This wallet holds ${fmt(bal?.stake ?? 0n, sd)} ${tokenName(sm.address)}.`);
      say("", "");
      const kp = q ? null : Keypair.generate(), position = q ? q.address : kp.publicKey.toBase58();
      const { ixs } = await built(FV.stakeTx({ read: direct(c), pin, address, wallet: w, position: q ? q.address : null, newPosition: q ? null : position, amount, shown }));
      if (kp) store.add(posKey(c, w), position); // remembered before it is sent: a position that was never made is simply not found
      await send(`Stake ${fmt(amount, sd)}`, ixs, kp ? [kp] : [], c);
      await after();
    });
    const posTx = (claim, exit) => built(FV.positionTx({ read: direct(c), pin, address, wallet: w, position: q.address, claim, exit, shown })).then((t) => t.ixs);
    $("fClaim").onclick = (e) => runButton(e.target, async () => { say("", ""); await send("Claim rewards", await posTx(true, false), [], c); await after(); });
    $("fClaimExit").onclick = (e) => runButton(e.target, async () => { say("", ""); await send("Claim and exit", await posTx(true, true), [], c); await after(); });
    $("fExit").onclick = (e) => runButton(e.target, async () => {
      const due = pendingNow(q);
      if (!confirm(`Exit only returns your stake (${fmt(q.p.amount, sd)} ${tokenName(sm.address)}).\n\nIt pays no rewards, and the rewards you have not claimed${due ? ` (about ${fmt(due, rd)} ${tokenName(rm.address)} now)` : ""} are forfeited for good.\n\nTo take both, cancel and use "Claim and exit".\n\nExit without claiming?`)) return;
      say("", ""); await send("Exit (stake only)", await posTx(false, true), [], c); await after();
    });
    if (cur.faucet) $("fFaucet").onclick = (e) => runButton(e.target, async () => {
      const out = (cls, text) => { $("fFaucetMsg").innerHTML = `<div class="msg ${cls}">${esc(text)}</div>`; };
      if (bal.stake == null) { out("", "Creating your token account for the test stake token…"); await send("Create your token account", (await built(FV.stakeAccountTx({ read: direct(c), pin, address, wallet: w, shown }))).ixs, [], c); }
      out("", "Asking the faucet…");
      const r = await fetch(`${x.api}/api/faucet`, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ wallet: w }), signal: AbortSignal.timeout(20000) });
      let j = await r.json().catch(() => ({}));
      if (!r.ok) return out("bad", j.error || `the backend answered ${r.status}`);
      for (let i = 0; i < 40 && j.last?.state === "queued"; i++) { out("", "The request is with the faucet: it mints within a few seconds…"); await x.sleep(2500); j = await getJson(`/api/faucet?wallet=${w}`).catch(() => j); }
      cur.faucet = j;
      if (j.last?.state === "sent") { toast("Test tokens sent", `${fmt(j.amount, sd)} ${tokenName(sm.address)}`, "ok", explorer("tx", j.last.signature)); await after(); }
      else $("fFaucetMsg").innerHTML = faucetLine(j);
    });
  }
  function faucetLine(j) {
    const l = j?.last;
    if (!l) return "";
    if (l.state === "sent") return `<p class="note">Sent ${date(l.at)} (<a href="${explorer("tx", l.signature)}" target="_blank" rel="noopener">transaction</a>). Next: ${date(j.next_at)}.</p>`;
    if (l.state === "failed") return `<div class="msg bad">${esc(l.error || "The faucet could not mint.")}</div>`;
    return `<p class="note">A request is waiting for the faucet.</p>`;
  }
  /** Each second: the slot the network is at (estimated between readings) and what a Claim would pay there. */
  function tick() {
    if (!cur || cur.missing || !$("fSlot")) return;
    const s = slotNow(cur.cluster), rd = cur.rewardMint.decimals ?? 0, q = cur.positions[0];
    if (s == null) return;
    $("fSlot").textContent = num(s);
    $("fReleased").textContent = fmt(F.released(cur.f, s), rd, 2);
    $("fLeft").textContent = fmt(F.budget(cur.f) - F.released(cur.f, s), rd, 2);
    if ($("fPending")) {
      const due = q ? pendingNow(q) : 0n;
      $("fPending").textContent = due === null ? "cannot be computed" : `${fmt(due, rd)} ${tokenName(cur.rewardMint.address, cur.cluster)}`;
      if (due === null) $("fPendingNote").textContent = "The program's arithmetic would refuse a Claim in this state, so no number is shown. An Exit does not depend on it.";
    }
  }
  setInterval(tick, 1000);

  // ------------------------------------------------------------------ open a farm

  const open = { stake: null, reward: null, mine: null };
  /** Three boxes for a length of time: days, hours, minutes. */
  const dhm = (id, d, h, m) => `<div class="dhm">${[["d", "days", d], ["h", "hours", h], ["m", "minutes", m]].map(([k, name, v]) =>
    `<label><input id="${id}${k}" inputmode="numeric" value="${v}" autocomplete="off" aria-label="${name}"><span>${name}</span></label>`).join("")}</div>`;
  /** The seconds three such boxes say, or null when one is not a whole number. */
  const secondsOf = (id) => { let t = 0; for (const [k, w] of [["d", 86400], ["h", 3600], ["m", 60]]) { const v = $(id + k).value.trim(); if (!/^\d{0,5}$/.test(v)) return null; t += Number(v || 0) * w; } return t; };
  const slotsIn = (seconds) => BigInt(Math.round(seconds / clockOf().pace));
  /** Does this cluster's farm program take Token-2022 mints? (the backend's config says; today's program does not) */
  const takes2022 = (c = K) => !!cfgOf(c)?.token2022; // (config.js's pin)
  function renderOpen(cluster) {
    if (!clusters().length) { $("farm").innerHTML = noProgram(); return; }
    K = cluster || clusters()[0].cluster;
    open.cluster = K;
    const d = cfgOf(K) || {}, kinds = takes2022() ? "SPL Token or Token-2022" : "SPL Token";
    $("farm").innerHTML = `${head(`Open a farm${clusters().length > 1 ? ` on ${clusterName(K)}` : ""}`, "/farms", "Farms on the reference program")}
      <div class="twocol"><div class="card panel">
        <h3><span class="tag">permissionless</span>A farm for any two ${kinds} mints</h3>
        ${isTest() ? "" : `<div class="msg warn"><b>Mainnet: real funds.</b> What you deposit as the budget is gone from your wallet for good. Check both addresses character by character: a token shown as "unverified" may carry any name.</div>`}
        <div class="field"><label for="oStake">Stake token (a mint's address: ${kinds})</label><input id="oStake" spellcheck="false" autocomplete="off" value="${esc(d.stake_mint || "")}"></div><div id="oStakeMsg"></div>
        <div class="field"><label for="oReward">Reward token (a mint's address; may be the same mint)</label><input id="oReward" spellcheck="false" autocomplete="off" value="${esc(d.stake_mint || "")}"></div><div id="oRewardMsg"></div>
        <div class="field"><label for="oTotal">Total rewards to hand out over the whole farm</label><input id="oTotal" inputmode="decimal" placeholder="1000" autocomplete="off"></div>
        <div class="field"><label for="oSd">Starts in (at least one minute from now)</label>${dhm("oS", 0, 0, 5)}</div>
        <div class="field"><label for="oLd">Runs for</label>${dhm("oL", 7, 0, 0)}</div>
        <div id="oSum"></div>
        <label class="check"><input type="checkbox" id="oOk"> <span>I understand that the whole budget is deposited now and can never be withdrawn by anyone, including me, and that nothing about the farm can be changed afterwards.</span></label>
        <button class="go" id="oGo" type="button">Open the farm</button><div id="oMsg"></div>
      </div>
      <div class="card panel"><h3><span class="tag">read this first</span>What opening a farm does</h3>
        <ul class="know">
          <li><b>The budget is deposited up front</b>: the total rewards (rounded down to a whole amount per slot) moves from your wallet into the farm's reward vault in the same transaction. It can never be withdrawn by anyone, including you.</li>
          <li><b>Nothing can be changed afterwards.</b> There is no owner, no pause, no fee, and no way to end a farm early or extend it.</li>
          <li><b>Rewards released while nobody is staked stay in the vault for ever.</b> If nobody stakes, the whole budget stays there.</li>
          <li><b>This transaction creates three accounts</b> (the farm and its two vault token accounts, about 0.006 SOL of rent in all). The rent is not returned: the program has no instruction to close them.</li>
          <li><b>The vaults belong to an address only the program can sign for</b>, derived from the farm's address. The form creates them empty, with no delegate and no close authority, as the program requires.</li>
          <li><b>Check the mints.</b> A freeze authority can freeze a vault, and stakers could then not exit; a mint authority can make more of a token. The form reads both and tells you. ${takes2022() ? "A Token-2022 mint is taken only if it carries nothing but metadata and group extensions; the form checks both mints against that rule, because the program checks the stake token only when someone first stakes." : "Token-2022 mints are refused by this program."}</li>
          <li><b>The clock is the slot.</b> The program counts slots, not seconds. The form turns your days, hours and minutes into slots at the network's recent pace, so the real start and end can drift from the times shown if the pace changes.</li>
        </ul><h3 style="margin-top:8px"><span class="tag">limits</span>What the program does not protect from</h3>${NOT_PROTECTED}${wording()}</div></div>`;
    const inputs = ["oStake", "oReward", "oTotal", "oSd", "oSh", "oSm", "oLd", "oLh", "oLm"];
    for (const i of inputs) $(i).oninput = () => { clearTimeout(open.t); open.t = setTimeout(checkOpen, 350); };
    $("oGo").onclick = (e) => runButton(e.target, sendOpen);
    checkOpen();
  }
  const mintLine = (m) => {
    if (!m) return "";
    if (!m.program) return `<div class="msg bad">Not a token mint on ${esc(clusterName(K))}.</div>`;
    const name = nameOf(m.address, K, cfgOf(K)), ext = extLine(m);
    if (m.program === "2022" && !takes2022()) return `<div class="msg bad">A Token-2022 mint: this farm program refuses it. SPL Token mints only. ${ext}</div>`;
    if (m.refusedExtensions?.length) return `<div class="msg bad"><b>The farm program refuses this mint</b> (its error 7): ${ext} A farm opened with it as the stake token could never be staked in, and its budget would be stuck.</div>`;
    const bad = m.freezeAuthority || m.riskyExtensions.length;
    return `<div class="msg ${bad ? "bad" : m.mintAuthority || !name[1] ? "warn" : "ok"}">${name[1] ? `<b>${esc(name[0])}</b>. ` : isTest() ? "" : "<b>Unverified token</b>: this page does not know this mint; go by its address. "}${m.decimals} decimals. ${m.freezeAuthority ? `<b>Freeze authority ${esc(short(m.freezeAuthority))}</b>: it can freeze the farm's vault at any time, and stakers could then not exit. ` : "No freeze authority. "}${m.mintAuthority ? `Mint authority ${esc(short(m.mintAuthority))}: it can make more of this token.` : "No mint authority: the supply is fixed."}${ext ? ` ${ext}` : ""}</div>`;
  };
  async function checkOpen() {
    if (!$("oStake")) return null;
    K = open.cluster;
    // Only the newest check writes to the page: an older one, slower to hear from the chain, would put back what it read before.
    const seq = (open.seq = (open.seq || 0) + 1), put = (id) => (seq === open.seq && $(id)) || {};
    const sk = $("oStake").value.trim(), rk = $("oReward").value.trim();
    const got = async (k) => (M.isKey(k) ? mintOf(k, (await accounts([k]))[0]) : null);
    try { [open.stake, open.reward] = await Promise.all([got(sk), got(rk)]); await readClock(); } catch (e) { put("oSum").innerHTML = `<div class="msg bad">${esc(e.message)}</div>`; return null; }
    if (seq !== open.seq || !$("oTotal")) return null; // (a newer check is on its way, or the form is gone)
    K = open.cluster;
    put("oStakeMsg").innerHTML = sk ? (open.stake ? mintLine(open.stake) : `<div class="msg bad">Not an address.</div>`) : "";
    put("oRewardMsg").innerHTML = rk ? (open.reward ? mintLine(open.reward) : `<div class="msg bad">Not an address.</div>`) : "";
    // the program's rule for a mint, checked here for BOTH mints: Open itself never sees the stake mint, so a farm
    // whose stake token the program refuses would open, take the budget, and never accept a stake
    const takes = (m) => m?.program === "spl" || (m?.program === "2022" && takes2022() && !m.refusedExtensions.length);
    const rm = open.reward, okMints = takes(open.stake) && takes(rm);
    const total = okMints ? parse($("oTotal").value, rm.decimals) : null, fromS = secondsOf("oS"), lenS = secondsOf("oL");
    const from = fromS == null ? null : slotsIn(fromS), len = lenS == null ? null : slotsIn(lenS), rate = total != null && len != null && len > 0n ? total / len : null;
    let plan = null, why = "";
    if (!okMints) why = "";
    else if (total == null || total <= 0n) why = `Enter the total rewards (at most ${rm.decimals} decimals, more than 0).`;
    else if (from == null || len == null) why = "Enter the start and the length as whole days, hours and minutes.";
    else if (fromS < 60) why = "The start must be at least one minute from now, so that it is not in the past when the transaction lands.";
    else if (len <= 0n) why = "The farm must run for at least a minute.";
    else if (rate <= 0n) why = `The total is too small for this length: it comes to less than the smallest unit of the token per slot (${num(len)} slots). Raise the total or shorten the farm.`;
    else if (rate * len > F.U64_MAX) why = "The budget does not fit in 64 bits: lower the total.";
    else {
      const budget = rate * len, w = me();
      let have = null;
      if (w) { const [a] = await accounts([F.ata(w, rm.address, rm.tokenProgram)]); have = tokOf(a, rm)?.amount ?? 0n; }
      plan = { rate, from, len, budget, have };
      const start = slotNow() + from;
      put("oSum").innerHTML = `<div class="facts"><div><span>Budget to deposit now</span><b class="num">${fmt(budget, rm.decimals)} ${esc(tokenName(rm.address))}</b></div>
        ${have != null ? `<div><span>In your wallet</span><b class="num ${have < budget ? "bad" : ""}">${fmt(have, rm.decimals)}</b></div>` : ""}
        <div><span>Rate</span><b class="num">${fmt(rate, rm.decimals)} a slot <small class="note">(${num(len)} slots at ${clockOf().pace.toFixed(2)} s a slot)</small></b></div>
        <div><span>Starts</span><b class="num">${when(start)} <small class="note">slot ${num(start)}</small></b></div>
        <div><span>Ends</span><b class="num">${when(start + len)} <small class="note">slot ${num(start + len)}</small></b></div>
</div>
        ${budget < total ? `<p class="note">The budget is ${fmt(total - budget, rm.decimals, rm.decimals)} under your total because the program pays a whole number of the token's smallest units (${rm.decimals} decimals) per slot.</p>` : ""}
        ${have != null && have < budget ? `<div class="msg bad">This wallet does not hold the budget.</div>` : ""}`;
    }
    if (!plan) put("oSum").innerHTML = why ? `<div class="msg">${esc(why)}</div>` : "";
    return plan;
  }
  async function sendOpen() {
    const say = (cls, text) => { $("oMsg").innerHTML = `<div class="msg ${cls}">${esc(text)}</div>`; };
    const w = me();
    if (!w) { askWallet(); return; }
    const plan = await checkOpen();
    K = open.cluster;
    if (!plan) return say("bad", "Fill in the two mints, the rate, the start and the length first.");
    if (plan.have != null && plan.have < plan.budget) return say("bad", "This wallet does not hold the budget.");
    if (!$("oOk").checked) return say("bad", "Tick the box: the budget cannot be taken back.");
    const sm = open.stake, rm = open.reward;
    if (sm.refusedExtensions?.length || rm.refusedExtensions?.length) return say("bad", "The farm program refuses one of these mints (an extension it does not allow).");
    if ((sm.mintAuthority || rm.mintAuthority) && !confirm(`${sm.mintAuthority ? "The stake token" : "The reward token"} has a mint authority: it can make more of the token at any time.\n\nOpen the farm anyway?`)) return;
    if (!isTest() && !confirm(`This is mainnet. ${fmt(plan.budget, rm.decimals)} ${tokenName(rm.address)} will leave your wallet now and can never be withdrawn by anyone, including you.\n\nOpen the farm?`)) return;
    if ((sm.freezeAuthority || rm.freezeAuthority) && !confirm(`${sm.freezeAuthority ? "The stake token" : "The reward token"} has a freeze authority. It can freeze the farm's vault at any time; stakers could then not exit, and no one could undo it.\n\nOpen the farm anyway?`)) return;
    K = open.cluster;
    const farm = Keypair.generate(), sv = Keypair.generate(), rv = Keypair.generate(), k = (p) => p.publicKey.toBase58(), c = K;
    say("", "");
    // built from the nodes asked directly: the pinned program in force, the two mints as read, the slot they give
    let t;
    try { t = await FV.openTx({ read: direct(c), clock: x.clockOn(c), pin: pinOf(c), funder: w, stakeMint: sm.address, rewardMint: rm.address, farm: k(farm), stakeVault: k(sv), rewardVault: k(rv), rate: plan.rate, from: plan.from, len: plan.len, pace: clockOf(c).pace }); }
    catch (e) { return say("bad", e.message); }
    await send("Open the farm", t.ixs, [farm, sv, rv], c);
    list = null;
    x.go(hrefOf(k(farm), c));
  }

  // ------------------------------------------------------------------ the route

  /** `/farms`, `/farms/<a farm program's address>`: the list; `/farms/open[/<cluster>]`: the form;
   * `/farms/<address>[/<cluster>]`: one farm. */
  async function show(arg, force = false) {
    if (!clusters().length) { $("farm").innerHTML = noProgram(); return; }
    const r = parseRoute(arg, clusters());
    if (r.view === "bad") { $("farm").innerHTML = `${head("Not a farm", "/farms", "Farms on the reference program", "", null)}<div class="empty-state">That is not a farm's address${String(arg).includes("/") ? " on a cluster the reference farm is on" : ""}.</div>`; return; }
    // the form is drawn once for its address: a wallet connecting meanwhile (which routes again) leaves what was typed
    if (r.view === "open") { if (!$("oStake") || (force === "nav" && open.arg !== arg)) renderOpen(r.cluster); else if (force === "nav") checkOpen(); open.arg = arg; return; }
    // what was read is shown only if the visitor is still on the page it was read for
    const still = () => { const [v, a] = x.route(); return v === "farm" && (a || "") === (arg || ""); };
    if (r.view === "list") { if (!list) renderList(); if (!list || force) { await loadList(); } if (still()) renderList(); return; }
    if (!cur || cur.address !== r.address) { cur = null; renderFarm(r.address, r.cluster); }
    // while a form of the farm's page has the visitor's attention, a timed refresh leaves it alone
    if (force === true && cur && !cur.missing && (document.activeElement?.id === "fAmount" || $("fAmount")?.value)) { await readClock(cur.cluster).catch(() => {}); return; }
    if (!cur || force || cur.wallet !== me()) await loadFarm(r.address, r.cluster);
    if (still()) renderFarm(r.address, r.cluster);
  }
  /** The cluster(s) the page now shown is about, for the header: a farm's or the open form's own; the list's all. */
  const shown = (arg) => { const r = parseRoute(arg, clusters()); return (r.view === "farm" ? (cur && !cur.missing && cur.address === r.address ? cur.cluster : r.cluster) : r.view === "open" ? r.cluster || clusters()[0]?.cluster : null) || clusters().map((k) => k.cluster).join(" · ") || null; };
  return { show, shown, explainError: (code) => F.FARM_ERRORS[code] || null, clusters };
}
