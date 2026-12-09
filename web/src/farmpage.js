// The reference farm's app (DESIGN.md §9.10): `#farm` lists the farms opened on the reference farm program,
// `#farm/<farm address>` is one farm (its terms read from the chain, the connected wallet's position, pending rewards
// computed as the program computes them, Stake, Claim, Claim and exit, Exit), `#farm/open` opens a farm. Every
// transaction is built here with farm.js and signed by the visitor's wallet; nothing is held for anyone.
// Devnet beta: test tokens only. The program is under review.
import { Keypair } from "@solana/web3.js";
import * as M from "./market.js";
import * as F from "./farm.js";

export function farmPage(x) {
  const { $, esc, getJson, rawRpc, send, toast, askWallet, runButton, short, date, span } = x;
  const C = () => x.config(), me = () => x.user()?.toBase58() ?? null;
  const prog = () => C().farm?.program || null;
  const b64 = (s) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0));
  const num = (n) => Number(n).toLocaleString("en-US");
  const explorer = (kind, id) => `https://solscan.io/${kind}/${id}?cluster=devnet`;
  const acct = (a, text) => (a ? `<a href="${explorer("account", a)}" target="_blank" rel="noopener"><code>${esc(text || short(a))}</code></a>` : "–");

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
  /** What this page calls a mint: the two test tokens by name, anything else by its address. */
  const tokenName = (mint) => (mint && mint === C().farm?.stake_mint ? "test stake token" : mint && mint === C().farm?.reward_mint ? "test reward token" : mint ? short(mint) : "–");

  // ---- the chain's clock: the slot, read every few seconds and run forward in between at the network's recent pace ----
  const clock = { slot: null, at: 0, pace: 0.4 };
  async function readClock() {
    const slot = await rawRpc("getSlot", [{ commitment: "confirmed" }]);
    clock.slot = BigInt(slot); clock.at = Date.now();
    if (!clock.paced) {
      clock.paced = true;
      try { const s = await rawRpc("getRecentPerformanceSamples", [4]); const n = s.reduce((a, r) => a + r.numSlots, 0), t = s.reduce((a, r) => a + r.samplePeriodSecs, 0); if (n > 0 && t > 0) clock.pace = t / n; } catch {}
    }
  }
  const slotNow = () => (clock.slot == null ? null : clock.slot + BigInt(Math.floor((Date.now() - clock.at) / 1000 / clock.pace)));
  /** The time a slot falls at, estimated from the slot now and the recent pace (unix seconds). */
  const timeOf = (slot) => (clock.slot == null ? null : Math.floor(clock.at / 1000 + Number(BigInt(slot) - clock.slot) * clock.pace));
  const when = (slot) => { const t = timeOf(slot); return t == null ? "" : `about ${date(t)}`; };

  async function accounts(keys) {
    const out = [];
    for (let i = 0; i < keys.length; i += 100) out.push(...(await rawRpc("getMultipleAccounts", [keys.slice(i, i + 100), { encoding: "base64", commitment: "confirmed" }])).value);
    return out.map((a) => (a ? { owner: a.owner, lamports: a.lamports, data: b64(a.data[0]) } : null));
  }
  /** A mint as this page needs it: { address, program: "spl" | "2022" | null, decimals, freezeAuthority, mintAuthority }. */
  function mintOf(address, a) {
    if (!a || (a.owner !== M.TOKEN && a.owner !== M.TOKEN_2022)) return { address, program: null };
    const m = F.decodeMint(a.data);
    return m && m.initialized ? { address, program: a.owner === M.TOKEN ? "spl" : "2022", ...m } : { address, program: null };
  }

  const WORDING = `<div class="kindband" style="border-left-color:var(--warn)"><div><b>Devnet beta, test tokens only. The farm program is under review.</b>
    <p>The standard's seven properties are proven of its Lean source so far; the proof that the deployed bytes do what that source says is in progress, so today the compiled program is tested, not proven. Nothing here has any value: the tokens are devnet test tokens.</p></div></div>`;
  const KNOW = `<ul class="know">
    <li><b>The clock is the slot.</b> Rewards are paid per slot, not per second; every time on this page is an estimate from the network's recent pace.</li>
    <li><b>Exit returns your stake only.</b> Rewards you have not claimed are forfeited by an Exit. "Claim and exit" sends a Claim and then an Exit in one transaction.</li>
    <li><b>There is no partial withdrawal.</b> To take part of a stake out: exit, then stake what should stay.</li>
    <li><b>Rewards released while nobody is staked belong to nobody.</b> They stay in the reward vault for ever, as does what rounding leaves.</li>
    <li><b>The budget cannot be taken back.</b> Whoever opens a farm deposits the whole reward budget, and no one, the opener included, can ever withdraw it or change the farm.</li>
    <li><b>Rent is not returned.</b> A position is an account you create (about 0.0016 SOL) and a farm likewise; the program has no instruction to close them.</li>
    <li><b>The tokens keep their own powers.</b> A mint's freeze authority can freeze a vault or your account (an exit then fails), and a mint authority can make more of a token. SPL Token only: Token-2022 mints are refused.</li>
  </ul>`;
  const head = (title, backHref, backText, extra = "") => `<a class="back" href="${backHref}">← ${backText}</a>
    <div class="bhead"><h1 class="${title.length > 30 ? "addr" : ""}">${esc(title)}</h1>
      <div class="row"><span class="chip" title="Devnet: test tokens only">devnet beta · test tokens only</span><span class="chip" style="box-shadow:inset 0 0 0 1.5px var(--warn);background:transparent;color:var(--warn-ink)">under review</span>${extra}</div>
      ${WORDING}</div>`;
  const noProgram = () => `<a class="back" href="#">← The directory</a><div class="empty-state">The reference farm is not deployed on this cluster.</div>`;

  // ------------------------------------------------------------------ the list

  let list = null;
  async function loadList() {
    const j = await getJson("/api/farms");
    await readClock();
    const farms = j.farms.map((f) => ({ address: f.address, f: F.decodeFarm(b64(f.data)) })).filter((e) => e.f);
    const vaults = await accounts(farms.flatMap((e) => [e.f.stakeVault, e.f.rewardVault]));
    farms.forEach((e, i) => { e.sv = vaults[2 * i] && F.decodeTokenAccount(vaults[2 * i].data); e.rv = vaults[2 * i + 1] && F.decodeTokenAccount(vaults[2 * i + 1].data); });
    const mintKeys = [...new Set(farms.flatMap((e) => [e.sv?.mint, e.rv?.mint]).filter(Boolean))], ms = await accounts(mintKeys);
    const mints = new Map(mintKeys.map((k, i) => [k, mintOf(k, ms[i])]));
    farms.sort((a, b) => (b.address === j.demo) - (a.address === j.demo) || Number(b.f.end - a.f.end));
    list = { farms, mints, demo: j.demo, error: j.error };
  }
  const status = (f, s) => (s == null ? "" : s < f.start ? "not started" : s >= f.end ? "ended" : "running");
  function renderList() {
    if (!prog()) { $("farm").innerHTML = noProgram(); return; }
    const s = slotNow();
    const row = (e) => {
      const sm = list.mints.get(e.sv?.mint), rm = list.mints.get(e.rv?.mint), st = status(e.f, s);
      return `<tr><td><a href="#farm/${esc(e.address)}"><code>${short(e.address)}</code></a>${e.address === list.demo ? ' <span class="chip">demo</span>' : ""}</td>
        <td>${esc(tokenName(e.sv?.mint))}${sm?.freezeAuthority ? ' <small class="bad">freeze authority</small>' : ""}</td><td>${esc(tokenName(e.rv?.mint))}${rm?.freezeAuthority ? ' <small class="bad">freeze authority</small>' : ""}</td>
        <td class="hide-s num">${rm?.decimals != null ? fmt(e.f.rate, rm.decimals) : esc(String(e.f.rate))} a slot</td><td class="num">${sm?.decimals != null ? fmt(e.f.total, sm.decimals, 2) : esc(String(e.f.total))}</td>
        <td><span class="${st === "running" ? "good" : "note"}">${st}</span><br><small class="note hide-s">ends ${when(e.f.end)}</small></td></tr>`;
    };
    $("farm").innerHTML = `${head("Farms on the reference program", "#", "The directory")}
      <div class="bgrid"><div style="display:grid;gap:18px;min-width:0">
        <div class="card panel"><h3><span class="tag">farms</span>Opened on <code>${short(prog())}</code></h3>
          ${!list ? `<p class="note">Reading the chain…</p>` : list.farms.length ? `<table class="t"><thead><tr><th>farm</th><th>stake</th><th>reward</th><th class="hide-s">rate</th><th>staked</th><th>schedule</th></tr></thead><tbody>${list.farms.map(row).join("")}</tbody></table>`
            : `<p class="note">${list.error ? esc(list.error) : "No farm is open on this program yet."}</p>`}
          <p class="note">Every account of the program that is a farm, read from the chain. Anyone can open one: a listing here says nothing about a farm's tokens. <a href="#p/${esc(prog())}/devnet">What is proven about the program</a>.</p></div>
        <div class="card panel"><h3><span class="tag">before using it</span>What the program does and does not do</h3>${KNOW}</div></div>
        <div class="side"><div class="card panel"><h3><span class="tag">permissionless</span>Open a farm</h3>
          <p class="note">Any two SPL Token mints, a total of rewards, a start and a length in days, hours and minutes. The whole reward budget is deposited when the farm opens and can never be withdrawn by anyone.</p>
          <a class="go" style="display:grid;place-items:center;text-decoration:none" href="#farm/open">Open a farm</a></div></div></div>`;
  }

  // ------------------------------------------------------------------ one farm

  let cur = null; // { address, f, sv, rv, stakeMint, rewardMint, positions: [{ address, p }], balances: { stake, reward, sol }, faucet }
  async function loadFarm(address) {
    await readClock();
    const [a] = await accounts([address]);
    const f = a && a.owner === prog() ? F.decodeFarm(a.data) : null;
    if (!f) { cur = { address, missing: true }; return; }
    const [sva, rva] = await accounts([f.stakeVault, f.rewardVault]);
    const sv = sva && F.decodeTokenAccount(sva.data), rv = rva && F.decodeTokenAccount(rva.data);
    const [sm, rm] = await accounts([sv.mint, rv.mint]);
    const next = { address, f, sv, rv, stakeMint: mintOf(sv.mint, sm), rewardMint: mintOf(rv.mint, rm), authority: F.authorityOf(address, f.bump, prog()), positions: [], balances: null, faucet: null, wallet: me() };
    if (me()) {
      const w = me(), sAta = F.ata(w, sv.mint), rAta = F.ata(w, rv.mint);
      const [pos, [sa, ra], sol] = await Promise.all([getJson(`/api/farms/positions?owner=${w}`).catch(() => ({ positions: [] })), accounts([sAta, rAta]), rawRpc("getBalance", [w, { commitment: "confirmed" }])]);
      next.positions = pos.positions.map((q) => ({ address: q.address, p: F.decodePosition(b64(q.data)) })).filter((q) => q.p && q.p.farm === address && q.p.owner === w).sort((p, q) => Number(q.p.amount - p.p.amount));
      const tok = (acc) => (acc && acc.owner === M.TOKEN ? F.decodeTokenAccount(acc.data) : null);
      next.balances = { stake: tok(sa)?.amount ?? null, reward: tok(ra)?.amount ?? null, sol: BigInt(sol.value), stakeAta: sAta, rewardAta: rAta };
      if (C().farm?.faucet?.mint === sv.mint) next.faucet = await getJson(`/api/faucet?wallet=${w}`).catch(() => null);
    }
    cur = next;
  }
  /** What a Claim landing now would pay the position, as the program computes it; null if it would fail. */
  const pendingNow = (q) => (cur && q && slotNow() != null ? F.pending(cur.f, q.p, slotNow()) : null);
  function renderFarm(address) {
    if (!prog()) { $("farm").innerHTML = noProgram(); return; }
    const back = ["#farm", "Farms on the reference program"];
    if (!cur || cur.address !== address) { $("farm").innerHTML = `${head(address, ...back)}<div class="empty-state">Reading the farm from the chain…</div>`; return; }
    if (cur.missing) { $("farm").innerHTML = `${head(address, ...back)}<div class="empty-state">This address is not a farm of the reference program <code>${short(prog())}</code> on devnet.</div>`; return; }
    const { f, sv, rv, stakeMint: sm, rewardMint: rm } = cur, s = slotNow(), sd = sm.decimals ?? 0, rd = rm.decimals ?? 0;
    const budget = F.budget(f), released = F.released(f, s ?? f.start), st = status(f, s), q = cur.positions[0] || null;
    const perDay = BigInt(Math.round(86400 / clock.pace)) * f.rate;
    const mintFact = (m, what) => `<div><span>${what}</span><b>${esc(tokenName(m.address))} ${acct(m.address, "mint")}</b></div>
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
        ${bal && bal.sol < 5_000_000n ? `<div class="msg warn">This wallet has almost no devnet SOL for fees and rent. Get some from <a href="https://faucet.solana.com" target="_blank" rel="noopener">faucet.solana.com</a> (devnet).</div>` : ""}
        <div class="field"><label for="fAmount">Stake ${esc(tokenName(sm.address))}${q ? "" : " (creates your position account: about 0.0016 SOL of rent, not returned)"}</label>
          <div class="topup"><input id="fAmount" inputmode="decimal" placeholder="0.0" autocomplete="off"><button id="fMax" type="button">max</button></div></div>
        <button class="go" id="fStake" type="button"${st === "ended" ? ' title="The schedule has ended: a stake earns nothing now"' : ""}>Stake</button>
        <div class="frow"><button class="go ghost" id="fClaim" type="button"${q ? "" : " disabled"}>Claim</button><button class="go ghost" id="fClaimExit" type="button"${q ? "" : " disabled"}>Claim and exit</button></div>
        <button class="linkbtn bad" id="fExit" type="button"${q ? "" : " hidden"}>Exit only (forfeits unclaimed rewards)</button>
        <div id="fMsg"></div>
        ${cur.faucet ? `<hr class="rule"><h3><span class="tag">test tokens</span>Get test stake tokens</h3>
          <p class="note">${fmt(cur.faucet.amount, sd)} ${esc(tokenName(sm.address))} per wallet per day, minted to your wallet's token account (created first if it is not there: about 0.002 SOL of rent, yours). Devnet test tokens: they are worth nothing.</p>
          <button class="go ghost" id="fFaucet" type="button">Get test tokens</button><div id="fFaucetMsg">${faucetLine(cur.faucet)}</div>` : ""}`;
    $("farm").innerHTML = `${head(address, ...back, st ? `<span class="chip">${st}</span>` : "")}
      <div class="bgrid"><div style="display:grid;gap:18px;min-width:0">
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
          <p class="note">The clock is the slot: the times are estimates at ${clock.pace.toFixed(2)} s a slot. Only the program can sign for the vault authority. Nothing above can be changed by anyone; there is no owner. <a href="#p/${esc(prog())}/devnet">What is proven about the program</a>.</p></div>
        <div class="card panel"><h3><span class="tag">before using it</span>What the program does and does not do</h3>${KNOW}</div></div>
        <div class="side"><div class="card panel"><h3><span class="tag">you</span>Your position</h3>${posHtml}</div></div></div>`;
    tick();
    if (!w) { $("fConnect").onclick = askWallet; return; }
    const say = (cls, text) => { $("fMsg").innerHTML = text ? `<div class="msg ${cls}">${esc(text)}</div>` : ""; };
    const base = { program: prog(), farm: address, user: w, authority: cur.authority };
    const after = async () => { await x.sleep(2500); await loadFarm(address); renderFarm(address); };
    $("fMax").onclick = () => { $("fAmount").value = fmt(bal?.stake ?? 0n, sd, sd).replace(/,/g, ""); };
    $("fStake").onclick = (e) => runButton(e.target, async () => {
      const amount = parse($("fAmount").value, sd);
      if (amount == null || amount <= 0n) return say("bad", `Enter an amount of ${tokenName(sm.address)} (at most ${sd} decimals).`);
      if (amount > (bal?.stake ?? 0n)) return say("bad", `This wallet holds ${fmt(bal?.stake ?? 0n, sd)} ${tokenName(sm.address)}.`);
      say("", "");
      const kp = q ? null : Keypair.generate(), position = q ? q.address : kp.publicKey.toBase58();
      const ixs = [...(q ? [] : [F.createAccount({ from: w, to: position, space: F.POS_SIZE, owner: prog() })]),
        F.stake({ ...base, position, userToken: bal.stakeAta, stakeVault: f.stakeVault, stakeMint: sm.address, amount, newPosition: !q })];
      await send(`Stake ${fmt(amount, sd)}`, ixs, kp ? [kp] : []);
      await after();
    });
    const claimIxs = () => [F.createAta({ payer: w, owner: w, mint: rm.address }), F.claim({ ...base, position: q.address, userToken: bal.rewardAta, rewardVault: f.rewardVault, rewardMint: rm.address })];
    const exitIxs = () => [F.createAta({ payer: w, owner: w, mint: sm.address }), F.exit({ ...base, position: q.address, userToken: bal.stakeAta, stakeVault: f.stakeVault, stakeMint: sm.address })];
    $("fClaim").onclick = (e) => runButton(e.target, async () => { say("", ""); await send("Claim rewards", claimIxs()); await after(); });
    $("fClaimExit").onclick = (e) => runButton(e.target, async () => { say("", ""); const c = claimIxs(), o = exitIxs(); await send("Claim and exit", [c[0], o[0], c[1], o[1]]); await after(); });
    $("fExit").onclick = (e) => runButton(e.target, async () => {
      const due = pendingNow(q);
      if (!confirm(`Exit only returns your stake (${fmt(q.p.amount, sd)} ${tokenName(sm.address)}).\n\nIt pays no rewards, and the rewards you have not claimed${due ? ` (about ${fmt(due, rd)} ${tokenName(rm.address)} now)` : ""} are forfeited for good.\n\nTo take both, cancel and use "Claim and exit".\n\nExit without claiming?`)) return;
      say("", ""); await send("Exit (stake only)", exitIxs()); await after();
    });
    if (cur.faucet) $("fFaucet").onclick = (e) => runButton(e.target, async () => {
      const out = (cls, text) => { $("fFaucetMsg").innerHTML = `<div class="msg ${cls}">${esc(text)}</div>`; };
      if (bal.stake == null) { out("", "Creating your token account for the test stake token…"); await send("Create your token account", [F.createAta({ payer: w, owner: w, mint: sm.address })]); }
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
    const s = slotNow(), rd = cur.rewardMint.decimals ?? 0, q = cur.positions[0];
    if (s == null) return;
    $("fSlot").textContent = num(s);
    $("fReleased").textContent = fmt(F.released(cur.f, s), rd, 2);
    $("fLeft").textContent = fmt(F.budget(cur.f) - F.released(cur.f, s), rd, 2);
    if ($("fPending")) {
      const due = q ? pendingNow(q) : 0n;
      $("fPending").textContent = due === null ? "cannot be computed" : `${fmt(due, rd)} ${tokenName(cur.rewardMint.address)}`;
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
  const slotsIn = (seconds) => BigInt(Math.round(seconds / clock.pace));
  function renderOpen() {
    if (!prog()) { $("farm").innerHTML = noProgram(); return; }
    const d = C().farm || {};
    $("farm").innerHTML = `${head("Open a farm", "#farm", "Farms on the reference program")}
      <div class="twocol"><div class="card panel">
        <h3><span class="tag">permissionless</span>A farm for any two SPL Token mints</h3>
        <div class="field"><label for="oStake">Stake token (an SPL Token mint's address)</label><input id="oStake" spellcheck="false" autocomplete="off" value="${esc(d.stake_mint || "")}"></div><div id="oStakeMsg"></div>
        <div class="field"><label for="oReward">Reward token (an SPL Token mint's address; may be the same mint)</label><input id="oReward" spellcheck="false" autocomplete="off" value="${esc(d.stake_mint || "")}"></div><div id="oRewardMsg"></div>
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
          <li><b>Check the mints.</b> A freeze authority can freeze a vault, and stakers could then not exit; a mint authority can make more of a token. The form reads both and tells you. Token-2022 mints are refused by the program.</li>
          <li><b>The clock is the slot.</b> The program counts slots, not seconds. The form turns your days, hours and minutes into slots at the network's recent pace, so the real start and end can drift from the times shown if the pace changes.</li>
        </ul>${WORDING}</div></div>`;
    const inputs = ["oStake", "oReward", "oTotal", "oSd", "oSh", "oSm", "oLd", "oLh", "oLm"];
    for (const i of inputs) $(i).oninput = () => { clearTimeout(open.t); open.t = setTimeout(checkOpen, 350); };
    $("oGo").onclick = (e) => runButton(e.target, sendOpen);
    checkOpen();
  }
  const mintLine = (m) => !m ? "" : !m.program ? `<div class="msg bad">Not an SPL Token mint on devnet.</div>` : m.program === "2022" ? `<div class="msg bad">A Token-2022 mint: the farm program refuses it. SPL Token mints only.</div>`
    : `<div class="msg ${m.freezeAuthority ? "bad" : m.mintAuthority ? "warn" : "ok"}">${m.decimals} decimals. ${m.freezeAuthority ? `<b>Freeze authority ${esc(short(m.freezeAuthority))}</b>: it can freeze the farm's vault at any time, and stakers could then not exit. ` : "No freeze authority. "}${m.mintAuthority ? `Mint authority ${esc(short(m.mintAuthority))}: it can make more of this token.` : "No mint authority: the supply is fixed."}</div>`;
  async function checkOpen() {
    if (!$("oStake")) return null;
    // Only the newest check writes to the page: an older one, slower to hear from the chain, would put back what it read before.
    const seq = (open.seq = (open.seq || 0) + 1), put = (id) => (seq === open.seq && $(id)) || {};
    const sk = $("oStake").value.trim(), rk = $("oReward").value.trim();
    const got = async (k) => (M.isKey(k) ? mintOf(k, (await accounts([k]))[0]) : null);
    try { [open.stake, open.reward] = await Promise.all([got(sk), got(rk)]); await readClock(); } catch (e) { put("oSum").innerHTML = `<div class="msg bad">${esc(e.message)}</div>`; return null; }
    put("oStakeMsg").innerHTML = sk ? (open.stake ? mintLine(open.stake) : `<div class="msg bad">Not an address.</div>`) : "";
    put("oRewardMsg").innerHTML = rk ? (open.reward ? mintLine(open.reward) : `<div class="msg bad">Not an address.</div>`) : "";
    const rm = open.reward, okMints = open.stake?.program === "spl" && rm?.program === "spl";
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
      if (w) { const [a] = await accounts([F.ata(w, rm.address)]); have = a && a.owner === M.TOKEN ? F.decodeTokenAccount(a.data).amount : 0n; }
      plan = { rate, from, len, budget, have };
      const start = slotNow() + from, scale = F.scaleOf(budget);
      put("oSum").innerHTML = `<div class="facts"><div><span>Budget to deposit now</span><b class="num">${fmt(budget, rm.decimals)} ${esc(tokenName(rm.address))}</b></div>
        ${have != null ? `<div><span>In your wallet</span><b class="num ${have < budget ? "bad" : ""}">${fmt(have, rm.decimals)}</b></div>` : ""}
        <div><span>Rate</span><b class="num">${fmt(rate, rm.decimals)} a slot <small class="note">(${num(len)} slots at ${clock.pace.toFixed(2)} s a slot)</small></b></div>
        <div><span>Starts</span><b class="num">${when(start)} <small class="note">slot ${num(start)}</small></b></div>
        <div><span>Ends</span><b class="num">${when(start + len)} <small class="note">slot ${num(start + len)}</small></b></div>
        <div><span>Precision (scale)</span><b class="num">${num(scale)}</b></div></div>
        ${budget < total ? `<p class="note">The budget is a little under your total because the program pays a whole number of the token's smallest units per slot.</p>` : ""}
        <p class="note">The scale is ⌊(2^64 − 1) / budget⌋: rewards are handed out in steps of (total staked ÷ scale) units, and what a step cannot hand out is carried to the next.</p>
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
    if (!plan) return say("bad", "Fill in the two mints, the rate, the start and the length first.");
    if (plan.have != null && plan.have < plan.budget) return say("bad", "This wallet does not hold the budget.");
    if (!$("oOk").checked) return say("bad", "Tick the box: the budget cannot be taken back.");
    const sm = open.stake, rm = open.reward;
    if ((sm.freezeAuthority || rm.freezeAuthority) && !confirm(`${sm.freezeAuthority ? "The stake token" : "The reward token"} has a freeze authority. It can freeze the farm's vault at any time; stakers could then not exit, and no one could undo it.\n\nOpen the farm anyway?`)) return;
    await readClock();
    const farm = Keypair.generate(), sv = Keypair.generate(), rv = Keypair.generate(), k = (p) => p.publicKey.toBase58();
    const [auth, bump] = F.authority(k(farm), prog()), start = slotNow() + plan.from, end = start + plan.len;
    const vault = (p, mint) => [F.createAccount({ from: w, to: k(p), space: F.TOKEN_ACCOUNT_SIZE, owner: M.TOKEN }), F.initializeAccount({ account: k(p), mint, owner: auth })];
    say("", "");
    await send("Open the farm", [F.createAccount({ from: w, to: k(farm), space: F.FARM_SIZE, owner: prog() }), ...vault(sv, sm.address), ...vault(rv, rm.address),
      F.open({ program: prog(), farm: k(farm), funder: w, funderToken: F.ata(w, rm.address), rewardVault: k(rv), rewardMint: rm.address, authority: auth, stakeVault: k(sv), bump, rate: plan.rate, start, end })], [farm, sv, rv]);
    list = null;
    location.hash = `#farm/${k(farm)}`;
  }

  // ------------------------------------------------------------------ the route

  /** `#farm`, `#farm/<the program's address>`: the list; `#farm/open`: the form; `#farm/<address>`: one farm. */
  async function show(arg, force = false) {
    if (!prog()) { $("farm").innerHTML = noProgram(); return; }
    if (arg === "open") { if (!$("oStake") || force === "nav") renderOpen(); return; }
    if (!arg || arg === prog()) { if (!list) renderList(); if (!list || force) { await loadList(); } renderList(); return; }
    if (!M.isKey(arg)) { $("farm").innerHTML = `${head("Not a farm", "#farm", "Farms on the reference program")}<div class="empty-state">That is not an address.</div>`; return; }
    if (!cur || cur.address !== arg) { cur = null; renderFarm(arg); }
    // while a form of the farm's page has the visitor's attention, a timed refresh leaves it alone
    if (force === true && cur && (document.activeElement?.id === "fAmount" || $("fAmount")?.value)) { await readClock().catch(() => {}); return; }
    if (!cur || force || cur.wallet !== me()) await loadFarm(arg);
    renderFarm(arg);
  }
  return { show, explainError: (code) => F.FARM_ERRORS[code] || null, program: prog };
}
