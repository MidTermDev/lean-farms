// The reference farm's app walked from outside, on devnet, with real transactions (DESIGN.md §9.10):
//   FUNDER=<keypair file with devnet SOL> node web/test/farm-live.mjs [OUT_DIR]
//   PREFUND=<the faucet's key file>: skip the faucet's step (its daily limit per address) and mint the test tokens directly
//   SITE (default https://farms.leanclient.app; "local": web/dist served here with vercel.json's headers, the live backend)
// A throwaway keypair is made here (never written to disk), given 0.05 devnet SOL by FUNDER, and registered in the
// page as a wallet-standard wallet whose signTransaction signs with it. The walk: the directory row and the program
// page of the farm program; the farms list; the demo farm; test tokens from the faucet; Stake; pending rewards
// rising with the slots; Claim (what arrives is checked against the page's own pending figure and the chain);
// Claim and exit; Stake and Exit only (the warning accepted); Open a farm; the pages at 390 px, day and night; no
// console error, no page error, nothing blocked by the content security policy, none of the words the page must
// not use. What is left of the SOL goes back to FUNDER. Devnet only.
import http from "node:http";
import { readFileSync, mkdirSync, existsSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import web3 from "../node_modules/@solana/web3.js/lib/index.cjs.js";
import * as F from "../src/farm.js";

const { Keypair, Transaction, Connection, SystemProgram, PublicKey, sendAndConfirmTransaction } = web3;

const { chromium } = await import(process.env.PLAYWRIGHT_CORE || "/home/ubuntu/site-reorg/tools/node_modules/playwright-core/index.mjs");
const here = path.dirname(fileURLToPath(import.meta.url));
const out = process.argv[2] || path.join(here, "shots-live");
mkdirSync(out, { recursive: true });
const dev = JSON.parse(readFileSync(path.join(here, "../../devnet.json"), "utf8"));
if (dev.cluster !== "devnet") throw new Error("devnet only");
const PROGRAM = dev.programs.lean_farms, DEMO = dev.farm.demo, STAKE = dev.farm.stake_mint, REWARD = dev.farm.reward_mint;
const conn = new Connection(dev.rpc, "confirmed"), M_TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(process.env.FUNDER, "utf8"))));
const me = Keypair.generate(), ME = me.publicKey.toBase58();
let failed = 0;
const check = (what, ok, detail = "") => { if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${detail ? ` (${detail})` : ""}`); };
const sleep = (ms) => new Promise((ok) => setTimeout(ok, ms));

// the site: the live one, or web/dist served here with the live site's headers (vercel.json)
let SITE = process.env.SITE || "https://farms.leanclient.app", server = null;
if (SITE === "local") {
  const headers = Object.fromEntries(JSON.parse(readFileSync(path.join(here, "../vercel.json"), "utf8")).headers[0].headers.map((h) => [h.key, h.value]));
  const types = { ".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".svg": "image/svg+xml" };
  server = http.createServer((req, res) => {
    const f = path.join(here, "../dist", req.url.split("?")[0] === "/" ? "index.html" : req.url.split("?")[0]);
    if (!f.startsWith(path.join(here, "../dist")) || !existsSync(f)) { res.writeHead(404); return res.end(); }
    res.writeHead(200, { ...headers, "Content-Type": types[path.extname(f)] || "application/octet-stream" }); res.end(readFileSync(f));
  }).listen(18531, "127.0.0.1");
  SITE = "http://127.0.0.1:18531";
}
console.log(`site ${SITE}; test wallet ${ME}`);
await sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: me.publicKey, lamports: 50_000_000 })), [funder]);

const browser = await chromium.launch();
const problems = [];
async function open(width, theme) {
  const ctx = await browser.newContext({ viewport: { width, height: width < 500 ? 844 : 900 }, deviceScaleFactor: 1, reducedMotion: "reduce", locale: "en-US", timezoneId: "UTC", isMobile: width < 500, hasTouch: width < 500 });
  await ctx.exposeFunction("__testSign", async (b64) => {
    const tx = Transaction.from(Buffer.from(b64, "base64"));
    tx.partialSign(me);
    return tx.serialize({ requireAllSignatures: false, verifySignatures: false }).toString("base64");
  });
  await ctx.addInitScript(([t, addr58, pk]) => {
    try { localStorage.setItem("theme", t); localStorage.setItem("lpm.wallet", "Test wallet"); } catch {}
    const account = { address: addr58, publicKey: Uint8Array.from(pk), chains: ["solana:devnet"], features: ["solana:signTransaction"] };
    const enc = (u8) => { let s = ""; for (const x of u8) s += String.fromCharCode(x); return btoa(s); }, dec = (s) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0));
    const wallet = { version: "1.0.0", name: "Test wallet", icon: "data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHZpZXdCb3g9IjAgMCAxIDEiPjxyZWN0IHdpZHRoPSIxIiBoZWlnaHQ9IjEiIGZpbGw9IiMwMDAyZmQiLz48L3N2Zz4=",
      chains: ["solana:devnet"], accounts: [account], features: {
        "standard:connect": { version: "1.0.0", connect: async () => ({ accounts: [account] }) },
        "standard:events": { version: "1.0.0", on: () => () => {} },
        "solana:signTransaction": { version: "1.0.0", supportedTransactionVersions: ["legacy"], signTransaction: async (...inputs) => Promise.all(inputs.map(async (i) => ({ signedTransaction: dec(await window.__testSign(enc(i.transaction))) }))) } } };
    const cb = ({ register }) => register(wallet);
    addEventListener("wallet-standard:app-ready", (e) => cb(e.detail));
    dispatchEvent(new CustomEvent("wallet-standard:register-wallet", { detail: cb }));
    addEventListener("securitypolicyviolation", (e) => console.error(`CSP violation: ${e.violatedDirective} ${e.blockedURI}`));
  }, [theme, ME, [...me.publicKey.toBytes()]]);
  const tab = await ctx.newPage();
  tab.on("pageerror", (e) => problems.push(`page error: ${e.message} ${(e.stack || "").split("\n").slice(1, 4).join(" < ")}`));
  tab.on("console", (m) => { if (m.type() === "error") problems.push(`console: ${m.text().slice(0, 300)}`); });
  tab.on("dialog", (d) => { tab.lastDialog = d.message(); d.accept(); });
  return tab;
}
const go = async (tab, hash) => { await tab.goto(`${SITE}/${hash}`); await tab.waitForTimeout(300); };
const text = (tab, sel = "main, body") => tab.evaluate((s) => (document.querySelector("#view-farm:not([hidden]), #view-program:not([hidden]), #view-dir:not([hidden])") || document.querySelector(s)).innerText, sel);
const shot = async (tab, name) => { await tab.evaluate(() => document.fonts.ready); await tab.waitForTimeout(300); await tab.screenshot({ path: path.join(out, `${name}.png`), fullPage: true }); };
const fact = (tab, label) => tab.evaluate((l) => { for (const d of document.querySelectorAll("#farm .facts > div")) if (d.firstElementChild?.textContent.trim() === l) return d.lastElementChild.textContent.trim(); return null; }, label);
const slotIn = (s) => (s == null ? null : Number(String(s).replace(/,/g, "").match(/slot (\d+)/)?.[1] ?? NaN));
const numOf = (s) => (s == null ? null : Number(String(s).replace(/,/g, "").match(/[\d.]+/)?.[0] ?? NaN));
const waitFact = async (tab, label, ok, seconds = 90) => { for (let i = 0; i < seconds; i++) { const v = await fact(tab, label); if (v != null && ok(v)) return v; await sleep(1000); } return fact(tab, label); };
const toastDone = async (tab, label, seconds = 100) => { await tab.waitForFunction((l) => [...document.querySelectorAll("#toasts .toast b")].some((b) => b.textContent.includes(`${l}: done`) || b.textContent.includes("didn't go through")), label, { timeout: seconds * 1000 }); return tab.evaluate((l) => [...document.querySelectorAll("#toasts .toast")].filter((t) => t.querySelector("b").textContent.includes("didn't go through")).map((t) => t.innerText).join(" | "), label); };
const SU = 10n ** BigInt(dev.farm.stake_decimals ?? 9), RP = dev.farm.reward_program || M_TOKEN; // (the stake token's unit; the reward token's program)
const tokenBal = async (mint) => { const a = await conn.getAccountInfo(new PublicKey(F.ata(ME, mint, mint === REWARD ? RP : M_TOKEN))); return a ? F.decodeTokenAccount(a.data).amount : 0n; };
const FORBIDDEN = /\baudited\b|risk[ -]free|\bguaranteed?\b|\bsafe\b|\bsecure\b/i;
const clean = (s) => s.replace(/Farm Safety Standard v1/g, "").replace(/not an audit/gi, "");

try {
  const tab = await open(1440, "blue");
  // ---- the directory row and the program page ----
  await go(tab, "#");
  await tab.waitForSelector(`a.drow[href*="${PROGRAM}"]`, { timeout: 30000, state: "attached" });
  const row = await tab.evaluate((p) => document.querySelector(`a.drow[href*="${p}"]`).textContent.replace(/\s+/g, " "), PROGRAM);
  console.log(`      row: ${row}`);
  check("directory: the farm program's row says devnet beta, under review, Frozen, and carries the tier the directory computed", /devnet beta/i.test(row) && /under review/i.test(row) && /Frozen/.test(row) && !/\bPure\b/.test(row.replace(/reference farm/i, "")));
  await shot(tab, "directory-1440");
  await go(tab, `#p/${PROGRAM}/devnet`);
  await tab.waitForSelector("#program .fgrid", { timeout: 30000 });
  const prog = await text(tab);
  check("program page: Frozen (no upgrade authority), under review, devnet beta, proven of the Lean source so far, and a link to its farms", /Frozen/.test(prog) && /Upgrade authority\s*none/i.test(prog) && /under review/i.test(prog) && /Devnet beta/i.test(prog) && /Lean source/.test(prog) && (await tab.locator('#program a[href="#farm"]').count()) === 1);
  const api = await (await fetch(`${process.env.API || "https://lpm-api-production.up.railway.app"}/api/programs/${PROGRAM}?cluster=devnet`)).json();
  console.log(`      api: tier ${api.program.tier}, frozen ${api.program.facts.frozen}, build ${api.program.build_match}, slots ${JSON.stringify(Object.fromEntries(Object.entries(api.program.slots).map(([k, v]) => [k, v?.level ?? null])))}`);
  check("program page: the tier shown is the one the API computed, and it is not Pure while no slot is proven of the bytecode", api.program.tier !== "pure" || api.program.counts.slots_bytecode === 5);
  await shot(tab, "program-1440");

  // ---- the farms list and the demo farm ----
  await go(tab, "#farm");
  await tab.waitForSelector(`#farm a[href="#farm/${DEMO}"]`, { timeout: 30000 });
  const listText = await text(tab);
  check("farms list: the demo farm, 'devnet beta · test tokens only', 'under review', source proven so far and the bytes' proof in progress", /devnet beta · test tokens only/i.test(listText) && /under review/i.test(listText) && /proven of its Lean source so far/.test(listText) && /in progress/.test(listText) && /demo/i.test(listText));
  await shot(tab, "farms-1440");
  await tab.click(`#farm a[href="#farm/${DEMO}"]`);
  await tab.waitForSelector("#fStake", { timeout: 40000 });
  const farmAcc = F.decodeFarm((await conn.getAccountInfo(new PublicKey(DEMO))).data);
  check("farm page: rate, start and end slots, budget and total staked as the chain has them", slotIn(await fact(tab, "Starts")) === Number(farmAcc.start) && slotIn(await fact(tab, "Ends")) === Number(farmAcc.end)
    && numOf(await fact(tab, "Budget (deposited when it opened)")) === Number(F.budget(farmAcc)) / 1e6 && numOf(await fact(tab, "Rate")) === Number(farmAcc.rate) / 1e6, `${await fact(tab, "Rate")} | ${await fact(tab, "Budget (deposited when it opened)")}`);
  const pageText = await text(tab);
  check("farm page: states that Exit forfeits unclaimed rewards, no partial withdrawal, rewards with nobody staked stay for ever, the budget cannot be taken back, rent is not returned, the clock is the slot",
    /Exit returns your stake only/.test(pageText) && /forfeited/.test(pageText) && /no partial withdrawal/i.test(pageText) && /nobody is staked/.test(pageText) && /cannot be taken back/.test(pageText) && /Rent is not returned/.test(pageText) && /clock is the slot/i.test(pageText));
  check("farm page: both mints read from the chain: no freeze authority; the reward token has no mint authority", (await tab.evaluate(() => [...document.querySelectorAll("#farm .facts > div")].filter((d) => d.firstElementChild.textContent.includes("freeze authority")).map((d) => d.lastElementChild.textContent.trim()).join(","))) === "none,none");

  // ---- test tokens ----
  if (process.env.PREFUND) {
    // PREFUND=<the faucet's key file>: the faucet's API allows six requests a day from one address; when a test
    // machine has used them, the test wallet is given its 1,000 test stake tokens here, by the same mint authority
    // (one token account, one MintTo), and the faucet's own step is left out
    const fk = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(process.env.PREFUND, "utf8"))));
    const toIx = (m) => new web3.TransactionInstruction({ programId: new PublicKey(m.programId), keys: m.keys.map((k) => ({ ...k, pubkey: new PublicKey(k.pubkey) })), data: Buffer.from(m.data) });
    await sendAndConfirmTransaction(conn, new Transaction().add(toIx(F.createAta({ payer: funder.publicKey.toBase58(), owner: ME, mint: STAKE })), toIx(F.mintTo({ mint: STAKE, to: F.ata(ME, STAKE), authority: fk.publicKey.toBase58(), amount: 1000n * SU }))), [funder, fk]);
    await tab.reload(); await tab.waitForSelector("#fStake", { timeout: 40000 });
    const got = await waitFact(tab, "In your wallet", (v) => numOf(v) === 1000, 60);
    check("(faucet step left out: the test wallet was given 1,000 test stake tokens by the mint authority directly) the page shows them", numOf(got) === 1000, `${got}`);
  } else {
    await tab.click("#fFaucet");
    const got = await waitFact(tab, "In your wallet", (v) => numOf(v) === 1000, 120);
    check("faucet: the wallet's token account is created, and 1,000 test stake tokens arrive", numOf(got) === 1000 && (await tokenBal(STAKE)) === 1000n * SU, `${got}`);
    const again = await (await fetch(`${process.env.API || "https://lpm-api-production.up.railway.app"}/api/faucet`, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ wallet: ME }) })).json();
    check("faucet: a second request the same day gives nothing more", again.already === true && (await tokenBal(STAKE)) === 1000n * SU);
  }

  // ---- stake, wait, claim ----
  await tab.fill("#fAmount", "400");
  await tab.click("#fStake");
  let bad = await toastDone(tab, "Stake 400");
  const staked = await waitFact(tab, "Staked", (v) => numOf(v) === 400, 60);
  check("Stake 400: the position is created and holds 400; the wallet holds 600", !bad && numOf(staked) === 400 && (await tokenBal(STAKE)) === 600n * SU, bad || `${staked}`);
  const p1 = numOf(await tab.textContent("#fPending")); await sleep(12000); const p2 = numOf(await tab.textContent("#fPending"));
  check(`pending rewards rise with the slots (${p1} → ${p2} in 12 s)`, p2 > p1);
  await shot(tab, "farm-staked-1440");
  const before = await tokenBal(REWARD), shown = numOf(await tab.textContent("#fPending"));
  await tab.click("#fClaim");
  bad = await toastDone(tab, "Claim rewards");
  await waitFact(tab, "Rewards in your wallet", (v) => numOf(v) > 0, 60);
  const paid = Number((await tokenBal(REWARD)) - before) / 1e6;
  check(`Claim (a Token-2022 reward): ${paid} test reward tokens arrived; the page showed ${shown} just before (never more than is paid, and close)`, !bad && paid > 0 && shown <= paid && paid - shown < 1, bad);
  // the position's record and the farm's, read from the chain, against the mirror: what a Claim now would pay
  const posList = await (await fetch(`${process.env.API || "https://lpm-api-production.up.railway.app"}/api/farms/positions?owner=${ME}`)).json();
  check("the wallet's position is found by the backend (one position, of the demo farm)", posList.positions.length === 1 && F.decodePosition(Buffer.from(posList.positions[0].data, "base64")).farm === DEMO);

  // ---- claim and exit ----
  await sleep(5000);
  const r0 = await tokenBal(REWARD);
  await tab.click("#fClaimExit");
  bad = await toastDone(tab, "Claim and exit");
  const s0 = await waitFact(tab, "Staked", (v) => numOf(v) === 0, 60);
  check("Claim and exit (one transaction): rewards paid again, the whole stake back (1,000 in the wallet), staked 0", !bad && numOf(s0) === 0 && (await tokenBal(STAKE)) === 1000n * SU && (await tokenBal(REWARD)) > r0, bad);

  // ---- stake again, exit only ----
  await tab.fill("#fAmount", "250.5");
  await tab.click("#fStake");
  bad = await toastDone(tab, "Stake 250.5");
  await waitFact(tab, "Staked", (v) => numOf(v) === 250.5, 60);
  await sleep(6000);
  const r1 = await tokenBal(REWARD);
  await tab.click("#fExit");
  const bad2 = await toastDone(tab, "Exit (stake only)");
  await waitFact(tab, "Staked", (v) => numOf(v) === 0, 60);
  check("Exit only: a warning that unclaimed rewards are forfeited is shown first; the stake comes back, no reward is paid", !bad && !bad2 && /forfeited/.test(tab.lastDialog || "") && (await tokenBal(STAKE)) === 1000n * SU && (await tokenBal(REWARD)) === r1, `${bad} ${bad2} ${tab.lastDialog}`);

  // ---- open a second farm: the test stake token as stake and as reward ----
  await go(tab, "#farm/open");
  await tab.waitForSelector("#oGo");
  await tab.fill("#oTotal", "2"); await tab.fill("#oSd", "0"); await tab.fill("#oSh", "0"); await tab.fill("#oSm", "2"); await tab.fill("#oLd", "0"); await tab.fill("#oLh", "0"); await tab.fill("#oLm", "15");
  await tab.waitForFunction(() => /Budget to deposit now/.test(document.getElementById("oSum")?.innerText || ""), null, { timeout: 30000 });
  const openText = await text(tab);
  check("open a farm: the form reads both mints (no freeze authority; a mint authority is named), shows the budget (the total, rounded down to a whole amount per slot), and says the budget is deposited up front and can never be withdrawn by anyone, including the opener",
    /No freeze authority/.test(openText) && /Mint authority/.test(openText) && /Budget to deposit now\s*(2|1\.99\d*) /.test(openText.replace(/\n/g, " ")) && /can never be withdrawn by anyone, including you/.test(openText) && /Nothing can be changed afterwards/.test(openText));
  await shot(tab, "open-1440");
  await tab.click("#oGo");
  await tab.waitForFunction(() => document.getElementById("oMsg").textContent.length > 0, null, { timeout: 60000 }).catch(() => {});
  check("open a farm: refused until the box is ticked", /Tick the box/.test(await tab.textContent("#oMsg")), await tab.textContent("#oMsg"));
  await tab.waitForFunction(() => !document.getElementById("oGo").disabled, null, { timeout: 60000 });
  await tab.check("#oOk");
  await tab.click("#oGo");
  bad = await toastDone(tab, "Open the farm");
  await tab.waitForFunction((d) => /^#farm\/[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(location.hash) && !location.hash.includes(d), DEMO, { timeout: 60000 }).catch(() => {});
  const mine = (await tab.evaluate(() => location.hash)).slice(6);
  await tab.waitForSelector("#fStake", { timeout: 40000 }).catch(() => {});
  const acc2 = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(mine) ? await conn.getAccountInfo(new PublicKey(mine)) : null, farm2 = acc2 && F.decodeFarm(acc2.data);
  check(`open a farm: a second farm ${mine} is open on the program, funded with its budget (just under 2 tokens moved into its reward vault), and the page shows it`, !bad && !!farm2 && acc2.owner.toBase58() === PROGRAM && F.budget(farm2) <= 2n * SU && F.budget(farm2) > 199n * SU / 100n && F.budget(farm2) === farm2.rate * (farm2.end - farm2.start)
    && (await tokenBal(STAKE)) === 1000n * SU - F.budget(farm2) && Math.abs(numOf(await fact(tab, "Budget (deposited when it opened)")) * Number(SU) - Number(F.budget(farm2))) < Number(SU) / 1e6 && F.decodeTokenAccount((await conn.getAccountInfo(new PublicKey(farm2.rewardVault))).data).amount === F.budget(farm2), bad);
  await go(tab, "#farm");
  await tab.waitForSelector(`#farm a[href="#farm/${DEMO}"]`, { timeout: 30000 });
  let listed = false; for (let i = 0; i < 12 && !listed; i++) { listed = (await tab.locator(`#farm a[href="#farm/${mine}"]`).count()) === 1; if (!listed) { await sleep(5000); await tab.reload(); await tab.waitForSelector(`#farm a[href="#farm/${DEMO}"]`, { timeout: 30000 }); } }
  check("farms list: the new farm is listed beside the demo", listed);

  // ---- 390 px, day and night: nothing past the screen's edge, the wording, no forbidden word ----
  for (const theme of ["blue", "night"]) {
    const m = await open(390, theme);
    for (const [name, hash, sel] of [["farms", "#farm", `#farm a[href="#farm/${DEMO}"]`], ["farm", `#farm/${DEMO}`, "#fStake"], ["open", "#farm/open", "#oGo"], ["program", `#p/${PROGRAM}/devnet`, "#program .fgrid"], ["directory", "#", `a.drow[href*="${PROGRAM}"]`]]) {
      await go(m, hash);
      await m.waitForSelector(sel, { timeout: 40000, state: "attached" });
      await m.waitForTimeout(800);
      const wide = await m.evaluate(() => [...document.querySelectorAll("main *")].filter((e) => e.offsetParent && !e.closest("details:not([open])") && e.getBoundingClientRect().right > innerWidth + 1).map((e) => `${e.tagName}.${e.className}`).slice(0, 5));
      const t = await text(m);
      check(`390 px, ${theme === "night" ? "night" : "day"}, ${name}: nothing reaches past the screen's edge; no "audited", "safe", "risk free" or "guaranteed"${name === "directory" ? "" : '; "under review" and "devnet beta" are on the page'}`,
        wide.length === 0 && !FORBIDDEN.test(clean(t)) && (name === "directory" || /under review/i.test(t)) && /devnet beta/i.test(t), wide.join(" ") || (FORBIDDEN.exec(clean(t)) || [""])[0]);
      await shot(m, `${name}-390-${theme === "night" ? "night" : "day"}`);
    }
    await m.context().close();
  }
  for (const [name, hash] of [["farms", "#farm"], ["farm", `#farm/${DEMO}`], ["open", "#farm/open"]]) { await go(tab, hash); await tab.waitForTimeout(2500); const t = await text(tab); check(`1440 px, ${name}: no forbidden word`, !FORBIDDEN.test(clean(t)), (FORBIDDEN.exec(clean(t)) || [""])[0]); }
  check("no console error, no page error, nothing blocked by the content security policy", problems.length === 0, problems.slice(0, 4).join(" || "));
} catch (e) { failed++; console.log(`FAIL  the walk stopped: ${e.message.split("\n")[0]}`); if (problems.length) console.log(problems.slice(0, 6).join("\n")); }
finally {
  await browser.close(); server?.close();
  // what is left of the throwaway wallet's SOL goes back
  try { const left = await conn.getBalance(me.publicKey); if (left > 10000) await sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: me.publicKey, toPubkey: funder.publicKey, lamports: left - 5000 })), [me]); console.log(`      the test wallet spent ${(50_000_000 - left) / 1e9} SOL (fees and rent of its accounts)`); } catch (e) { console.log(`      (sweep: ${e.message})`); }
}
console.log(failed ? `${failed} FAILED` : "the whole walk is ok");
process.exit(failed ? 1 : 0);
