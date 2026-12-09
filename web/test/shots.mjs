// Renders the app at 1440 and 390 px against the local demo (server/test/demo.mjs, started here), and walks the two
// flows a wallet makes: posting a bounty (package, preflight, terms, one transaction) and submitting a proof
// (archive hashed in the browser, commit, automatic upload). A test wallet is registered through the wallet
// standard; it returns transactions unsigned, and the fake chain does not check signatures.
//   node web/test/shots.mjs OUT_DIR      (needs web/dist: cd web && npm run build)
// Only loopback and Google Fonts are reached; every other request is refused.
import { spawn } from "node:child_process";
import { mkdirSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const { chromium } = await import(process.env.PLAYWRIGHT_CORE || "/home/ubuntu/site-reorg/tools/node_modules/playwright-core/index.mjs");
const here = path.dirname(fileURLToPath(import.meta.url));
const out = process.argv[2] || path.join(here, "shots");
mkdirSync(out, { recursive: true });
const PORT = Number(process.env.PORT || 18500), page0 = `http://127.0.0.1:${PORT + 1}`;
const { addr, PACKAGES, archiveOf } = await import("../../server/test/world.mjs");
const { pkgTar, toyStatement } = await import("../../server/test/tar.mjs");

const demo = spawn(process.execPath, [path.join(here, "../../server/test/demo.mjs")], { env: { ...process.env, PORT: String(PORT) }, stdio: ["ignore", "pipe", "inherit"] });
await new Promise((r) => demo.stdout.on("data", (c) => String(c).includes("demo:") && r()));
const B = { counter: addr("bounty-counter"), vault: addr("bounty-vault"), amm: addr("bounty-amm"), deposit: addr("bounty-deposit") };
const wallet = addr("prover-a");
let failed = 0;
const check = (what, ok) => { if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}`); };

const browser = await chromium.launch();
async function open(vp, theme, withWallet) {
  const ctx = await browser.newContext({ viewport: vp === "desktop" ? { width: 1440, height: 900 } : { width: 390, height: 844 }, deviceScaleFactor: 1, reducedMotion: "reduce", locale: "en-US", timezoneId: "UTC", isMobile: vp === "mobile", hasTouch: vp === "mobile" });
  await ctx.route((u) => !["127.0.0.1", "localhost", "fonts.googleapis.com", "fonts.gstatic.com"].includes(u.hostname), (r) => r.abort());
  await ctx.addInitScript(([t, addr58, w]) => {
    try { localStorage.setItem("theme", t); if (w) localStorage.setItem("lpm.wallet", "Test wallet"); } catch {}
    if (!w) return;
    const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let n = 0n; for (const c of addr58) n = n * 58n + BigInt(B58.indexOf(c));
    const pk = new Uint8Array(32); for (let i = 31; i >= 0; i--) { pk[i] = Number(n & 255n); n >>= 8n; }
    const account = { address: addr58, publicKey: pk, chains: ["solana:devnet"], features: ["solana:signTransaction"] };
    const wallet = { version: "1.0.0", name: "Test wallet", icon: "data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHZpZXdCb3g9IjAgMCAxIDEiPjxyZWN0IHdpZHRoPSIxIiBoZWlnaHQ9IjEiIGZpbGw9IiMwMDAyZmQiLz48L3N2Zz4=",
      chains: ["solana:devnet"], accounts: [account], features: {
        "standard:connect": { version: "1.0.0", connect: async () => ({ accounts: [account] }) },
        "standard:events": { version: "1.0.0", on: () => () => {} },
        "solana:signTransaction": { version: "1.0.0", supportedTransactionVersions: ["legacy"], signTransaction: async (...inputs) => inputs.map((i) => ({ signedTransaction: i.transaction })) } } };
    const cb = ({ register }) => register(wallet);
    addEventListener("wallet-standard:app-ready", (e) => cb(e.detail));
    dispatchEvent(new CustomEvent("wallet-standard:register-wallet", { detail: cb }));
  }, [theme, wallet, !!withWallet]);
  const tab = await ctx.newPage();
  tab.on("pageerror", (e) => { failed++; console.log(`page error (${vp}): ${e.message}`); });
  return { ctx, tab };
}
async function shot(tab, name, full = true) {
  await tab.evaluate(() => document.fonts.ready);
  await tab.waitForTimeout(400);
  await tab.screenshot({ path: path.join(out, `${name}.png`), fullPage: full });
  console.log(`${name}.png`);
}

const farm = addr("farm-program"), ammDev = addr("amm-program"), ammMain = addr("mainnet-amm");
const views = [["directory", "#"], ["program-pure", `#p/${farm}/devnet`], ["program-upgradeable", `#p/${ammDev}/devnet`], ["program-mainnet", `#p/${ammMain}`], ["program-unlisted", `#p/${addr("not-listed")}`], ["farm-placeholder", `#farm/${farm}`],
  ["browse", "#bounties"], ["bounty-bytecode", `#b/${B.counter}`], ["bounty-model-lean", `#b/${B.vault}`], ["bounty-awarded", `#b/${B.amm}`], ["bounty-closed", `#b/${B.deposit}`],
  ["checker", "#checker"], ["treasury", "#treasury"], ["post", "#post"]];
for (const vp of ["desktop", "mobile"]) {
  const { ctx, tab } = await open(vp, "blue", false);
  for (const [name, hash] of views) {
    await tab.goto(`${page0}/${hash}`, { waitUntil: "load" });
    await tab.waitForTimeout(1200);
    await shot(tab, `${name}-${vp}`);
  }
  await ctx.close();
}
{ // night, two pages
  const { ctx, tab } = await open("desktop", "night", false);
  for (const [name, hash] of [["directory", "#"], ["program-pure", `#p/${farm}/devnet`], ["browse", "#bounties"], ["bounty-bytecode", `#b/${B.counter}`]]) { await tab.goto(`${page0}/${hash}`); await tab.waitForTimeout(1200); await shot(tab, `${name}-desktop-night`); }
  await ctx.close();
}

// the directory: what the rows say, the wording, listing a program
for (const vp of ["desktop", "mobile"]) {
  const { ctx, tab } = await open(vp, "blue", false);
  const errors = []; tab.on("console", (m) => { if (m.type() === "error") errors.push(m.text()); });
  await tab.goto(`${page0}/`); await tab.waitForTimeout(1500);
  const rowsText = await tab.locator("#dlist a.drow").allTextContents();
  check(`${vp}: the directory's first row is the pure farm; the upgradeable AMM follows; unproven rows are folded below`, /Reference farm/.test(rowsText[0] || "") && /Pure/i.test(rowsText[0]) && /Frozen/.test(rowsText[0]) && /Build match/.test(rowsText[0])
    && /Lean AMM \(devnet\)/.test(rowsText[1] || "") && /Upgradeable/.test(rowsText[1]) && rowsText.length === 2 && !(await tab.locator("#dlistUnproven").isVisible()) && (await tab.locator("#dlistUnproven a.drow").count()) === 5);
  const unproven = await tab.locator("#dlistUnproven a.drow").evaluateAll((els) => els.map((e) => e.textContent));
  check(`${vp}: every row leads with its address and marks its name self-described; a second program listed under the farm's name is another address in the unproven fold, not beside it`,
    rowsText.every((t) => /self-described|no name given/.test(t)) && rowsText[0].includes(farm.slice(0, 6)) && unproven.some((t) => /Reference farm/.test(t) && /Tokenz/.test(t) && /Listed, unproven/i.test(t)) && /names upgradeable code/.test(rowsText[0]));
  check(`${vp}: no horizontal overflow on the directory`, await tab.evaluate(() => document.documentElement.scrollWidth <= innerWidth && ![...document.querySelectorAll("#view-dir *")].some((e) => e.getBoundingClientRect().right > innerWidth + 1)));
  const words = await tab.evaluate(() => document.getElementById("main").innerText);
  check(`${vp}: the directory makes no claim of "audited", "risk free", "guaranteed" or "safe"`, !/\baudited\b|risk[ -]free|\bguaranteed?\b|\bsafe\b|\bsecure\b/i.test(words.replace(/Farm Safety Standard v1/g, "").replace(/not an audit/gi, "")));
  check(`${vp}: "How to read this" names the three assumptions, each with a link, and says price risk is not covered`, (await tab.locator("#assumptions li a").count()) >= 3 && /price risk/.test(await tab.locator("#assumptions").innerText()) && /sBPF model/.test(await tab.locator("#assumptions").innerText()));
  await tab.goto(`${page0}/#p/${farm}/devnet`); await tab.waitForTimeout(1200);
  const page = await tab.locator("#program").innerText();
  check(`${vp}: the farm's page: frozen, build match, seven properties each with its signed record, devnet beta`, /Frozen/.test(page) && /Build match/.test(page) && /7 properties/.test(page) && (await tab.locator("#program .prop [data-record]").count()) === 14 && /Devnet beta/.test(page) && /Read .* ago/.test(page));
  check(`${vp}: the farm's page leads with the address, shows the adapter's file in full with its hash, and says Pure is about this adapter`, (await tab.locator("#program h1").innerText()).trim() === farm && /self-described/.test(page) && /stakeVault := 3/.test(page) && /Adapter hash/.test(page) && /for this adapter/i.test(page));
  check(`${vp}: the farm's page lists the programs named in the code with whether they can change, and the named mint's freeze authority as a warning`, /Token-2022/.test(page) && /upgradeable/.test(page) && /SPL Token/.test(page) && /Freeze authority/.test(page) && /can freeze any account/.test(page));
  await tab.locator("#program .prop [data-record]").first().click(); await tab.waitForSelector("#recordDialog[open]", { timeout: 5000 }).catch(() => {});
  check(`${vp}: a property opens its signed record (accepted, signed by the checker key)`, /"result": "accepted"/.test(await tab.locator("#recBody").innerText()) && /yes/.test(await tab.locator("#recBody").innerText()));
  await tab.keyboard.press("Escape");
  await tab.goto(`${page0}/#p/${ammMain}`); await tab.waitForTimeout(1200);
  const mp = await tab.locator("#program").innerText();
  check(`${vp}: the mainnet AMM's page reads upgradeable, with its authority, and shows no proof`, /Upgradeable/.test(mp) && /Upgrade authority/.test(mp) && /0 properties/.test(mp) && /Listed, unproven/i.test(mp) && !/Devnet beta/.test(mp));
  check(`${vp}: no horizontal overflow on a program page`, await tab.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  await tab.goto(`${page0}/#p/${farm}/devnet`); await tab.waitForTimeout(1200);
  const wide = await tab.evaluate(() => [...document.querySelectorAll("#program *")].filter((e) => !e.closest("pre") && e.getBoundingClientRect().right > innerWidth + 1).map((e) => `${e.tagName}.${e.className}`).slice(0, 5));
  check(`${vp}: nothing on the farm's page reaches past the screen's edge`, wide.length === 0); if (wide.length) console.log(wide.join(" "));
  // listing: a refusal is said, a program is listed and its page opens
  await tab.goto(`${page0}/#list`); await tab.waitForTimeout(800);
  await tab.fill("#lpAddr", addr("a-wallet-not-a-program")); await tab.selectOption("#lpCluster", "devnet"); await tab.click("#lpGo");
  await tab.waitForSelector("#lpMsg .msg.bad", { timeout: 10000 }).catch(() => {});
  check(`${vp}: listing an address that is not a program is refused, in words`, /not an executable program/.test(await tab.locator("#lpMsg").innerText()));
  await ctx.close();
  const real = errors.filter((e) => !/Failed to load resource|ERR_FAILED|net::/.test(e));
  check(`${vp}: no console errors on the directory pages`, real.length === 0);
  if (real.length) console.log(real.join("\n"));
}

// the flows, with the test wallet
for (const vp of ["desktop", "mobile"]) {
  const { ctx, tab } = await open(vp, "blue", true);
  await tab.goto(`${page0}/#mine`); await tab.waitForTimeout(1500);
  await shot(tab, `mine-${vp}`);
  check(`${vp}: Mine lists the wallet's proofs`, (await tab.locator("#mine table tbody tr").count()) >= 2);
  // post: package → preflight → terms → one transaction → the new bounty's page
  await tab.goto(`${page0}/#post`); await tab.waitForTimeout(800);
  const pkg = pkgTar({ ...toyStatement(), "README.md": `# Multiplication commutes (${vp})\n\nFor all natural numbers a and b, a * b = b * a.\n`, "Bounty.lean": "namespace Bounty\n\ndef Target : Prop := ∀ a b : Nat, a * b = b * a\n\nend Bounty\n" });
  await tab.setInputFiles("#pkgFile", { name: "statement.tar.gz", mimeType: "application/gzip", buffer: pkg });
  await tab.waitForSelector("#terms:not([hidden])", { timeout: 20000 }).catch(() => {});
  await tab.fill("#tAmount", "1.5");
  await tab.waitForTimeout(300);
  await shot(tab, `post-preflight-${vp}`);
  check(`${vp}: the preflight arrives and the terms open`, await tab.locator("#terms").isVisible());
  await tab.click("#postGo");
  await tab.waitForURL(/#b\//, { timeout: 20000 }).catch(() => {});
  await tab.waitForTimeout(2500);
  await tab.reload(); await tab.waitForTimeout(1500);
  await shot(tab, `posted-${vp}`);
  check(`${vp}: posting lands on the new bounty's page, open, 1.5 SOL`, /#b\//.test(tab.url()) && (await tab.locator(".reward .big").textContent()).trim() === "1.5");
  // submit: archive hashed here → commit → upload (on the counter bounty)
  await tab.goto(`${page0}/#b/${B.counter}`); await tab.waitForTimeout(1200);
  await tab.click("#actSubmit");
  await tab.setInputFiles("#arcFile", { name: "solution.tar.gz", mimeType: "application/gzip", buffer: archiveOf(`browser-${vp}`) });
  await tab.waitForTimeout(500);
  await shot(tab, `submit-archive-${vp}`, false);
  await tab.click("#subGo");
  await tab.waitForSelector("#subInfo .msg.ok", { timeout: 30000 }).catch(() => {});
  await shot(tab, `submit-revealed-${vp}`, false);
  check(`${vp}: commit then reveal: the archive is uploaded against its on-chain commitment`, /Revealed as #\d+/.test(await tab.locator("#subInfo").textContent()));
  await ctx.close();
}

// the reference farm on two clusters (DESIGN.md §9.11): the list with mainnet's farms first, a mainnet farm's page
// (real funds, verified names, a Token-2022 mint's extensions, no test wording), a devnet farm's page (test), and
// the open form on mainnet. The fixture's wallet has a position in a farm of each cluster.
{
  const mainProgram = addr("mainnet-farm-program"), mainFarm = addr("farm:lsol-lean"), riskyFarm = addr("farm:risky"), devFarm = addr("farm:dev"), oldFarm = addr("farm:old");
  const FORBIDDEN = /\baudited\b|risk[ -]free|\bguaranteed?\b|\bsafe\b|\bsecure\b/i, clean = (t) => t.replace(/Farm Safety Standard v1(\.\d)?/g, "").replace(/not an audit/gi, "");
  for (const [vp, theme] of [["desktop", "blue"], ["mobile", "blue"], ["mobile", "night"]]) {
    const { ctx, tab } = await open(vp, theme, true);
    const errors = []; tab.on("console", (m) => { if (m.type() === "error") errors.push(m.text()); });
    const tag = `${vp}${theme === "night" ? " (night)" : ""}`, text = () => tab.evaluate(() => document.getElementById("view-farm").innerText);
    const wide = () => tab.evaluate(() => [...document.querySelectorAll("#view-farm *")].filter((e) => e.offsetParent && !e.closest("details:not([open])") && e.getBoundingClientRect().right > innerWidth + 1).map((e) => `${e.tagName}.${e.className}`).slice(0, 4));
    const fact = (label) => tab.evaluate((l) => { for (const d of document.querySelectorAll("#farm .facts > div")) if (d.firstElementChild?.textContent.trim() === l) return d.lastElementChild.textContent.trim(); return null; }, label);
    await tab.goto(`${page0}/#farm`); await tab.waitForSelector(`#farm a[href="#farm/${mainFarm}/mainnet-beta"]`, { timeout: 20000 });
    const hrefs = await tab.locator("#farm table a").evaluateAll((as) => as.map((a) => a.getAttribute("href")));
    let t = await text();
    check(`${tag}: the farms list shows mainnet's farms first, then devnet's marked as test; names $LEAN and lSOL, shows another mint by its address as unverified and flags its freeze authority and risky extension`,
      hrefs.join() === [`#farm/${mainFarm}/mainnet-beta`, `#farm/${riskyFarm}/mainnet-beta`, `#farm/${devFarm}/devnet`, `#farm/${oldFarm}/devnet`].join() && (await tab.locator(`details a[href="#farm/${oldFarm}/devnet"]`).count()) === 1 && /Farms on a superseded program/.test(t) && t.indexOf("MAINNET · REAL FUNDS") < t.indexOf("DEVNET BETA · TEST TOKENS ONLY") && /\$LEAN/.test(t) && /lSOL/.test(t)
      && /\(unverified\)/.test(t) && /freeze authority/.test(t) && /risky extension/.test(t) && /test stake token/.test(t) && /Real funds\. This program is frozen and under review/.test(t) && /Devnet beta, test tokens only/.test(t));
    { const wd = await wide(); check(`${tag}: the list: nothing past the screen's edge, no forbidden word${wd.length ? ` [${wd.join(" ")}]` : ""}${FORBIDDEN.test(clean(t)) ? ` [${FORBIDDEN.exec(clean(t))[0]}]` : ""}`, wd.length === 0 && !FORBIDDEN.test(clean(t))); }
    await shot(tab, `farms-two-clusters-${vp}${theme === "night" ? "-night" : ""}`);
    // a mainnet farm
    await tab.goto(`${page0}/#farm/${mainFarm}/mainnet-beta`); await tab.waitForSelector("#fStake", { timeout: 20000 }); await tab.waitForTimeout(1200);
    t = await text();
    const links = await tab.locator("#farm .facts a").evaluateAll((as) => as.map((a) => a.href));
    check(`${tag}: a mainnet farm's page says real funds, frozen and under review, source proven and the bytes' proof in progress, with the link to what is covered; it has no devnet or test-token wording`,
      /Real funds\. This program is frozen and under review/.test(t) && /proven of the Lean source/.test(t) && /in progress/.test(t) && (await tab.locator('#farm .bhead a[href="#assumptions"]').count()) === 1 && /MAINNET · REAL FUNDS/.test(t)
      && !/devnet/i.test(t) && !/test token/i.test(t) && !/faucet/i.test(t) && (await tab.locator("#fFaucet").count()) === 0);
    check(`${tag}: mainnet farm: lSOL staked for $LEAN, each amount in its own decimals (rate 0.0025 $LEAN a slot, budget 5,000, 7 lSOL staked), the Token-2022 mint's extensions listed, explorer links without a cluster`,
      /^lSOL/.test(await fact("Stake token")) && /^\$LEAN/.test(await fact("Reward token")) && /^0\.0025 a slot/.test(await fact("Rate")) && (await fact("Budget (deposited when it opened)")) === "5,000" && (await fact("Total staked")) === "7"
      && /Token-2022, extensions: metadata pointer, token metadata\.$/.test(await fact("its token program")) && links.length > 4 && links.every((l) => /^https:\/\/solscan\.io\//.test(l) && !/cluster=/.test(l)), `${await fact("Rate")} | ${await fact("its token program")}`);
    const pend = Number((await tab.textContent("#fPending")).replace(/,/g, "").match(/[\d.]+/)[0]);
    check(`${tag}: mainnet farm: the wallet's position is found on mainnet (7 lSOL staked), with pending $LEAN computed for mainnet's slot (${pend})`, /^7 lSOL/.test(await fact("Staked")) && pend > 0 && pend <= 5000 && /\$LEAN/.test(await tab.textContent("#fPending")));
    check(`${tag}: mainnet farm: nothing past the screen's edge, no forbidden word`, (await wide()).length === 0 && !FORBIDDEN.test(clean(t)));
    await shot(tab, `farm-mainnet-${vp}${theme === "night" ? "-night" : ""}`);
    // a mainnet farm whose reward token is an unknown Token-2022 mint with a transfer fee and a freeze authority
    await tab.goto(`${page0}/#farm/${riskyFarm}`); await tab.waitForSelector("#fStake", { timeout: 20000 }); await tab.waitForTimeout(800);
    t = await text();
    check(`${tag}: a farm found without its cluster in the address (mainnet is looked at first); its unknown reward mint is shown by address as unverified, its transfer fee and freeze authority as warnings`,
      /MAINNET · REAL FUNDS/.test(t) && /\(unverified\)/.test(await fact("Reward token")) && /transfer fee/.test(await fact("its token program")) && /take, block or shrink/.test(await fact("its token program")) && /metadata and group extensions only/.test(await fact("its token program")) && /it can freeze the vault/.test(t));
    // a devnet farm
    await tab.goto(`${page0}/#farm/${devFarm}/devnet`); await tab.waitForSelector("#fStake", { timeout: 20000 }); await tab.waitForTimeout(800);
    t = await text();
    const dlinks = await tab.locator("#farm .facts a").evaluateAll((as) => as.map((a) => a.href));
    check(`${tag}: a devnet farm's page says devnet beta, test tokens only; its links name the devnet cluster; the wallet's devnet position is shown (400 test stake tokens)`, /Devnet beta, test tokens only/.test(t) && !/Real funds/.test(t)
      && dlinks.filter((l) => /solscan/.test(l)).every((l) => /cluster=devnet/.test(l)) && /^400 test stake token/.test(await fact("Staked")));
    // a farm of devnet's superseded program: marked, and its position still there to claim and exit
    await tab.goto(`${page0}/#farm/${oldFarm}/devnet`); await tab.waitForSelector("#fStake", { timeout: 20000 }); await tab.waitForTimeout(600);
    t = await text();
    check(`${tag}: a farm of the superseded program says so, links the farms in force, and shows the wallet's position with Claim and Exit`, /This farm is on a superseded program/.test(t) && /SUPERSEDED PROGRAM/.test(t) && /^250 /.test(await fact("Staked"))
      && !(await tab.locator("#fClaimExit").isDisabled()) && (await tab.locator("#fExit").isVisible()));
    // the open form on mainnet
    await tab.goto(`${page0}/#farm/open/mainnet-beta`); await tab.waitForSelector("#oGo", { timeout: 20000 });
    await tab.fill("#oStake", "LSoLDHpfdqaM4DSe76EX5Yj72ZT14UgLQFb7964QCib"); await tab.fill("#oReward", "B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111"); await tab.fill("#oTotal", "1000.0000015");
    await tab.waitForFunction(() => /lSOL/.test(document.getElementById("oStakeMsg")?.innerText || "") && document.getElementById("oRewardMsg")?.innerText, null, { timeout: 20000 });
    await tab.waitForTimeout(1200);
    t = await text();
    check(`${tag}: open on mainnet: "real funds"; lSOL is named with 9 decimals; $LEAN, a Token-2022 mint with metadata extensions only, is taken (6 decimals, its extensions listed); a total with more decimals than the token has is not taken`,
      /Mainnet: real funds/.test(t) && /lSOL\. 9 decimals/.test(await tab.textContent("#oStakeMsg")) && /\$LEAN\. 6 decimals/.test(await tab.textContent("#oRewardMsg")) && /Token-2022, extensions: metadata pointer, token metadata\./.test(await tab.textContent("#oRewardMsg"))
      && /at most 6 decimals/.test(await tab.textContent("#oSum")) && !/devnet/i.test(t) && (await wide()).length === 0 && !FORBIDDEN.test(clean(t)));
    // the program's rule for a mint, applied to the STAKE token too (Open never sees it): a transfer-fee mint is refused by the form
    await tab.fill("#oStake", addr("some-2022-mint")); await tab.fill("#oTotal", "10");
    await tab.waitForFunction(() => /refuses this mint/.test(document.getElementById("oStakeMsg")?.innerText || ""), null, { timeout: 20000 });
    await tab.waitForTimeout(900);
    check(`${tag}: open: a stake token whose mint carries an extension the program does not allow (a transfer fee) is refused by the form, with the reason; no budget is offered`,
      /The farm program refuses this mint/.test(await tab.textContent("#oStakeMsg")) && /transfer fee/.test(await tab.textContent("#oStakeMsg")) && /never be staked in/.test(await tab.textContent("#oStakeMsg")) && !/Budget to deposit now/.test(await tab.textContent("#oSum")));
    await tab.fill("#oStake", "LSoLDHpfdqaM4DSe76EX5Yj72ZT14UgLQFb7964QCib");
    await tab.fill("#oReward", "LSoLDHpfdqaM4DSe76EX5Yj72ZT14UgLQFb7964QCib"); await tab.fill("#oTotal", "1000.0000015");
    await tab.waitForFunction(() => /Budget to deposit now/.test(document.getElementById("oSum")?.innerText || ""), null, { timeout: 20000 });
    const sum = (await tab.textContent("#oSum")).replace(/\s+/g, " ");
    check(`${tag}: open on mainnet with a 9-decimal reward: the budget is in lSOL's own units, and the form says by how much it is under the total (a whole number of base units per slot)`, /Budget to deposit now ?999\.\d+ lSOL|Budget to deposit now ?1,000(\.\d+)? lSOL/.test(sum) && /under your total because the program pays a whole number of the token's smallest units \(9 decimals\) per slot/.test(sum), sum.slice(0, 200));
    await shot(tab, `open-mainnet-${vp}${theme === "night" ? "-night" : ""}`);
    check(`${tag}: no console errors on the farm pages`, errors.length === 0, errors.slice(0, 3).join(" | "));
    await ctx.close();
  }
  // the program pages link to their farms
  const { ctx, tab } = await open("desktop", "blue", false);
  await tab.goto(`${page0}/#p/${mainProgram}/mainnet-beta`); await tab.waitForSelector("#program .fgrid", { timeout: 20000 });
  const pt = await tab.evaluate(() => document.getElementById("program").innerText);
  check("the mainnet farm program's page links to its farms and says real funds, under review; it has no devnet wording", (await tab.locator('#program a[href="#farm"]').count()) === 1 && /On mainnet: real funds/.test(pt) && /under review/i.test(pt) && !/Devnet beta/i.test(pt));
  await ctx.close();
}
await browser.close();
demo.kill();
writeFileSync(path.join(out, "README.txt"), `Rendered ${new Date().toISOString()} by web/test/shots.mjs against server/test/demo.mjs (fixture chain).\n`);
console.log(failed ? `${failed} FAILED` : "all flows ok");
process.exit(failed ? 1 : 0);
