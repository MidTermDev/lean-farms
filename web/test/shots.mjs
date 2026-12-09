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
    && /Lean AMM \(devnet\)/.test(rowsText[1] || "") && /Upgradeable/.test(rowsText[1]) && rowsText.length === 2 && !(await tab.locator("#dlistUnproven").isVisible()) && (await tab.locator("#dlistUnproven a.drow").count()) === 4);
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
await browser.close();
demo.kill();
writeFileSync(path.join(out, "README.txt"), `Rendered ${new Date().toISOString()} by web/test/shots.mjs against server/test/demo.mjs (fixture chain).\n`);
console.log(failed ? `${failed} FAILED` : "all flows ok");
process.exit(failed ? 1 : 0);
