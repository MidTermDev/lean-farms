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

const views = [["browse", "#"], ["bounty-bytecode", `#b/${B.counter}`], ["bounty-model-lean", `#b/${B.vault}`], ["bounty-awarded", `#b/${B.amm}`], ["bounty-closed", `#b/${B.deposit}`],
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
  for (const [name, hash] of [["browse", "#"], ["bounty-bytecode", `#b/${B.counter}`]]) { await tab.goto(`${page0}/${hash}`); await tab.waitForTimeout(1200); await shot(tab, `${name}-desktop-night`); }
  await ctx.close();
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
