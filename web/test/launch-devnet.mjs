// The launch pages against devnet itself, read-only: web/dist (its own config.js: the pinned devnet programs, the
// public devnet and mainnet nodes it asks directly) served here; every request but those nodes, this site's backend and the fonts
// refused; no wallet, nothing sent. The list must show the launches of lean-launch's devnet e2e run (devnet.json), and
// each program's F2 read as "frozen · pinned build".
//   node web/test/launch-devnet.mjs [OUT_DIR] [devnet.json]      (needs web/dist: cd web && npm run build)
import http from "node:http";
import { mkdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { handler } from "./site.mjs";

const { chromium } = await import(process.env.PLAYWRIGHT_CORE || "/home/ubuntu/site-reorg/tools/node_modules/playwright-core/index.mjs");
const here = path.dirname(fileURLToPath(import.meta.url)), out = process.argv[2] || path.join(here, "shots");
mkdirSync(out, { recursive: true });
const dj = JSON.parse(readFileSync(process.argv[3] || "/home/ubuntu/lean-launch/devnet.json", "utf8")), launches = Object.entries(dj.e2e.launches).filter(([k, x]) => x.launch && k !== "exec-amm");
const server = http.createServer(handler()).listen(0, "127.0.0.1"); await new Promise((r) => server.on("listening", r));
const page0 = `http://127.0.0.1:${server.address().port}`, ALLOW = ["127.0.0.1", "api.devnet.solana.com", "devnet.rpcpool.com", "solana-rpc.publicnode.com", "solana.leorpc.com", "lpm-api-production.up.railway.app", "fonts.googleapis.com", "fonts.gstatic.com"];
let failed = 0;
const check = (what, ok, detail = "") => { if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${!ok && detail ? ` (${detail})` : ""}`); };
const browser = await chromium.launch();
for (const vp of ["desktop", "mobile"]) {
  const ctx = await browser.newContext({ viewport: vp === "desktop" ? { width: 1440, height: 900 } : { width: 390, height: 844 }, isMobile: vp === "mobile", locale: "en-US", timezoneId: "UTC" });
  await ctx.route((u) => !ALLOW.includes(u.hostname), (r) => r.abort());
  const tab = await ctx.newPage(), errors = [], sent = [];
  tab.on("pageerror", (e) => errors.push(e.message));
  tab.on("request", (r) => { const b = r.postData() || ""; if (/sendTransaction|requestAirdrop/.test(b)) sent.push(r.url()); });
  await tab.goto(`${page0}/launch`); await tab.waitForFunction(() => document.querySelector("#launch .lcard, #launch .placeholder") && !document.querySelector("#launch .spin"), null, { timeout: 90000 });
  await tab.waitForTimeout(1500);
  const t = await tab.evaluate(() => document.getElementById("view-launch").innerText), hrefs = await tab.locator("#launch a.lcard").evaluateAll((as) => as.map((a) => a.getAttribute("href")));
  const found = launches.filter(([, x]) => hrefs.some((h) => h.includes(x.launch)));
  check(`${vp}: /launch lists the devnet e2e launches, read from the chain (${found.length} of ${launches.length}: ${found.map(([k]) => k).join(", ")})`, found.length === launches.length, hrefs.slice(0, 3).join(" "));
  check(`${vp}: every launch program reads frozen · pinned build (F2, through the pinned public nodes); mainnet deployed (not "not deployed yet")`, /frozen · pinned build/i.test(t) && !/not the pinned build|upgradeable/i.test(t) && !/not deployed yet/.test(t));
  await tab.screenshot({ path: path.join(out, `devnet-list-${vp}.png`), fullPage: true });
  for (const k of ["cpmm-a", "damm-a", "amm-proto", "amm-refund"]) {
    const x = dj.e2e.launches[k]; if (!x) continue;
    await tab.goto(`${page0}/launch/${x.launch}/devnet`); await tab.waitForFunction(() => document.querySelector("#launch .ltime") || (document.querySelector("#launch .empty-state") && !document.querySelector("#launch .spin")), null, { timeout: 90000 }); await tab.waitForTimeout(1500);
    const p = await tab.evaluate(() => document.getElementById("view-launch").innerText);
    check(`${vp}: ${k}: the launch page loads its record from devnet; the launch program frozen and of the pinned build${x.pool ? "; its pool on chain" : ""}`, /frozen and of the build pinned in this site/.test(p) && /read: frozen, pinned build/i.test(p) && (!x.pool || p.includes(x.pool.slice(0, 4))), p.slice(0, 300));
    await tab.screenshot({ path: path.join(out, `devnet-${k}-${vp}.png`), fullPage: true });
  }
  check(`${vp}: no page error, nothing sent`, errors.length === 0 && sent.length === 0, `${errors.slice(0, 2)} ${sent.slice(0, 2)}`);
  await ctx.close();
}
await browser.close(); server.close();
console.log(failed ? `${failed} FAILED` : "devnet read-only ok");
process.exit(failed ? 1 : 0);
