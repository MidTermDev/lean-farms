// The app's two forms for the data-only path (DESIGN.md §3.12) in a headless browser, against the backend on the
// fixture chain: "New bounty" with a slot of the standard and a listed program (no package), then "Submit a proof"
// with an export file. A test wallet is registered through the wallet standard (it returns transactions unsigned;
// the fake chain does not check signatures), and a stand-in for the checker answers the statement's preflight.
//   node web/test/data.mjs [OUT_DIR for screenshots]
// Needs the page's dependencies to bundle it (web/node_modules, or NODE_PATH naming them, with esbuild) and
// playwright-core (PLAYWRIGHT_CORE). Only loopback is reached.
import { spawnSync } from "node:child_process";
import http from "node:http";
import { mkdirSync, mkdtempSync, writeFileSync, readFileSync, existsSync, copyFileSync } from "node:fs";
import path from "node:path";
import { tmpdir } from "node:os";
import { createHash } from "node:crypto";
import { fileURLToPath } from "node:url";
import { boot, seed, api, TOKEN } from "../../server/test/harness.mjs";
import { addr, setProgram, ENV_HASH } from "../../server/test/world.mjs";
import { digest } from "../../server/programdata.mjs";
import { descriptorHash } from "../src/standard.js";
import { PREFLIGHT_KEYS_STD, api as checkerApi } from "../../checker/common.mjs";

const { chromium } = await import(process.env.PLAYWRIGHT_CORE || "/home/ubuntu/site-reorg/tools/node_modules/playwright-core/index.mjs");
const here = path.dirname(fileURLToPath(import.meta.url)), web = path.join(here, ".."), out = process.argv[2] || null;
const scratch = mkdtempSync(path.join(tmpdir(), "lpm-web-data-"));
let failed = 0;
const check = (what, ok, detail = "") => { if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${!ok && detail ? `  (${String(detail).slice(0, 400)})` : ""}`); };
const H = (b) => createHash("sha256").update(b).digest("hex");

// ---- the page, bundled as `npm run build` does ----
const dist = path.join(scratch, "dist"); mkdirSync(dist);
const modules = [path.join(web, "node_modules"), ...(process.env.NODE_PATH || "").split(":").filter(Boolean)].find((d) => existsSync(path.join(d, ".bin", "esbuild")));
if (!modules) { console.log("no esbuild: install web's dependencies (cd web && npm ci), or name them with NODE_PATH"); process.exit(2); }
const b = spawnSync(path.join(modules, ".bin", "esbuild"), ["src/app.js", "--bundle", "--format=esm", "--target=es2020", `--outfile=${path.join(dist, "app.js")}`, "--define:process.env.NODE_ENV=\"production\"", "--define:global=globalThis"], { cwd: web, env: { ...process.env, NODE_PATH: modules }, encoding: "utf8" });
if (b.status !== 0) { console.log(b.stderr); process.exit(1); }
for (const f of ["index.html", "theme.js", "logo.svg"]) copyFileSync(path.join(web, f), path.join(dist, f));

// ---- the backend: a standard with a pinned table, an environment for this path, a listed program ----
const TRUSTED = "7a".repeat(32), ENVN = "lean-4.36.0-kit-0.2.0-nanoda-0.4.33", DATA_ENV_HASH = "9c".repeat(32);
const stds = JSON.parse(readFileSync(new URL("../../server/test/standards.json", import.meta.url), "utf8")), STD = Object.keys(stds)[0];
stds[STD].data = { trusted: TRUSTED };
writeFileSync(path.join(scratch, "standards.json"), JSON.stringify(stds));
writeFileSync(path.join(scratch, "envs.json"), JSON.stringify([{ name: "lean-4.36.0-kit-0.2.0", digest: `sha256:${ENV_HASH}` }, { name: ENVN, digest: `sha256:${DATA_ENV_HASH}`, data: true }]));
const PORT = Number(process.env.PORT || 18520);
const h = await boot({ port: PORT, env: { STANDARDS_FILE: path.join(scratch, "standards.json"), ENVS_FILE: path.join(scratch, "envs.json"), PROGRAMS_REFRESH: "1", PROGRAMS_TICK: "150", ALLOWED_ORIGINS: `http://127.0.0.1:${PORT + 1}` } });
const page0 = `http://127.0.0.1:${PORT + 1}`;
const server = http.createServer((req, res) => {
  const u = new URL(req.url, "http://x");
  if (u.pathname === "/config.js") return res.writeHead(200, { "Content-Type": "text/javascript" }).end(`window.LPM = { api: "${h.base}", cluster: "devnet" };`);
  const f = path.join(dist, u.pathname === "/" ? "index.html" : path.normalize(u.pathname).replace(/^(\.\.[/\\])+/, ""));
  if (!f.startsWith(dist) || !existsSync(f)) return res.writeHead(404).end("not found");
  res.writeHead(200, { "Content-Type": f.endsWith(".js") ? "text/javascript" : f.endsWith(".svg") ? "image/svg+xml" : "text/html; charset=utf-8" }).end(readFileSync(f));
}).listen(PORT + 1, "127.0.0.1");
let browser = null;
try {
  await seed(h);
  Object.assign(h.w, { apply: true, market: h.market, configAddr: h.config }); // (the fake chain makes a sent Post's bounty and counts a sent Submit)
  const so = Buffer.concat([Buffer.from("\x7fELF a program for the app's data-only forms "), Buffer.alloc(700, 9)]), prog = addr("web-data-program"), code = digest(Buffer.concat([so, Buffer.alloc(300)]));
  setProgram(h.w, prog, { so });
  await api(h, "/api/programs", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ address: prog, cluster: "devnet" }) });
  for (let i = 0; i < 50; i++) { const r = (await api(h, `/api/programs/${prog}?cluster=devnet`)).json?.program; if (r?.facts?.code_sha256) break; await new Promise((r) => setTimeout(r, 200)); }
  // the checker's stand-in: signs an ok preflight for whatever standard-slot statement is waiting
  const A = checkerApi(h.base, TOKEN), T = Math.floor(Date.now() / 1000);
  const answer = setInterval(async () => {
    try {
      for (const j of await A.jobs("sign", 20)) {
        if (j.type !== "preflight" || !j.descriptor) continue;
        const d = j.descriptor, rec = h.ck.signRec(Object.fromEntries(PREFLIGHT_KEYS_STD.filter((k) => k !== "prev").map((k) => [k, ({ v: 1, kind: "preflight", cluster: "devnet", statement_hash: descriptorHash(d), env_hash: DATA_ENV_HASH,
          build_hash: d.code_sha256, program: d.program, x_s_sha256: H("table"), kernel_print: `FarmSafety.${d.slot} (FarmSafety.ofBuild Spec.Built.prog) <any adapter: the prover's>`, flags: d.adapter === "any" ? ["ANY_ADAPTER"] : [],
          sanity: { satisfiable: false, discriminates: false }, tools: { decode: "ok" }, chain_match: "match", standard: d.standard, slot: d.slot, level: "bytecode", adapter: d.adapter, result: "ok", reason: "", started: T, finished: T + 3, checker_commit: "c0ffee1" })[k]])));
        await A.postResult(j.id, { record: JSON.parse(rec.text), verdict_hash: rec.hash, signature: rec.signature, checker: h.ck.key.publicKey });
      }
    } catch (e) { console.log("stand-in checker:", e.message); }
  }, 500);

  browser = await chromium.launch();
  const wallet = addr("web-data-wallet");
  const ctx = await browser.newContext({ viewport: { width: 1440, height: 1000 }, reducedMotion: "reduce", locale: "en-US", timezoneId: "UTC" });
  await ctx.route((u) => !["127.0.0.1", "localhost"].includes(u.hostname), (r) => r.abort());
  await ctx.addInitScript(([addr58]) => {
    try { localStorage.setItem("lpm.wallet", "Test wallet"); } catch {}
    const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let n = 0n; for (const c of addr58) n = n * 58n + BigInt(B58.indexOf(c));
    const pk = new Uint8Array(32); for (let i = 31; i >= 0; i--) { pk[i] = Number(n & 255n); n >>= 8n; }
    const account = { address: addr58, publicKey: pk, chains: ["solana:devnet"], features: ["solana:signTransaction"] };
    const w = { version: "1.0.0", name: "Test wallet", icon: "data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHZpZXdCb3g9IjAgMCAxIDEiPjxyZWN0IHdpZHRoPSIxIiBoZWlnaHQ9IjEiIGZpbGw9IiMwMDAyZmQiLz48L3N2Zz4=",
      chains: ["solana:devnet"], accounts: [account], features: {
        "standard:connect": { version: "1.0.0", connect: async () => ({ accounts: [account] }) },
        "standard:events": { version: "1.0.0", on: () => () => {} },
        "solana:signTransaction": { version: "1.0.0", supportedTransactionVersions: ["legacy"], signTransaction: async (...inputs) => inputs.map((i) => ({ signedTransaction: i.transaction })) } } };
    const cb = ({ register }) => register(w);
    addEventListener("wallet-standard:app-ready", (e) => cb(e.detail));
    dispatchEvent(new CustomEvent("wallet-standard:register-wallet", { detail: cb }));
  }, [wallet]);
  const tab = await ctx.newPage();
  tab.on("pageerror", (e) => { failed++; console.log(`page error: ${e.message}`); });
  if (process.env.DEBUG) tab.on("console", (m) => console.log("console:", m.text().slice(0, 300)));
  const shot = async (name) => { if (out) { mkdirSync(out, { recursive: true }); await tab.screenshot({ path: path.join(out, `${name}.png`), fullPage: true }); } };

  // ---- New bounty: a slot of the standard, of a listed program's bytes ----
  await tab.goto(`${page0}/#post`); await tab.waitForTimeout(1500);
  check("the post page offers a slot of the standard without a package, with the standard's slots to choose from", (await tab.locator("#sdBox").isVisible()) && (await tab.locator("#sdSlot option").count()) === Object.keys(stds[STD].slots).length);
  await tab.locator("#sdBox summary").click();
  await tab.selectOption("#sdSlot", "P3"); await tab.fill("#sdProgram", addr("a-program-nobody-listed")); await tab.click("#sdGo");
  await tab.waitForSelector("#pkgInfo .msg.bad", { timeout: 10000 }).catch(() => {});
  check("a program that is not listed is refused in the form, in words", /not listed on that cluster/.test(await tab.locator("#pkgInfo").textContent()));
  await tab.fill("#sdProgram", prog); await tab.click("#sdGo");
  await tab.waitForSelector("#terms:not([hidden])", { timeout: 30000 }).catch(() => {});
  const info = await tab.locator("#pkgInfo").textContent(), pfInfo = await tab.locator("#pfInfo").textContent();
  await shot("data-post");
  check("the statement is made from the form: the slot, the program, its code's digest; any adapter is warned about", /Slot P3/.test(info) && info.includes(String(code.length)) && /any adapter/.test(info) && /degenerate/.test(info), info);
  check("the checker's preflight arrives and the terms open", (await tab.locator("#terms").isVisible()) && /The code on chain is the code this statement names/.test(pfInfo), pfInfo);
  await tab.fill("#tAmount", "0.75"); await tab.waitForTimeout(300);
  await tab.click("#postGo");
  await tab.waitForURL(/#b\//, { timeout: 30000 }).catch(() => {});
  await tab.waitForTimeout(2500); await tab.reload(); await tab.waitForTimeout(1500);
  const bounty = tab.url().split("#b/")[1];
  const bv = bounty ? (await api(h, `/api/bounties/${bounty}`)).json : null;
  await shot("data-bounty");
  check("posting lands on the new bounty: on chain it carries the descriptor's hash, the code's digest, the program and the data environment", !!bv && bv.statement?.data?.slot === "P3" && bv.statement_hash === descriptorHash(bv.statement.data)
    && bv.build_hash === code.sha256 && bv.program_id === prog && bv.env_hash === DATA_ENV_HASH && bv.statement.data.env === ENVN, JSON.stringify(bv)?.slice(0, 400));
  const pageText = await tab.locator("#bounty").textContent();
  check("the bounty's page says what the statement is and how to prove it without uploading code", /of the program's bytes on chain/.test(pageText) && /read as data|reads as data/.test(pageText) && /lf-prove\.mjs export/.test(pageText), pageText.slice(0, 300));

  // ---- Submit a proof: an export ----
  await tab.click("#actSubmit");
  check("the submit dialog asks for an export, not an archive", /Choose the export/.test(await tab.locator("#arcDrop").textContent()));
  await tab.setInputFiles("#arcFile", { name: "solution.tar.gz", mimeType: "application/gzip", buffer: Buffer.from("not gzip at all") });
  await tab.waitForTimeout(400);
  check("a file that is not gzip is refused before anything is committed", /not a gzip file/.test(await tab.locator("#arcInfo").textContent()));
  const upload = readFileSync(path.join(here, "../../checker/test/fixtures/demo-proof.ndjson.gz"));
  await tab.setInputFiles("#arcFile", { name: "upload.ndjson.gz", mimeType: "application/gzip", buffer: upload });
  await tab.waitForTimeout(600);
  const arc = await tab.locator("#arcInfo").textContent();
  check("the export is hashed in the browser (the hash a Submit commits to) and not unpacked", arc.includes(H(upload).slice(0, 8)) && /An export/.test(arc), arc);
  await tab.fill("#payee", addr("web-data-payee")); // (the wallet is this bounty's sponsor here, and a sponsor cannot be the payee)
  await tab.click("#subGo");
  await tab.waitForSelector("#subInfo .msg.ok", { timeout: 40000 }).catch(() => {});
  const subInfo = await tab.locator("#subInfo").textContent();
  await shot("data-submit");
  const sub = (await api(h, `/api/bounties/${bounty}`)).json?.submission_list?.[0];
  check("commit, then the export is uploaded against its on-chain commitment and goes to the checker without waiting for an invitation", /Revealed as #0/.test(subInfo) && /reads it as data/.test(subInfo) && sub?.archive_sha256 === H(upload) && sub.export?.size === upload.length && sub.status === "revealed" && !sub.waiting, `${subInfo} ${JSON.stringify(sub)}`);
  const jobs = (await A.jobs("sign", 20)).filter((j) => j.type === "check" && j.bounty === bounty);
  check("its job is the signer's, with the descriptor", jobs.length === 1 && jobs[0].descriptor?.slot === "P3" && jobs[0].archive_sha256 === H(upload));
  clearInterval(answer);
} finally { if (browser) await browser.close(); server.close(); h.stop(); }
console.log(failed ? `\n${failed} failed` : "\nall passed");
process.exit(failed ? 1 : 0);
