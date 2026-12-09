// A local demo of the whole app on the fixture chain, for screenshots and trying the page by hand: the backend on
// PORT (default 18500), seeded; a fake checker that answers new preflights; the built page (web/dist) on PORT+1,
// pointed at the backend. The fake chain applies the page's own Post and Submit transactions (signatures unchecked).
//   (cd web && npm run build) && node server/test/demo.mjs      then open http://127.0.0.1:18501
import http from "node:http";
import { readFileSync, existsSync } from "node:fs";
import path from "node:path";
import { gunzipSync } from "node:zlib";
import { fileURLToPath } from "node:url";
import { boot, seed, api, auth } from "./harness.mjs";
import { readTar, checkPackage } from "../../web/src/pkg.js";
import { ENV_HASH, addr, newWorld, setProgram, LOADER_V2 } from "./world.mjs";
import { startFakeRpc } from "./fake-rpc.mjs";

const PORT = Number(process.env.PORT || 18500);
const dist = path.join(path.dirname(fileURLToPath(import.meta.url)), "../../web/dist");
// the directory's other cluster: a second fake node with a "mainnet" AMM (upgradeable) and an old frozen program
const main = newWorld(), mainRpc = await startFakeRpc(main);
setProgram(main, addr("mainnet-amm"), { so: Buffer.from("the mainnet build of the AMM ".repeat(900)), authority: addr("mainnet-authority"), slot: 381_204_377 });
setProgram(main, addr("old-program"), { so: Buffer.from("an old program ".repeat(300)), loader: LOADER_V2 });
const h = await boot({ port: PORT, quiet: true, farm: true, env: { MAINNET_RPC_URL: mainRpc.url, PROGRAMS_REFRESH: "20", PROGRAMS_TICK: "500" } });
Object.assign(h.w, { apply: true, market: h.market, configAddr: h.config });
await seed(h);
for (const b of [{ address: h.farmProgram, cluster: "devnet", name: "Reference farm", url: "https://farms.leanclient.app/", description: "Stake one token, earn another. No owner, no parameters to change, no upgrade key." },
  { address: addr("amm-program"), cluster: "devnet", name: "Lean AMM (devnet)" }, { address: addr("counter-program"), cluster: "devnet", name: "Counter template" },
  { address: addr("mainnet-amm"), cluster: "mainnet-beta", name: "Lean AMM", url: "https://amm.leanclient.app/", description: "A constant-product pool written in Lean." }, { address: addr("old-program"), cluster: "mainnet-beta" }]) {
  const r = await api(h, "/api/programs", { method: "POST", headers: { "Content-Type": "application/json", "X-Real-IP": `203.0.113.${b.address.charCodeAt(1)}` }, body: JSON.stringify(b) });
  if (r.status !== 200) console.log("demo listing:", r.text);
}

{ const r = await api(h, `/api/programs/${h.farmProgram}/mints`, { method: "POST", headers: { "Content-Type": "application/json", "X-Real-IP": "203.0.113.200" }, body: JSON.stringify({ cluster: "devnet", mint: addr("stake-mint") }) }); if (r.status !== 200) console.log("demo mint:", r.text); }
// a second row under the same self-described name as the farm's: another address, another tier
{ const r = await api(h, "/api/programs", { method: "POST", headers: { "Content-Type": "application/json", "X-Real-IP": "203.0.113.201" }, body: JSON.stringify({ address: "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb", cluster: "devnet", name: "Reference farm" }) }); if (r.status !== 200) console.log("demo listing:", r.text); }

// later preflights: accepted, flagged as the package warrants, with Bounty.Target's source line as the "kernel print"
setInterval(async () => {
  try {
    for (const j of (await api(h, "/internal/jobs?role=sign&limit=5", { headers: auth })).json.jobs) {
      if (j.type !== "preflight") continue;
      const gz = Buffer.from(await (await fetch(`${h.base}/internal/files/${j.statement_file}`, { headers: auth })).arrayBuffer());
      const p = await checkPackage(readTar(gunzipSync(gz)));
      const src = new TextDecoder().decode(p.files.find((f) => f.path === "Bounty.lean").data);
      const line = /def\s+(?:Bounty\.)?Target\s*:\s*Prop\s*:=\s*([\s\S]*?)\n\s*\n|def\s+(?:Bounty\.)?Target\s*:\s*Prop\s*:=\s*(.*)/.exec(src);
      const rec = h.ck.preflight({ statementHash: j.statement_hash, envHash: ENV_HASH, buildHash: p.buildHash, program: p.meta.program, print: `def Bounty.Target : Prop := ${(line?.[1] || line?.[2] || "").trim().replace(/\s+/g, " ")}`,
        flags: [...(p.buildHash ? [] : ["MODEL_LEVEL"]), ...(p.files.some((f) => f.path === "Bounty/Sanity.lean") ? [] : ["NO_SANITY"])], chainMatch: p.buildHash ? "match" : "none", t: Math.floor(Date.now() / 1000) - 40 });
      await api(h, `/internal/jobs/${j.id}/result`, { method: "POST", headers: { ...auth, "Content-Type": "application/json" }, body: JSON.stringify({ record: JSON.parse(rec.text), signature: rec.signature }) });
    }
  } catch (e) { console.log("demo checker:", e.message); }
}, 2000);

const types = { ".html": "text/html", ".js": "text/javascript", ".svg": "image/svg+xml", ".css": "text/css" };
http.createServer((req, res) => {
  const u = new URL(req.url, "http://x");
  if (u.pathname === "/config.js") return res.writeHead(200, { "Content-Type": "text/javascript" }).end(`window.LPM = { api: "${h.base}", cluster: "devnet" };`);
  const f = path.join(dist, u.pathname === "/" ? "index.html" : path.normalize(u.pathname).replace(/^(\.\.[/\\])+/, ""));
  if (!f.startsWith(dist) || !existsSync(f)) return res.writeHead(404).end("not found");
  res.writeHead(200, { "Content-Type": types[path.extname(f)] || "application/octet-stream" }).end(readFileSync(f));
}).listen(PORT + 1, "127.0.0.1", () => console.log(`demo: backend ${h.base}, page http://127.0.0.1:${PORT + 1}`));
// DEMO_UPGRADE=1: twenty seconds in, the devnet AMM is upgraded (its proof goes stale at the next reading)
if (process.env.DEMO_UPGRADE) setTimeout(() => setProgram(h.w, addr("amm-program"), { so: Buffer.from("an upgraded AMM build ".repeat(80)), authority: addr("amm-upgrade-authority"), slot: 300_700_000 }), 20000);
process.on("SIGTERM", () => { h.stop(); process.exit(0); });
process.on("SIGINT", () => { h.stop(); process.exit(0); });
