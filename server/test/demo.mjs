// A local demo of the whole app on the fixture chain, for screenshots and trying the page by hand: the backend on
// PORT (default 18500), seeded; a fake checker that answers new preflights; the built page (web/dist) on PORT+1,
// pointed at the backend. The fake chain applies the page's own Post and Submit transactions (signatures unchecked).
//   (cd web && npm run build) && node server/test/demo.mjs      then open http://127.0.0.1:18501
import http from "node:http";
import { readFileSync } from "node:fs";
import path from "node:path";
import { gunzipSync } from "node:zlib";
import { fileURLToPath } from "node:url";
import { boot, seed, api, auth } from "./harness.mjs";
import { readTar, checkPackage } from "../../web/src/pkg.js";
import { ENV_HASH, addr, newWorld, setProgram, LOADER_V2 } from "./world.mjs";
import { startFakeRpc } from "./fake-rpc.mjs";
import { addFarm } from "./farmworld.mjs";
import * as site from "../../web/test/site.mjs";

const PORT = Number(process.env.PORT || 18500);
// the directory's other cluster: a second fake node with a "mainnet" AMM (upgradeable) and an old frozen program
const main = newWorld(), mainRpc = await startFakeRpc(main);
setProgram(main, addr("mainnet-amm"), { so: Buffer.from("the mainnet build of the AMM ".repeat(900)), authority: addr("mainnet-authority"), slot: 381_204_377 });
setProgram(main, addr("old-program"), { so: Buffer.from("an old program ".repeat(300)), loader: LOADER_V2 });
// the reference farm on both clusters: on "mainnet" a frozen farm program with one farm, lSOL (SPL Token, 9 decimals)
// staked for $LEAN (Token-2022 with its two metadata extensions, 6 decimals), and a second farm whose reward token
// is an unknown Token-2022 mint with a transfer fee and a freeze authority; on devnet one farm of two test tokens.
// The test wallet (prover-a) has a position in each.
export const FARMS = { main: addr("mainnet-farm-program"), lean: "B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111", lsol: "LSoLDHpfdqaM4DSe76EX5Yj72ZT14UgLQFb7964QCib" };
setProgram(main, FARMS.main, { so: Buffer.from("the mainnet build of the reference farm ".repeat(400)), authority: null, slot: 381_500_000 });
const me = addr("prover-a");
FARMS.mainFarm = addFarm(main, { program: FARMS.main, name: "lsol-lean", stake: { mint: FARMS.lsol, decimals: 9 }, reward: { mint: FARMS.lean, decimals: 6, token2022: true, extensions: [[18, 64], [19, 120]] },
  rate: 2500, start: 299_900_000, end: 301_900_000, total: 7_000_000_000n, positions: [{ owner: me, amount: 7_000_000_000n }] }).farm;
FARMS.riskyFarm = addFarm(main, { program: FARMS.main, name: "risky", stake: { mint: FARMS.lsol, decimals: 9 }, reward: { mint: addr("some-2022-mint"), decimals: 2, token2022: true, extensions: [[1, 108], [19, 80]], freezeAuthority: addr("a-freezer"), mintAuthority: addr("a-minter") },
  rate: 40, start: 299_950_000, end: 300_400_000 }).farm;
const h = await boot({ port: PORT, quiet: true, farm: true, env: { MAINNET_RPC_URL: mainRpc.url, PROGRAMS_REFRESH: "20", PROGRAMS_TICK: "500", FARM_PROGRAM: addr("farm-program"), FARM_PROGRAM_MAINNET: FARMS.main, FARM_TOKEN2022: "mainnet-beta,devnet", FARM_PROGRAM_SUPERSEDED: addr("old-farm-program"),
  FARM_STAKE_MINT: addr("test-stake-mint"), FARM_REWARD_MINT: addr("test-reward-mint") } });
// devnet's earlier farm program (superseded), with one farm the wallet still has a position in
setProgram(h.w, addr("old-farm-program"), { so: Buffer.from("an earlier build of the reference farm ".repeat(300)), authority: null, slot: 299_500_000 });
FARMS.oldFarm = addFarm(h.w, { program: addr("old-farm-program"), name: "old", stake: { mint: addr("old-stake-mint"), decimals: 6 }, reward: { mint: addr("old-reward-mint"), decimals: 6 },
  rate: 10000, start: 299_800_000, end: 304_000_000, total: 250_000_000n, positions: [{ owner: me, amount: 250_000_000n }], legacy: true }).farm;
FARMS.devFarm = addFarm(h.w, { program: h.farmProgram, name: "dev", stake: { mint: addr("test-stake-mint"), decimals: 6, mintAuthority: addr("faucet") }, reward: { mint: addr("test-reward-mint"), decimals: 6 },
  rate: 10000, start: 299_990_000, end: 305_000_000, total: 400_000_000n, positions: [{ owner: me, amount: 400_000_000n }] }).farm;
Object.assign(h.w, { apply: true, market: h.market, configAddr: h.config });
await seed(h);
for (const b of [{ address: h.farmProgram, cluster: "devnet", name: "Reference farm", url: "https://farms.leanclient.app/", description: "Stake one token, earn another. No owner, no parameters to change, no upgrade key." },
  { address: addr("amm-program"), cluster: "devnet", name: "Lean AMM (devnet)" }, { address: addr("counter-program"), cluster: "devnet", name: "Counter template" },
  { address: FARMS.main, cluster: "mainnet-beta", name: "Lean Proofs reference farm" },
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

http.createServer((req, res) => {
  const u = new URL(req.url, "http://x");
  // (the demo's one node stands in for the nodes asked directly; on "mainnet" its fake node, asked twice; the market,
  // config and mint and the farm programs are pinned as on the site)
  if (u.pathname === "/config.js") return res.writeHead(200, { "Content-Type": "text/javascript" }).end(`window.LPM = { api: "${h.base}", cluster: "devnet", markets: { devnet: { program: "${h.market}", config: "${h.config}", mint: "${h.leanMint}" } }, farms: { devnet: { program: "${h.farmProgram}", superseded: ["${addr("old-farm-program")}"], token2022: true }, "mainnet-beta": { program: "${FARMS.main}", superseded: [], token2022: true } }, verify: { devnet: ["${h.base}/api/rpc"], "mainnet-beta": ["${mainRpc.url}/a", "${mainRpc.url}/b"] }, verifyMin: { devnet: 1 } };`);
  const r = site.resolve("localhost", u.pathname); // the build's files, and vercel.json's rewrites of the pages' paths
  if (!r?.file) return res.writeHead(404).end("not found");
  res.writeHead(200, { "Content-Type": r.type }).end(readFileSync(r.file));
}).listen(PORT + 1, "127.0.0.1", () => console.log(`demo: backend ${h.base}, page http://127.0.0.1:${PORT + 1} farms ${JSON.stringify(FARMS)}`));
// DEMO_UPGRADE=1: twenty seconds in, the devnet AMM is upgraded (its proof goes stale at the next reading)
if (process.env.DEMO_UPGRADE) setTimeout(() => setProgram(h.w, addr("amm-program"), { so: Buffer.from("an upgraded AMM build ".repeat(80)), authority: addr("amm-upgrade-authority"), slot: 300_700_000 }), 20000);
process.on("SIGTERM", () => { h.stop(); process.exit(0); });
process.on("SIGINT", () => { h.stop(); process.exit(0); });
