// Boots a fake RPC node with the fixture world and the backend on it (a child process, a fresh data folder), and
// seeds it the way the real pieces would: the sponsors' packages, the provers' archives, and a fake checker that
// answers the job queue with the world's signed records, in their chain order.
import { spawn } from "node:child_process";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { buildWorld, ENV_HASH } from "./world.mjs";
import { startFakeRpc } from "./fake-rpc.mjs";
import { api as checkerApi } from "../../checker/common.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
export const TOKEN = "test-token-" + "x".repeat(20);

export async function boot({ port = 18000 + Math.floor(Math.random() * 900), reveal = 7200, env = {}, world = null, quiet = true, dataDir = null, farm = false, hostile = null } = {}) {
  const W = world || (await buildWorld(undefined, { farm, hostile }));
  const rpc = await startFakeRpc(W.w);
  port += Number(process.env.PORT_SHIFT || 0); // (two runs on one machine: give one a shift)
  const data = dataDir || mkdtempSync(path.join(process.env.SCRATCH || tmpdir(), "lpm-data-"));
  const envs = path.join(data, "envs.json");
  writeFileSync(envs, JSON.stringify([{ name: "lean-4.36.0-kit-0.2.0", digest: `sha256:${ENV_HASH}`, contents: "Lean 4.36.0; lean-solana-kit v0.2.0 (Kit, Spec); lean-svm 0b534f9" }]));
  const child = spawn(process.execPath, [path.join(here, "..", "index.mjs")], {
    env: { PATH: process.env.PATH, STANDARDS_FILE: new URL("./standards.json", import.meta.url).pathname, PORT: String(port), RPC_URL: rpc.url, CLUSTER: "devnet", MARKET_PROGRAM: W.market, MARKET_CONFIG: W.config, TREASURY_PROGRAM: W.treasury,
      TREASURY_CONFIG: W.tconfig, REVEAL_WINDOW: String(reveal), DATA_DIR: data, CHECKER_TOKEN: TOKEN, POLL_MS: "400", ENVS_FILE: envs, ALLOW_LIST: "open", ...env },
    stdio: ["ignore", "pipe", "pipe"],
  });
  const out = [];
  child.stdout.on("data", (c) => { out.push(String(c)); if (!quiet) process.stdout.write(c); });
  child.stderr.on("data", (c) => { out.push(String(c)); if (!quiet || process.env.SERVER_ERR) process.stderr.write(c); });
  const base = `http://127.0.0.1:${port}`;
  for (let i = 0; i < 100; i++) {
    try { const h = await (await fetch(base + "/health")).json(); if (h.indexed_through > 0) break; } catch {}
    await sleep(100);
  }
  return { ...W, rpc, child, base, data, out, port, stop: () => { child.kill(); rpc.server.close(); } };
}

export const api = async (h, p, opts = {}) => {
  const r = await fetch(h.base + p, opts);
  const text = await r.text();
  let json = null; try { json = JSON.parse(text); } catch {}
  return { status: r.status, json, text };
};
const auth = { Authorization: `Bearer ${TOKEN}` };
export const gz = (bytes) => ({ method: "POST", headers: { "Content-Type": "application/gzip" }, body: bytes });

/** The packages of every bounty, the revealed archives, then the checker. */
export async function seed(h, { archives = ["counter:1", "deposit:0", "amm:0", "amm:1", ...Object.keys(h.subs).filter((k) => k.startsWith("farm"))] } = {}) {
  // (uploads are limited per address: the seed comes from a few, as sponsors and provers would)
  let n = 0; const from = (o) => ({ ...o, headers: { ...o.headers, "X-Real-IP": `192.0.2.${1 + (n++ >> 3)}` } });
  for (const name of Object.keys(h.B)) { const r = await api(h, "/api/statements", from(gz(h.pk[name].gz))); if (r.status !== 200) throw new Error(`statement ${name}: ${r.text}`); }
  for (const k of archives) {
    const s = h.subs[k];
    const r = await api(h, `/api/submissions/${s.bounty}/${s.index}/archive`, from(gz(s.archive)));
    if (r.status !== 200) throw new Error(`archive ${k}: ${r.text}`);
  }
  await runChecker(h);
}

/** The checker's side, through the checker's own API client (checker/common.mjs api()): the one format both use. */
export async function runChecker(h, records = h.records) {
  const pending = [...records], held = new Map(), A = checkerApi(h.base, TOKEN);
  const keyOf = (x) => (x.kind === "preflight" ? `p:${x.statementHash ?? x.statement_hash}` : `c:${x.bounty}:${x.index}`);
  for (let tries = 0; pending.length && tries < 100; tries++) {
    for (const j of await A.jobs("build", 20)) {
      const r = records.find((x) => x.kind === "check" && x.bounty === j.bounty && x.index === j.index);
      await A.postExport(j.id, { exitCode: r?.rec.text.includes('"accepted"') ? 0 : 1, log: Buffer.from(r?.log ?? ""), exp: Buffer.from(r?.exportText ?? "") });
    }
    for (const j of await A.jobs("sign", 20)) held.set(keyOf({ ...j, kind: j.type }), j);
    while (pending.length) {
      const j = held.get(keyOf(pending[0]));
      if (!j) break;
      const { rec } = pending[0];
      await A.postResult(j.id, { record: JSON.parse(rec.text), verdict_hash: rec.hash, signature: rec.signature, checker: h.ck.key.publicKey });
      pending.shift();
    }
    if (pending.length) await sleep(300);
  }
  if (pending.length) throw new Error(`the checker could not post ${pending.length} records`);
}
export { auth };
