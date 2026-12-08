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

const here = path.dirname(fileURLToPath(import.meta.url));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
export const TOKEN = "test-token-" + "x".repeat(20);

export async function boot({ port = 18000 + Math.floor(Math.random() * 900), reveal = 7200, env = {}, world = null, quiet = true, dataDir = null } = {}) {
  const W = world || (await buildWorld());
  const rpc = await startFakeRpc(W.w);
  const data = dataDir || mkdtempSync(path.join(process.env.SCRATCH || tmpdir(), "lpm-data-"));
  const envs = path.join(data, "envs.json");
  writeFileSync(envs, JSON.stringify([{ name: "lean-4.36.0-kit-0.2.0", digest: `sha256:${ENV_HASH}`, contents: "Lean 4.36.0; lean-solana-kit v0.2.0 (Kit, Spec); lean-svm 0b534f9" }]));
  const child = spawn(process.execPath, [path.join(here, "..", "index.mjs")], {
    env: { PATH: process.env.PATH, PORT: String(port), RPC_URL: rpc.url, CLUSTER: "devnet", MARKET_PROGRAM: W.market, MARKET_CONFIG: W.config, TREASURY_PROGRAM: W.treasury,
      TREASURY_CONFIG: W.tconfig, REVEAL_WINDOW: String(reveal), DATA_DIR: data, CHECKER_TOKEN: TOKEN, POLL_MS: "400", ENVS_FILE: envs, ...env },
    stdio: ["ignore", "pipe", "pipe"],
  });
  const out = [];
  child.stdout.on("data", (c) => { out.push(String(c)); if (!quiet) process.stdout.write(c); });
  child.stderr.on("data", (c) => { out.push(String(c)); if (!quiet) process.stderr.write(c); });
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
export async function seed(h, { archives = ["counter:1", "deposit:0", "amm:0", "amm:1"] } = {}) {
  for (const name of Object.keys(h.B)) { const r = await api(h, "/api/statements", gz(h.pk[name].gz)); if (r.status !== 200) throw new Error(`statement ${name}: ${r.text}`); }
  for (const k of archives) {
    const s = h.subs[k];
    const r = await api(h, `/api/submissions/${s.bounty}/${s.index}/archive`, gz(s.archive));
    if (r.status !== 200) throw new Error(`archive ${k}: ${r.text}`);
  }
  await runChecker(h);
}

export async function runChecker(h, records = h.records) {
  const pending = [...records], held = new Map();
  const keyOf = (x) => (x.kind === "preflight" ? `p:${x.statementHash ?? x.statement_hash}` : `c:${x.bounty}:${x.index}`);
  for (let tries = 0; pending.length && tries < 100; tries++) {
    for (const j of (await api(h, "/internal/jobs?role=build&limit=20", { headers: auth })).json.jobs) {
      const r = records.find((x) => x.kind === "check" && x.bounty === j.bounty && x.index === j.index);
      await api(h, `/internal/jobs/${j.id}/export`, { method: "POST", headers: { ...auth, "Content-Type": "application/json" },
        body: JSON.stringify({ exit_code: r?.rec.text.includes('"accepted"') ? 0 : 1, log: r?.log ?? "", export: r?.exportText ?? "" }) });
    }
    for (const j of (await api(h, "/internal/jobs?role=sign&limit=20", { headers: auth })).json.jobs) held.set(keyOf({ ...j, kind: j.type }), j);
    while (pending.length) {
      const j = held.get(keyOf(pending[0]));
      if (!j) break;
      const r = await api(h, `/internal/jobs/${j.id}/result`, { method: "POST", headers: { ...auth, "Content-Type": "application/json" },
        body: JSON.stringify({ record: JSON.parse(pending[0].rec.text), signature: pending[0].rec.signature, verdict_hash: pending[0].rec.hash }) });
      if (r.status !== 200) throw new Error(`result: ${r.text}`);
      pending.shift();
    }
    if (pending.length) await sleep(300);
  }
  if (pending.length) throw new Error(`the checker could not post ${pending.length} records`);
}
export { auth };
