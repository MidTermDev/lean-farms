#!/usr/bin/env node
// Lean Launch's MCP server over stdio, for an agent on your own machine:
//   node mcp/stdio.mjs          (from a clone of this repository, after `npm ci --prefix web`)
// Optional: LEAN_LAUNCH_RPC_MAINNET / LEAN_LAUNCH_RPC_DEVNET, your own nodes (https), used instead of the public ones
// named in web/config.js. It holds no key and sends nothing: see web/src/mcp.js.
import { readFileSync } from "node:fs";
import { createInterface } from "node:readline";
import { launchTools, handleMcp } from "../web/src/mcp.js";

const win = {}; new Function("window", readFileSync(new URL("../web/config.js", import.meta.url), "utf8"))(win);
const cfg = win.LPM, mine = { "mainnet-beta": process.env.LEAN_LAUNCH_RPC_MAINNET, devnet: process.env.LEAN_LAUNCH_RPC_DEVNET };
const verify = Object.fromEntries(Object.entries(cfg.verify).map(([c, us]) => [c, mine[c] ? [mine[c]] : us.filter((u) => u.startsWith("https://"))]));
const tools = launchTools({ pins: cfg.launches, verify });
const rl = createInterface({ input: process.stdin });
rl.on("line", async (line) => {
  if (!line.trim()) return;
  let msg; try { msg = JSON.parse(line); } catch { process.stdout.write(JSON.stringify({ jsonrpc: "2.0", id: null, error: { code: -32700, message: "parse error" } }) + "\n"); return; }
  const out = await handleMcp(tools, msg).catch((e) => ({ jsonrpc: "2.0", id: msg.id, error: { code: -32603, message: String(e.message || e) } }));
  if (out) process.stdout.write(JSON.stringify(out) + "\n");
});
