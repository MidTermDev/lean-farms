// A fake RPC node serving a world from world.mjs: the reads the indexer, the relay and the watchdog make, and
// sendTransaction (kept in world.sent). Loopback only.
import http from "node:http";
import { createHash } from "node:crypto";
import * as M from "../../web/src/market.js";

export function startFakeRpc(w, port = 0) {
  const account = (a, slice) => {
    if (!a) return null;
    const data = slice ? a.data.subarray(slice.offset, slice.offset + slice.length) : a.data;
    return { owner: a.owner, lamports: Number(a.lamports), data: [data.toString("base64"), "base64"], executable: false, rentEpoch: 0, space: a.data.length };
  };
  const methods = {
    getAccountInfo: ([k, o]) => ({ context: { slot: w.slot }, value: account(w.accounts.get(k), o?.dataSlice) }),
    getMultipleAccounts: ([ks, o]) => ({ context: { slot: w.slot }, value: ks.map((k) => account(w.accounts.get(k), o?.dataSlice)) }),
    getBalance: ([k]) => ({ context: { slot: w.slot }, value: Number(w.accounts.get(k)?.lamports ?? 0) }),
    getProgramAccounts: ([p, o]) => [...w.accounts.entries()].filter(([, a]) => a.owner === p && (o?.filters || []).every((f) =>
      f.dataSize != null ? a.data.length === f.dataSize : Buffer.from(M.decode58(f.memcmp.bytes)).equals(a.data.subarray(f.memcmp.offset, f.memcmp.offset + M.decode58(f.memcmp.bytes).length))))
      .map(([pubkey, a]) => ({ pubkey, account: account(a, o?.dataSlice) })),
    getSignaturesForAddress: ([k, o = {}]) => {
      let list = w.txs.filter((t) => t.keys.includes(k)).reverse();
      if (o.before) { const i = list.findIndex((t) => t.sig === o.before); list = i < 0 ? [] : list.slice(i + 1); }
      if (o.until) { const i = list.findIndex((t) => t.sig === o.until); if (i >= 0) list = list.slice(0, i); }
      return list.slice(0, o.limit || 1000).map((t) => ({ signature: t.sig, slot: t.tx.slot, blockTime: t.tx.blockTime, err: t.tx.meta.err, confirmationStatus: "confirmed" }));
    },
    getTransaction: ([s]) => w.txs.find((t) => t.sig === s)?.tx ?? null,
    getLatestBlockhash: () => ({ context: { slot: w.slot }, value: { blockhash: M.encode58(createHash("sha256").update(`bh${w.slot}`).digest()), lastValidBlockHeight: w.slot + 150 } }),
    sendTransaction: ([b64]) => { w.sent.push(b64); return M.encode58(createHash("sha512").update(b64).digest()); },
    getSignatureStatuses: ([sigs]) => ({ context: { slot: w.slot }, value: sigs.map(() => ({ confirmationStatus: "confirmed", err: null, slot: w.slot })) }),
    getSlot: () => w.slot, getBlockHeight: () => w.slot, getMinimumBalanceForRentExemption: ([n]) => M.rent(n),
    getTokenAccountsByOwner: () => ({ context: { slot: w.slot }, value: [] }),
    getTokenAccountBalance: ([k]) => ({ context: { slot: w.slot }, value: { amount: String(w.accounts.get(k)?.data.readBigUInt64LE(64) ?? 0), decimals: 6 } }),
  };
  w.calls = 0;
  const server = http.createServer((req, res) => {
    let body = "";
    req.on("data", (c) => (body += c));
    req.on("end", () => {
      let j; try { j = JSON.parse(body); } catch { res.writeHead(400).end(); return; }
      w.calls++;
      const f = methods[j.method];
      let out;
      try { out = f ? { jsonrpc: "2.0", id: j.id, result: f(j.params || []) } : { jsonrpc: "2.0", id: j.id, error: { code: -32601, message: `fake: no ${j.method}` } }; }
      catch (e) { out = { jsonrpc: "2.0", id: j.id, error: { code: -32000, message: `fake: ${e.message}` } }; }
      res.writeHead(200, { "Content-Type": "application/json" }).end(JSON.stringify(out));
    });
  });
  return new Promise((r) => server.listen(port, "127.0.0.1", () => r({ server, url: `http://127.0.0.1:${server.address().port}` })));
}
