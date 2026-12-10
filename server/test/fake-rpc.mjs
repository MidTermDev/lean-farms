// A fake RPC node serving a world from world.mjs: the reads the indexer, the relay and the watchdog make, and
// sendTransaction (kept in world.sent). Loopback only.
import http from "node:http";
import { createHash } from "node:crypto";
import * as M from "../../web/src/market.js";
import { encodeBounty, encodeConfig, encodeTreasury, encodeReceipt } from "./encode.mjs";

/** With w.apply (the demo, the crank's test), a sent transaction's market Post, Submit, Contribute, Release, Refund and
 * RefundContribution take effect as the program's rules have it (DESIGN.md §10): the bounty account is made or its
 * counter moves, receipts come and go, and the transaction (with Submit's log) is kept for getTransaction. Signatures are not checked. */
function applySent(w, b64, sig) {
  const b = Buffer.from(b64, "base64");
  let o = 0;
  const len = () => { let n = 0, s = 0, x; do { x = b[o++]; n |= (x & 0x7f) << s; s += 7; } while (x & 0x80); return n; };
  const ns = len(); o += 64 * ns;
  if (b[o] & 0x80) o++;
  o += 3;
  const nk = len(), keys = [];
  for (let i = 0; i < nk; i++) { keys.push(M.b58encode(b.subarray(o, o + 32))); o += 32; }
  o += 32;
  const ixs = [];
  for (let i = 0, n = len(); i < n; i++) { const p = b[o++], na = len(), acc = [...b.subarray(o, o + na)]; o += na; const sz = len(); ixs.push({ programIdIndex: p, accounts: acc, data: M.b58encode(b.subarray(o, o + sz)), raw: b.subarray(o, o + sz) }); o += sz; }
  const logs = [], t = Math.floor(Date.now() / 1000), cfg = w.accounts.get(w.configAddr);
  for (const ix of ixs) {
    const prog = keys[ix.programIdIndex], ak = ix.accounts.map((a) => keys[a]);
    if (prog === M.SYSTEM && ix.raw.readUInt32LE(0) === 2) { const a = w.accounts.get(ak[1]); if (a) a.lamports += ix.raw.readBigUInt64LE(4); }
    if (prog !== w.market) continue;
    const d = M.decodeIx(ix.raw, ak);
    if (d?.name === "Post") {
      const c = M.decodeConfig(cfg.data);
      w.accounts.set(ak[1], { owner: w.market, lamports: BigInt(M.BOUNTY_RENT), data: Buffer.from(encodeBounty({ kind: d.kind, vaultBump: d.bump, config: ak[2], sponsor: ak[0],
        refundOwner: d.kind === M.LEAN ? ak[5] : ak[0], vault: d.kind === M.LEAN ? ak[6] : null, feeVault: d.kind === M.LEAN ? null : c.feeVault, expiry: d.expiry || t + c.term, grace: c.grace, delay: c.delay,
        programId: d.programId, buildHash: d.buildHash, statementHash: d.statementHash, envHash: d.envHash })) });
    }
    if (d?.name === "Contribute") {
      // the receipt is made or topped up, the bounty counts it (a SOL bounty's lamports rise by the amount)
      const a = w.accounts.get(ak[1]), bb = M.decodeBounty(a.data), old = w.accounts.get(ak[2]), r = old && M.decodeReceipt(old.data);
      w.accounts.set(ak[2], { owner: w.market, lamports: BigInt(M.RECEIPT_RENT), data: Buffer.from(encodeReceipt({ bounty: ak[1], contributor: ak[0], amount: (r?.amount ?? 0n) + d.amount })) });
      a.data = Buffer.from(encodeBounty({ ...bb, receipts: bb.receipts + (r ? 0 : 1), contributed: bb.contributed + d.amount }));
      if (bb.kind === M.SOL) a.lamports += d.amount;
    }
    if (d?.name === "RefundContribution") {
      // the receipt is gone and no longer counted; its amount leaves the escrow unless the bounty was paid out
      const a = w.accounts.get(ak[0]), bb = M.decodeBounty(a.data), r = M.decodeReceipt(w.accounts.get(ak[1])?.data ?? []);
      if (!r || !M.receiptDue(bb, t)) throw new Error("custom program error: 0x4");
      const owed = bb.state === M.PAID ? 0n : r.amount;
      w.accounts.delete(ak[1]);
      a.data = Buffer.from(encodeBounty({ ...bb, receipts: bb.receipts - 1, contributed: bb.contributed - owed }));
      if (bb.kind === M.SOL) a.lamports -= owed; else if (owed) { const v = w.accounts.get(bb.vault); v.data.writeBigUInt64LE(v.data.readBigUInt64LE(64) - owed, 64); }
    }
    if (d?.name === "Refund") {
      // the sponsor's part leaves; an OPEN bounty becomes REFUNDING; with no receipt left the account is gone
      const a = w.accounts.get(ak[0]), bb = M.decodeBounty(a.data);
      if (!M.refundDue(bb, t)) throw new Error("custom program error: 0x4");
      if (bb.receipts === 0) w.accounts.delete(ak[0]);
      else {
        a.data = Buffer.from(encodeBounty({ ...bb, state: bb.state === M.OPEN ? M.REFUNDING : bb.state }));
        if (bb.kind === M.SOL) a.lamports = bb.base + bb.contributed; else { const v = w.accounts.get(bb.vault); v.data.writeBigUInt64LE(bb.contributed, 64); }
      }
    }
    if (d?.name === "Release") {
      const a = w.accounts.get(ak[0]), bb = M.decodeBounty(a.data);
      if (bb.state !== M.AWARDED || t < bb.awardTime + bb.delay) throw new Error("custom program error: 0x4");
      if (bb.receipts === 0) w.accounts.delete(ak[0]);
      else { a.data = Buffer.from(encodeBounty({ ...bb, state: M.PAID, contributed: 0n })); a.lamports = bb.base; }
    }
    if (d?.name === "Submit") {
      const a = w.accounts.get(ak[1]), bb = M.decodeBounty(a.data);
      logs.push(`Program ${w.market} invoke [1]`, `Program log: 0x4c504d53, 0x${bb.submissions.toString(16)}, 0x0, 0x0, 0x0`, `Program ${w.market} success`);
      a.data = Buffer.from(encodeBounty({ ...bb, submissions: bb.submissions + 1 }));
    }
  }
  w.txs.push({ sig, keys, tx: { slot: (w.slot += 10), blockTime: t, transaction: { signatures: [sig], message: { accountKeys: keys, instructions: ixs.map(({ raw, ...x }) => x) } },
    meta: { err: null, fee: 5000, logMessages: logs, innerInstructions: [], preBalances: keys.map(() => 0), postBalances: keys.map(() => 0), preTokenBalances: [], postTokenBalances: [] } } });
}

/** `refuse`: methods this node answers with an error (a public node that does not serve them). */
export function startFakeRpc(w, port = 0, { refuse = [] } = {}) {
  const account = (a, slice) => {
    if (!a) return null;
    const data = slice ? a.data.subarray(slice.offset, slice.offset + slice.length) : a.data;
    return { owner: a.owner, lamports: Number(a.lamports), data: [data.toString("base64"), "base64"], executable: !!a.executable, rentEpoch: 0, space: a.data.length };
  };
  const methods = {
    getAccountInfo: ([k, o]) => ({ context: { slot: w.slot }, value: account(w.accounts.get(k), o?.dataSlice) }),
    getMultipleAccounts: ([ks, o]) => ({ context: { slot: w.slot }, value: ks.map((k) => account(w.accounts.get(k), o?.dataSlice)) }),
    getBalance: ([k]) => ({ context: { slot: w.slot }, value: Number(w.accounts.get(k)?.lamports ?? 0) }),
    getProgramAccounts: ([p, o]) => [...w.accounts.entries()].filter(([, a]) => a.owner === p && (o?.filters || []).every((f) =>
      f.dataSize != null ? a.data.length === f.dataSize : Buffer.from(M.b58decode(f.memcmp.bytes)).equals(a.data.subarray(f.memcmp.offset, f.memcmp.offset + M.b58decode(f.memcmp.bytes).length))))
      .map(([pubkey, a]) => ({ pubkey, account: account(a, o?.dataSlice) })),
    getSignaturesForAddress: ([k, o = {}]) => {
      let list = w.txs.filter((t) => t.keys.includes(k)).reverse();
      if (o.before) { const i = list.findIndex((t) => t.sig === o.before); list = i < 0 ? [] : list.slice(i + 1); }
      if (o.until) { const i = list.findIndex((t) => t.sig === o.until); if (i >= 0) list = list.slice(0, i); }
      return list.slice(0, o.limit || 1000).map((t) => ({ signature: t.sig, slot: t.tx.slot, blockTime: t.tx.blockTime, err: t.tx.meta.err, confirmationStatus: "confirmed" }));
    },
    getTransaction: ([s]) => w.txs.find((t) => t.sig === s)?.tx ?? null,
    getLatestBlockhash: () => ({ context: { slot: w.slot }, value: { blockhash: M.b58encode(createHash("sha256").update(`bh${w.slot}`).digest()), lastValidBlockHeight: w.slot + 150 } }),
    sendTransaction: ([b64]) => { w.sent.push(b64); const sig = M.b58encode(createHash("sha512").update(b64).digest()); if (w.apply) applySent(w, b64, sig); return sig; },
    getSignatureStatuses: ([sigs]) => ({ context: { slot: w.slot }, value: sigs.map(() => ({ confirmationStatus: "confirmed", confirmations: null, err: null, slot: w.slot })) }),
    getRecentPerformanceSamples: ([n = 1]) => Array.from({ length: Math.min(n, 4) }, () => ({ numSlots: 150, samplePeriodSecs: 60, numTransactions: 1, slot: w.slot })),
    getSlot: () => w.slot, getBlockHeight: () => w.slot, getMinimumBalanceForRentExemption: ([n]) => Number(M.rent(n)),
    getTokenAccountsByOwner: () => ({ context: { slot: w.slot }, value: [] }),
    getTokenAccountBalance: ([k]) => ({ context: { slot: w.slot }, value: { amount: String(w.accounts.get(k)?.data.readBigUInt64LE(64) ?? 0), decimals: 6 } }),
  };
  w.calls = 0;
  const server = http.createServer((req, res) => {
    // (a browser page may ask it directly, as the site asks the nodes in its config.js)
    const cors = { "Access-Control-Allow-Origin": "*", "Access-Control-Allow-Headers": "content-type" };
    if (req.method === "OPTIONS") { res.writeHead(204, cors).end(); return; }
    let body = "";
    req.on("data", (c) => (body += c));
    req.on("end", () => {
      let j; try { j = JSON.parse(body); } catch { res.writeHead(400).end(); return; }
      w.calls++;
      const f = refuse.includes(j.method) ? () => { throw new Error("this node does not serve that method"); } : methods[j.method];
      let out;
      try { out = f ? { jsonrpc: "2.0", id: j.id, result: f(j.params || []) } : { jsonrpc: "2.0", id: j.id, error: { code: -32601, message: `fake: no ${j.method}` } }; }
      catch (e) { out = { jsonrpc: "2.0", id: j.id, error: { code: -32000, message: `fake: ${e.message}` } }; }
      res.writeHead(200, { "Content-Type": "application/json", ...cors }).end(JSON.stringify(out));
    });
  });
  return new Promise((r) => server.listen(port, "127.0.0.1", () => r({ server, url: `http://127.0.0.1:${server.address().port}` })));
}
