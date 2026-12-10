#!/usr/bin/env node
// The watchdog (DESIGN.md §6.1): anyone can run it, with an RPC node of their own. For every Award of the market it
// reads the Submit of that index from the chain and checks the commitment and payee, fetches the verdict record by
// its hash from the backend and checks the hash, the checker's signature, the fields and the record chain. It
// alerts on any mismatch and, while the veto window is open, prints the Veto instruction for the admin to sign.
// It also reports every SetConfig (admin or checker changes; a new checker is in force only from the config's
// next_from, after the veto window). It trusts the backend for nothing it can check.
//
//   node scripts/watch.mjs --rpc URL --api URL --market PROGRAM --config CONFIG [--once] [--interval 60] [--webhook URL]
//                          [--from UNIX_TIME] [--skew SECONDS]
//   (or RPC_URL, API_URL, MARKET_PROGRAM, MARKET_CONFIG, WEBHOOK_URL, WATCH_FROM in the environment)
//                          [--refuse-after SECONDS]
// A lower index resolved by a `refused` record (the checker gave no verdict on it: the stalling fix) does not make an
// Award wrong, but it is reported as a WARNING with the reason and the record, for review while the veto window is
// open: it is the one way the checker passes an earlier prover over without judging the proof. A refused record
// signed earlier than --refuse-after (REFUSE_AFTER; else the backend's /api/config refuse_after) after its Submit's
// block time, or with a reason outside the fixed list, or followed by another verdict on its index, is an ALERT.
// --from: Awards before that time are counted but not checked (a config whose first Awards were made by test runs
// against another backend, whose record log is not the one published now).
//
// Exit code with --once: 0 when everything matches, 1 when there is an alert, 2 when it could not check, 3 when
// there is no alert but an Award over a refused index to review.

import { rpcClient, eventsOf, checkRecord } from "../server/chain.mjs";
import * as M from "../web/src/market.js";

const arg = (name, envName) => { const i = process.argv.indexOf(`--${name}`); return i > 0 ? process.argv[i + 1] : process.env[envName]; };
const RPC_URL = arg("rpc", "RPC_URL"), API = (arg("api", "API_URL") || "").replace(/\/$/, ""), MARKET = arg("market", "MARKET_PROGRAM"), CONFIG = arg("config", "MARKET_CONFIG");
const ONCE = process.argv.includes("--once"), INTERVAL = Number(arg("interval", "WATCH_INTERVAL") || 60), WEBHOOK = arg("webhook", "WEBHOOK_URL");
const FROM = Number(arg("from", "WATCH_FROM") || 0);
// A record's `finished` is the signer's clock, an Award's time the chain's, which runs behind it (seconds on a
// cluster, more on a test validator): a refusal counts as made after the Award only beyond this many seconds.
const SKEW = Number(arg("skew", "WATCH_SKEW") ?? 120);
const REFUSE_AFTER = arg("refuse-after", "REFUSE_AFTER");
const REASONS = ["not-invited", "no-verdict", "over-budget", "bad-payee"];
// (bad-payee: an accepted proof whose payee Award refuses; its ground is on chain, so it need not wait for refuse_after)
if (!RPC_URL || !API || !MARKET || !CONFIG) { console.error("usage: node scripts/watch.mjs --rpc URL --api URL --market PROGRAM --config CONFIG [--once]"); process.exit(2); }
const rpc = rpcClient(RPC_URL);
const getJson = async (p) => { const r = await fetch(API + p, { signal: AbortSignal.timeout(20000) }); if (!r.ok) throw Object.assign(new Error(`${p}: ${r.status}`), { status: r.status }); return r.json(); };

// what has been read from the chain so far (the program's transactions, oldest first)
const seen = { cursor: null, submits: new Map(), awards: [], vetoes: [], setConfigs: [], checkers: new Set() };

async function readChain() {
  const sigs = [];
  let before;
  for (;;) {
    const page = await rpc.call("getSignaturesForAddress", [MARKET, { limit: 1000, commitment: "confirmed", ...(seen.cursor && { until: seen.cursor }), ...(before && { before }) }]);
    sigs.push(...page);
    if (page.length < 1000) break;
    before = page.at(-1).signature;
  }
  for (const s of sigs.reverse()) {
    if (!s.err) {
      const tx = await rpc.call("getTransaction", [s.signature, { encoding: "json", maxSupportedTransactionVersion: 1, commitment: "confirmed" }]);
      for (const e of eventsOf(tx, s.signature, { market: MARKET })) {
        if (e.name === "Submit" && e.index != null) seen.submits.set(`${e.accounts.bounty}:${e.index}`, e);
        if (e.name === "Award" && e.accounts.config === CONFIG) seen.awards.push(e);
        if (e.name === "Veto" && e.accounts.config === CONFIG) seen.vetoes.push(e);
        if (e.name === "SetConfig" && e.accounts.config === CONFIG) seen.setConfigs.push(e);
        if ((e.name === "SetConfig" || e.name === "InitConfig") && e.accounts.config === CONFIG) seen.checkers.add(e.accounts.checker);
      }
    }
    seen.cursor = s.signature;
  }
}

/** The whole record chain from the backend, checked: every hash, every signature by one of `checkers` (the keys the
 * config has named), every prev. */
async function readRecords(checkers) {
  const out = [], problems = [];
  let after = "0".repeat(64);
  for (;;) {
    const page = (await getJson(`/api/verdicts?after=${after}&limit=500`)).records;
    for (const r of page) {
      const c = checkers.map((k) => checkRecord(r.record, r.signature, k)), signer = checkers.find((_, i) => c[i].signed);
      if (c[0].hash !== r.hash) problems.push(`record ${r.hash}: its text hashes to ${c[0].hash}`);
      if (!signer) problems.push(`record ${r.hash}: not signed by a checker key of the config (${checkers.join(", ")})`);
      const prev = out.at(-1)?.hash;
      let parsed = null; try { parsed = JSON.parse(r.record); } catch { problems.push(`record ${r.hash}: not JSON`); }
      if (prev && parsed && parsed.prev !== prev) problems.push(`record ${r.hash}: prev ${parsed.prev} is not the previous record ${prev} (a record was removed or reordered)`);
      out.push({ ...r, parsed, signer });
    }
    if (page.length < 500) break;
    after = page.at(-1).hash;
  }
  return { records: out, problems };
}

const decodeAny = (data, addr) => { try { return M.decodeBounty(data, addr); } catch { return null; } };
async function vetoIx(bounty, config) {
  return { programId: MARKET, keys: [{ pubkey: config.admin, isSigner: true, isWritable: true }, { pubkey: CONFIG, isSigner: false, isWritable: false }, { pubkey: bounty, isSigner: false, isWritable: true }], data: "BQ==" /* [5] */ };
}

async function checkOnce() {
  const c = await rpc.call("getAccountInfo", [CONFIG, { encoding: "base64", commitment: "confirmed" }]);
  const config = c?.value?.owner === MARKET ? M.decodeConfig(Buffer.from(c.value.data[0], "base64")) : null;
  if (!config) throw new Error("the market config is not on chain (wrong --config or --market?)");
  await readChain();
  const { records, problems } = await readRecords([...new Set([config.checker, config.nextChecker, ...seen.checkers].filter(Boolean))]);
  const byHash = new Map(records.map((r) => [r.hash, r]));
  const alerts = [...problems.map((p) => ({ what: p }))];
  for (const e of seen.setConfigs) alerts.push({ what: `SetConfig at ${e.sig}: admin ${e.accounts.newAdmin}, checker ${e.accounts.checker} (a new one is in force after the veto window), fee vault ${e.accounts.feeVault}, delay ${e.delay}, grace ${e.grace}`, notice: true });
  seen.setConfigs = [];
  const now = Math.floor(Date.now() / 1000);
  let earlier = 0;
  // every refused record, whether or not an Award rests on it
  const refuseAfter = REFUSE_AFTER != null ? Number(REFUSE_AFTER) : Number((await getJson("/api/config").catch(() => ({}))).refuse_after);
  const checks = records.filter((x) => x.parsed?.kind === "check");
  for (const x of checks.filter((x) => x.parsed.result === "refused")) {
    const r = x.parsed, s = seen.submits.get(`${r.bounty}:${r.index}`), bad = [];
    if (!REASONS.includes(r.reason)) bad.push(`its reason ${JSON.stringify(r.reason)} is not one of ${REASONS.join(", ")}`);
    if (!s) bad.push("no Submit with that index on chain");
    else if (!Number.isFinite(refuseAfter)) bad.push("the time a refusal must wait is not known (--refuse-after)");
    else if (r.reason !== "bad-payee" && (s.time == null || r.started < s.time + refuseAfter)) bad.push(`signed ${s.time == null ? "at an unknown time" : `${r.started - s.time} s`} after the Submit, before the ${refuseAfter} s a refusal must wait`);
    // a bad-payee refusal does not wait, so its ground is checked here: the payee of the Submit is, on chain now, an
    // account the program's Award refuses ($LEAN: not a System account; SOL: the program refuses those at Submit, so
    // a Submit that is on chain had none). A ground this watchdog cannot see is an ALERT: review it.
    if (r.reason === "bad-payee" && s) {
      let ground = false;
      try {
        const p = await rpc.call("getAccountInfo", [s.accounts.payee, { encoding: "base64", commitment: "confirmed", dataSlice: { offset: 0, length: 0 } }]);
        ground = !!p?.value && p.value.owner !== M.SYSTEM;
      } catch {}
      if (!ground) bad.push("its reason is bad-payee, but the payee is an account Award would take now (a System account, or none): the ground is not confirmed");
    }
    const others = checks.filter((y) => y !== x && y.parsed.bounty === r.bounty && y.parsed.index === r.index);
    if (others.length) bad.push(`the index has ${others.length} other verdict record${others.length > 1 ? "s" : ""} (${others.map((y) => y.parsed.result).join(", ")})`);
    if (bad.length) alerts.push({ what: `refused record ${x.hash} (bounty ${r.bounty} index ${r.index}): ${bad.join("; ")}` });
  }
  for (const a of seen.awards) {
    if (FROM && a.time != null && a.time < FROM) { earlier++; continue; }
    const where = `Award of bounty ${a.accounts.bounty} index ${a.index} (${a.sig})`;
    const wrong = [], over = [];
    const s = seen.submits.get(`${a.accounts.bounty}:${a.index}`);
    if (!s) wrong.push("no Submit with that index on chain");
    else {
      if (s.commitment !== a.commitment) wrong.push(`commitment ${a.commitment} is not the Submit's ${s.commitment}`);
      if (s.accounts.payee !== a.accounts.payee) wrong.push(`payee ${a.accounts.payee} is not the Submit's ${s.accounts.payee}`);
    }
    // the record must be signed by the key that signed the Award (the program let only the checker in force do that)
    let v = byHash.get(a.verdictHash);
    if (v && v.signer !== a.accounts.checker) v = null;
    if (!v) {
      try { const r = await getJson(`/api/verdicts/${a.verdictHash}`); const ch = checkRecord(r.record, r.signature, a.accounts.checker); v = ch.hash === a.verdictHash && ch.signed ? { ...r, parsed: JSON.parse(r.record) } : null; if (v) wrong.push("its verdict record is not in the published chain"); } catch {}
    }
    if (!v) wrong.push(`no published verdict record ${a.verdictHash} signed by the Award's checker ${a.accounts.checker}`);
    else {
      const r = v.parsed || {};
      const want = { kind: "check", result: "accepted", market: MARKET, config: CONFIG, bounty: a.accounts.bounty, index: a.index, commitment: a.commitment, payee: a.accounts.payee };
      for (const [k, x] of Object.entries(want)) if (r[k] !== x) wrong.push(`verdict ${k} is ${JSON.stringify(r[k])}, not ${JSON.stringify(x)}`);
      // the lowest accepted index wins: every lower index must be resolved (rejected, lapsed or refused) by a published
      // record, or have been awarded before and vetoed (the checker never awards it again); a refused one is told
      const vetoedIdx = (i) => seen.awards.some((x) => x !== a && x.accounts.bounty === a.accounts.bounty && x.index === i && x.slot < a.slot)
        && seen.vetoes.some((x) => x.accounts.bounty === a.accounts.bounty && x.slot < a.slot);
      for (let i = 0; i < a.index; i++) {
        if (vetoedIdx(i)) continue;
        const last = records.filter((x) => x.parsed?.kind === "check" && x.parsed.bounty === a.accounts.bounty && x.parsed.index === i).at(-1)?.parsed;
        const lastRec = records.filter((x) => x.parsed?.kind === "check" && x.parsed.bounty === a.accounts.bounty && x.parsed.index === i).at(-1);
        if (last?.result === "refused" && a.time != null && last.finished > a.time + SKEW) wrong.push(`lower index ${i} was refused only after the Award (record ${lastRec.hash})`);
        else if (last?.result === "refused") over.push(`lower index ${i} was refused (${last.reason}; record ${lastRec.hash})`);
        else if (!last || !["rejected", "lapsed"].includes(last.result)) wrong.push(`lower index ${i} is ${last ? last.result : "unresolved"}`);
      }
    }
    if (!wrong.length && !over.length) continue;
    const vetoedSince = seen.vetoes.some((x) => x.accounts.bounty === a.accounts.bounty && x.slot > a.slot);
    if (!wrong.length) {
      // passed over without a verdict: not a mismatch, a matter for review while the veto window is open
      const b = vetoedSince ? null : await rpc.call("getAccountInfo", [a.accounts.bounty, { encoding: "base64", commitment: "confirmed" }]);
      const d = b?.value ? decodeAny(Buffer.from(b.value.data[0], "base64"), a.accounts.bounty) : null;
      const open = d && d.state === M.AWARDED && d.awardIndex === a.index && now < d.awardTime + d.delay;
      alerts.push({ what: `${where}${vetoedSince ? " (vetoed since)" : ""}: ${over.join("; ")}${open ? ": review the refused submission before the veto window closes" : ""}`, warn: !!open, notice: !open,
        veto: open ? { until: d.awardTime + d.delay, instruction: await vetoIx(a.accounts.bounty, config) } : null });
      continue;
    }
    wrong.push(...over);
    if (vetoedSince) { alerts.push({ what: `${where} (vetoed since): ${wrong.join("; ")}`, notice: true }); continue; }
    const b = await rpc.call("getAccountInfo", [a.accounts.bounty, { encoding: "base64", commitment: "confirmed" }]);
    const d = b?.value ? M.decodeBounty(Buffer.from(b.value.data[0], "base64"), a.accounts.bounty) : null;
    const open = d && d.state === M.AWARDED && d.awardIndex === a.index && now < d.awardTime + d.delay;
    alerts.push({ what: `${where}: ${wrong.join("; ")}`, veto: open ? { until: d.awardTime + d.delay, instruction: await vetoIx(a.accounts.bounty, config) } : null });
  }
  return { alerts, awards: seen.awards.length - earlier, earlier, records: records.length, checker: M.checkerAt(config, now) + (config.nextChecker && now < config.nextFrom ? ` (pending: ${config.nextChecker} from ${new Date(config.nextFrom * 1000).toISOString()})` : "") };
}

/** The summary of one pass: alerts, warnings and notices are counted apart ("all match" when there is no alert and
 * no warning; a notice is not a mismatch). */
function summary(list) {
  const n = (f) => list.filter(f).length, alerts = n((a) => !a.warn && !a.notice), warns = n((a) => a.warn), notices = n((a) => a.notice);
  const parts = [alerts ? `${alerts} ALERT${alerts === 1 ? "" : "S"}` : "", warns ? `${warns} WARNING${warns === 1 ? "" : "S"}` : "", notices ? `${notices} notice${notices === 1 ? "" : "s"}` : ""].filter(Boolean);
  return alerts || warns ? parts.join(", ") : `all match${notices ? ` (${parts.join(", ")})` : ""}`;
}
async function report(r) {
  const t = new Date().toISOString();
  console.log(`${t}  ${r.awards} awards${r.earlier ? ` (and ${r.earlier} before ${new Date(FROM * 1000).toISOString()}, not checked)` : ""}, ${r.records} records checked against checker ${r.checker}: ${summary(r.alerts)}`);
  for (const a of r.alerts) {
    console.log(`${a.warn ? "WARNING" : a.notice ? "NOTICE" : "ALERT "}  ${a.what}`);
    if (a.veto) console.log(`        veto window open until ${new Date(a.veto.until * 1000).toISOString()}; the admin can sign:\n        ${JSON.stringify(a.veto.instruction)}`);
  }
  if (WEBHOOK && r.alerts.length) await fetch(WEBHOOK, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ at: t, alerts: r.alerts }), signal: AbortSignal.timeout(10000) }).catch((e) => console.log("webhook:", e.message));
}

if (ONCE) {
  try { const r = await checkOnce(); await report(r); process.exit(r.alerts.some((a) => !a.notice && !a.warn) ? 1 : r.alerts.some((a) => a.warn) ? 3 : 0); }
  catch (e) { console.error("could not check:", e.message); process.exit(2); }
}
for (;;) {
  try { await report(await checkOnce()); } catch (e) { console.log("could not check:", e.message); }
  await new Promise((r) => setTimeout(r, INTERVAL * 1000));
}
