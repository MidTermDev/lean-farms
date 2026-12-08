// Statement packages and submission archives (DESIGN.md §3.2): reading a tar (already gunzipped), the file
// rules, and the statement hash (the manifest's sha256). No dependencies: the page runs it before it uploads or
// commits, and the server runs the same code on what it receives, so both refuse the same things.

import { sha256, hex } from "./market.js";

export const LIMITS = {
  package: { gz: 5 << 20, unpacked: 50 << 20, files: 500 },
  archive: { gz: 10 << 20, unpacked: 50 << 20, files: 500 },
};
const ARCHIVE_PATH = /^Solution(\/[A-Za-z0-9_]+)*\.lean$/, ARCHIVE_DIR = /^Solution(\/[A-Za-z0-9_]+)*$/;
const PACKAGE_PATH = /^(Bounty(\/[A-Za-z0-9_]+)*\.lean|program\.so|README\.md|bounty\.json)$/;
const MAKE_ARCHIVE = "tar czf solution.tar.gz Solution.lean $(find Solution -name '*.lean' 2>/dev/null)";

const text = (b) => new TextDecoder().decode(b);
const cstr = (b) => { const z = b.indexOf(0); return text(z < 0 ? b : b.subarray(0, z)); };
const octal = (b) => { const s = cstr(b).trim(); if (!/^[0-7]*$/.test(s)) throw new Error("not a tar file (a bad size field)"); return s ? parseInt(s, 8) : 0; };

/** The entries of a tar: [{ path, type: "file"|"dir", data }], a leading "./" dropped. Regular files and folders
 * only (ustar, pax paths); a link, device or GNU long name is refused, as the checker refuses it (checker/common.mjs).
 * `max` bounds the total size of the files. Throws with a reason a visitor can read. */
export function readTar(bytes, { max = 50 << 20, files = 500 } = {}) {
  const out = [];
  let o = 0, paxPath = null, total = 0;
  while (o + 512 <= bytes.length) {
    const hd = bytes.subarray(o, o + 512);
    if (hd.every((x) => x === 0)) break; // the end
    let sum = 0;
    for (let i = 0; i < 512; i++) sum += i >= 148 && i < 156 ? 32 : hd[i];
    if (sum !== octal(hd.subarray(148, 156))) throw new Error("not a tar file (a header's checksum is wrong)");
    const size = octal(hd.subarray(124, 136)), flag = String.fromCharCode(hd[156] || 48);
    const data = bytes.subarray(o + 512, o + 512 + size);
    if (data.length < size) throw new Error("the tar file is cut short");
    o += 512 + Math.ceil(size / 512) * 512;
    if (flag === "x") {
      if (/(?:^|\n)\d+ linkpath=/.test(text(data))) throw new Error("a link in the tar file");
      const m = /(?:^|\n)\d+ path=([^\n]*)\n/.exec(text(data)); paxPath = m ? m[1] : null; continue;
    }
    if (flag === "g") continue;
    const prefix = cstr(hd.subarray(345, 500)), name = cstr(hd.subarray(0, 100));
    const path = (paxPath ?? (hd.subarray(257, 262).every((x, i) => x === "ustar".charCodeAt(i)) && prefix ? prefix + "/" + name : name)).replace(/^(\.\/)+/, "");
    paxPath = null;
    if (flag !== "0" && flag !== "5") throw new Error(`${path}: only regular files and folders (no links, devices or long-name entries)`);
    const type = flag === "0" ? "file" : "dir";
    if (type === "file") { total += size; if (total > max) throw new Error(`over ${max >> 20} MB unpacked`); }
    if (type === "dir" && (path === "" || path === "./")) continue;
    out.push({ path: path.replace(/\/$/, ""), type, data });
    if (out.length > files) throw new Error(`more than ${files} entries`);
  }
  return out;
}

const bytesCmp = (a, b) => { const x = new TextEncoder().encode(a), y = new TextEncoder().encode(b); for (let i = 0; i < Math.min(x.length, y.length); i++) if (x[i] !== y[i]) return x[i] - y[i]; return x.length - y.length; };
const badPath = (p) => !p || p.startsWith("/") || p.includes("\\") || /[\x00-\x1f\x7f]/.test(p) || p.split("/").some((s) => s === "" || s === "." || s === "..");

/** A statement package's entries checked (§3.2): its files [{ path, data, sha256 }] sorted by path bytes, the
 * manifest text, the statement hash, and bounty.json read. Only Bounty.lean, Bounty/**.lean, program.so, README.md and
 * bounty.json (and Bounty/ folders), as the checker allows. Throws with the first rule broken. */
export async function checkPackage(entries) {
  const files = [];
  for (const e of entries) {
    if (badPath(e.path)) throw new Error(`a bad path: ${JSON.stringify(e.path)}`);
    if (e.type === "dir") { if (!/^Bounty(\/[A-Za-z0-9_]+)*$/.test(e.path)) throw new Error(`folder not allowed: ${e.path}`); continue; }
    if (!PACKAGE_PATH.test(e.path)) throw new Error(`file not allowed: ${e.path} (only Bounty.lean, Bounty/**/*.lean, program.so, README.md, bounty.json; the checker writes the lakefile and toolchain)`);
    files.push(e);
  }
  for (const need of ["Bounty.lean", "README.md", "bounty.json"]) if (!files.some((f) => f.path === need)) throw new Error(`${need} is missing`);
  if (new Set(files.map((f) => f.path)).size !== files.length) throw new Error("a path appears twice");
  files.sort((a, b) => bytesCmp(a.path, b.path));
  for (const f of files) f.sha256 = hex(await sha256(f.data));
  const manifest = files.map((f) => `${f.sha256}  ${f.path}\n`).join("");
  const meta = readBountyJson(text(files.find((f) => f.path === "bounty.json").data));
  if (!/def\s+Bounty\.Target\s*:\s*Prop\b|namespace\s+Bounty[\s\S]*def\s+Target\s*:\s*Prop\b/.test(text(files.find((f) => f.path === "Bounty.lean").data)))
    throw new Error("Bounty.lean must define `def Bounty.Target : Prop`");
  const so = files.find((f) => f.path === "program.so");
  return { files, manifest, statementHash: hex(await sha256(new TextEncoder().encode(manifest))), meta, buildHash: so ? so.sha256 : null };
}

/** bounty.json (§3.2): {"version":1, "env", "cluster", "program", "verify", "campaign"}. */
export function readBountyJson(s) {
  let j;
  try { j = JSON.parse(s); } catch { throw new Error("bounty.json is not JSON"); }
  const fail = (m) => { throw new Error(`bounty.json: ${m}`); };
  if (!j || typeof j !== "object" || Array.isArray(j)) fail("an object, please");
  const keys = ["version", "env", "cluster", "program", "verify", "campaign"];
  if (Object.keys(j).some((x) => !keys.includes(x))) fail(`its keys are ${keys.join(", ")}`);
  if (j.version !== 1) fail('"version": 1');
  if (typeof j.env !== "string" || !j.env) fail('"env": the checker environment\'s name');
  if (!["mainnet-beta", "devnet"].includes(j.cluster)) fail('"cluster": "mainnet-beta" or "devnet"');
  if (j.program != null && !(typeof j.program === "string" && /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(j.program))) fail('"program": a base58 address or null');
  if (j.verify != null && !(typeof j.verify === "object" && typeof j.verify.repo === "string" && typeof j.verify.commit === "string")) fail('"verify": {"repo", "commit"} or null');
  if (j.campaign != null && typeof j.campaign !== "string") fail('"campaign": a string or null');
  return { version: 1, env: j.env, cluster: j.cluster, program: j.program ?? null, verify: j.verify ?? null, campaign: j.campaign ?? null };
}

/** A submission archive's entries checked (§3.2): only Solution.lean and Solution/**.lean (and Solution/ folders). */
export function checkArchive(entries) {
  entries = entries.filter((e) => !(e.type === "dir" && ARCHIVE_DIR.test(e.path)));
  for (const e of entries) {
    if (e.type !== "file") throw new Error(`folder not allowed: ${e.path}. Make the archive with: ${MAKE_ARCHIVE}`);
    if (!ARCHIVE_PATH.test(e.path)) throw new Error(`${e.path}: only Solution.lean and Solution/**/*.lean (letters, digits, _). Make the archive with: ${MAKE_ARCHIVE}`);
  }
  if (!entries.some((e) => e.path === "Solution.lean")) throw new Error("Solution.lean is missing");
  if (new Set(entries.map((e) => e.path)).size !== entries.length) throw new Error("a path appears twice");
  return entries.map((e) => ({ path: e.path, size: e.data.length }));
}

/** gzip's magic, so a plain tar or a zip is refused with a clear reason. */
export const isGzip = (b) => b.length > 18 && b[0] === 0x1f && b[1] === 0x8b;
