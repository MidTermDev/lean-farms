// A minimal ustar writer for tests: [{ path, data, type: "0" file | "2" symlink | "5" dir, link }] → .tar.gz bytes.
import { gzipSync } from "node:zlib";

export function tar(entries) {
  const blocks = [];
  for (const e of entries) {
    const data = Buffer.from(e.data ?? "");
    const h = Buffer.alloc(512);
    const name = Buffer.from(e.path);
    if (name.length > 100) throw new Error("test tar: path over 100 bytes");
    name.copy(h, 0);
    h.write("0000644\0", 100); h.write("0000000\0", 108); h.write("0000000\0", 116);
    h.write((e.type === "0" || !e.type ? data.length : 0).toString(8).padStart(11, "0") + "\0", 124);
    h.write("00000000000\0", 136);
    h.write("        ", 148);
    h.write(e.type || "0", 156);
    if (e.link) h.write(e.link, 157);
    h.write("ustar\0", 257); h.write("00", 263);
    let sum = 0; for (const x of h) sum += x;
    h.write(sum.toString(8).padStart(6, "0") + "\0 ", 148);
    blocks.push(h);
    if (!e.type || e.type === "0") { blocks.push(data, Buffer.alloc((512 - (data.length % 512)) % 512)); }
  }
  blocks.push(Buffer.alloc(1024));
  return gzipSync(Buffer.concat(blocks));
}

export const toyStatement = (extra = {}) => ({
  "Bounty.lean": "namespace Bounty\n\n/-- Addition of natural numbers commutes. -/\ndef Target : Prop := ∀ a b : Nat, a + b = b + a\n\nend Bounty\n",
  "README.md": "# Addition commutes\n\nThe toy statement of the design: for all natural numbers a and b, a + b = b + a.\n",
  "bounty.json": JSON.stringify({ version: 1, env: "lean-4.36.0-kit-0.2.0", cluster: "devnet", program: null, verify: null, campaign: null }),
  ...extra,
});
export const pkgTar = (files) => tar(Object.entries(files).map(([path, data]) => ({ path, data })));
