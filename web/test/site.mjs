// The built site as vercel.json serves it, for the tests that serve web/dist themselves: its headers, its rewrites
// (a page's path → the one page) and its redirects by host.
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
export const dist = path.join(here, "../dist");
export const vercel = JSON.parse(readFileSync(path.join(here, "../vercel.json"), "utf8"));
export const headers = Object.fromEntries(vercel.headers[0].headers.map((h) => [h.key, h.value]));
const types = { ".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".svg": "image/svg+xml", ".css": "text/css" };
const re = (source) => new RegExp(`^${source}$`);

/** Where vercel.json sends `pathname` asked of `host`: { redirect: url } | { file, type } | null (404). Redirects
 * come first, then a file of the build, then the rewrites. */
export function resolve(host, pathname) {
  for (const r of vercel.redirects || []) {
    const m = re(r.source).exec(pathname);
    if (m && (r.has || []).every((h) => h.type === "host" && h.value === host)) return { redirect: r.destination.replace(/\$(\d)/g, (_, i) => m[i] ?? ""), status: r.permanent ? 308 : 307 };
  }
  let f = path.join(dist, pathname === "/" ? "index.html" : path.normalize(pathname));
  if (!f.startsWith(dist + path.sep) || !existsSync(f)) { const w = (vercel.rewrites || []).find((x) => re(x.source).test(pathname) && (x.has || []).every((h) => h.type === "host" && h.value === host)); f = w ? path.join(dist, w.destination) : null; }
  return f && existsSync(f) ? { file: f, type: types[path.extname(f)] || "application/octet-stream" } : null;
}
/** An http handler for web/dist under `host`. */
export const handler = (host = "localhost") => (req, res) => {
  const r = resolve(host, new URL(req.url, "http://x").pathname);
  if (!r) { res.writeHead(404, headers); return res.end("not found"); }
  if (r.redirect) { res.writeHead(r.status, { Location: r.redirect }); return res.end(); }
  res.writeHead(200, { ...headers, "Content-Type": r.type }); res.end(readFileSync(r.file));
};
