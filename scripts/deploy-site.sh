#!/usr/bin/env bash
# Deploy the site (web/) to production from a clean export of HEAD: no key files, no working-tree changes.
# config.js names mainnet's second node as __MAINNET_RPC__; the export gets the owner's Helius URL there
# (HELIUS_RPC_URL from /home/ubuntu/dbc-launcher/.env.local). The URL is never committed or printed.
set -euo pipefail
repo=$(git -C "$(dirname "$0")/.." rev-parse --show-toplevel)
eval "$(grep -E '^HELIUS_RPC_URL=' /home/ubuntu/dbc-launcher/.env.local | sed 's/^/export /')"
[ -n "${HELIUS_RPC_URL:-}" ] || { echo "no HELIUS_RPC_URL"; exit 1; }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
git -C "$repo" archive HEAD | tar -x -C "$out"
grep -q '__MAINNET_RPC__' "$out/web/config.js" || { echo "config.js has no __MAINNET_RPC__"; exit 1; }
URL="$HELIUS_RPC_URL" python3 -c 'import os,sys; p=sys.argv[1]; s=open(p).read(); open(p,"w").write(s.replace("__MAINNET_RPC__", os.environ["URL"]))' "$out/web/config.js"
mkdir -p "$out/web/.vercel" && cp /home/ubuntu/lean-proof-market/web/.vercel/project.json "$out/web/.vercel/"
cd "$out" && vercel deploy --cwd web --prod --yes 2>&1 | grep -E '"message"|Error' | sed "s#$HELIUS_RPC_URL#<rpc>#g"
