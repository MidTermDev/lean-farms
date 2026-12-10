#!/bin/bash
# Installs (or updates) the devnet services on the checker machine: a checkout of this repository at
# ~/lpm-devnet/checkout (the services run from it, not from a working tree someone may be editing), the slice and
# the five units, then (re)starts them. Needs sudo for /etc/systemd/system only; the services run as ubuntu.
#   deploy/install.sh [COMMIT]     (default: this repository's HEAD)
# Before the first run: the role keys and api-token in ~/.config/lean-proof-market/devnet/ (mode 600), allow.txt
# there (one address per line), and the environment image (docker build -t lean-proof-env:lean-4.36.0-kit-0.2.0
# checker/env/lean-4.36.0-kit-0.2.0; its image ID must be the digest in checker/envs.json and LPM_IMAGE).
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
commit=${1:-$(git -C "$repo" rev-parse HEAD)}
home=$HOME/lpm-devnet
mkdir -p "$home/checker-state"
[ -d "$home/checkout/.git" ] || git clone -q "$repo" "$home/checkout"
git -C "$home/checkout" fetch -q origin && git -C "$home/checkout" checkout -q --detach "$commit"
# shellcheck disable=SC1091
. "$home/checkout/deploy/devnet.env"
for f in "$LPM_TOKEN_FILE" "$LPM_KEY" "$CRANK_KEY" "$BUYBACK_KEY" "$FAUCET_KEY" "$LPM_ALLOW"; do
  [ -s "$f" ] || { echo "missing: $f" >&2; exit 1; }
  case $f in *allow.txt) ;; *) [ "$(stat -c %a "$f")" = 600 ] || { echo "$f must be mode 600" >&2; exit 1; } ;; esac
done
docker image inspect "$LPM_IMAGE" > /dev/null || { echo "the environment image $LPM_IMAGE is not built here" >&2; exit 1; }
# the data-only path's environment (DESIGN.md §3.12: the same image with nanoda 0.4.33), by the digest envs.json has
# for it: built with checker/env/lean-4.36.0-kit-0.2.0-nanoda-0.4.33/local.sh. Without it the signer still serves the
# first environment; standard-slot statements and exports get no verdict until it is built.
data_image=$(node -e 'const e=JSON.parse(require("fs").readFileSync(process.argv[1])).find((x)=>x.data);console.log(e?e.digest:"")' "$(dirname "$0")/../checker/envs.json")
[ -z "$data_image" ] || docker image inspect "$data_image" > /dev/null 2>&1 || echo "note: the data-only path's environment image $data_image is not built here (checker/env/*/local.sh)" >&2
sudo -n install -m 644 "$home"/checkout/deploy/systemd/lpm.slice "$home"/checkout/deploy/systemd/lpm-*.service /etc/systemd/system/
sudo -n systemctl daemon-reload
sudo -n systemctl enable -q lpm-buildhost lpm-signer lpm-crank lpm-watch lpm-faucet
sudo -n systemctl restart lpm-buildhost lpm-signer lpm-crank lpm-watch lpm-faucet
echo "running $(git -C "$home/checkout" rev-parse --short HEAD); logs: journalctl -u 'lpm-*' -f"
