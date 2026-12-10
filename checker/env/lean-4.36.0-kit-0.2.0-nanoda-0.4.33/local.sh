#!/bin/bash
# local.sh NANODA_SOURCE: builds this environment's image on a machine that already has the image
# lean-proof-env:lean-4.36.0-kit-0.2.0, without the network apart from Cargo's crates: nanoda at the pinned commit
# is built from a local clone of upstream (read with `git archive`, so that what the clone's working tree holds
# does not matter) with the host's cargo and --locked, and laid over the older image's nanoda_bin. The Dockerfile
# beside this file is the build CI makes from nothing; this is the devnet checker host's, as §3.2 says of the
# first environment. Prints the image id (the digest to put in checker/envs.json).
set -eu
src=${1:?usage: local.sh NANODA_SOURCE_CLONE}
rev=7aa17cf6d5aca6a298db935f5a317076db2d1e25
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
mkdir "$w/src" && git -C "$src" archive "$rev" | tar -x -C "$w/src"
(cd "$w/src" && CARGO_TARGET_DIR="$w/target" cargo build --release --locked --bin nanoda_bin)
strings "$w/target/release/nanoda_bin" | grep -q 'nanoda_bin 0.4.33'
cp "$w/target/release/nanoda_bin" "$w/nanoda_bin"
printf 'FROM lean-proof-env:lean-4.36.0-kit-0.2.0\nCOPY --chmod=0755 nanoda_bin /opt/lean/bin/nanoda_bin\nLABEL org.opencontainers.image.description="Lean Proof Market checker environment: Lean 4.36.0, lean-solana-kit v0.2.0, nanoda 0.4.33"\n' > "$w/Dockerfile"
docker build -q --network none -t lean-proof-env:lean-4.36.0-kit-0.2.0-nanoda-0.4.33 "$w"
