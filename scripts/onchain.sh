#!/bin/sh
# Does the program at this address run this commit's build? Expected on chain: the build's bytes, then only zeros
# (a program's account can be larger than its code). The source theorems are about Market/Program.lean and
# Treasury/Program.lean, which `make` compiles to these files.
#   scripts/onchain.sh <PROGRAM> <build/market.so|build/treasury.so> [URL]   (SOLANA=… if not on PATH; Agave 4.x)
set -eu
P=${1:?usage: scripts/onchain.sh <PROGRAM> <SO> [URL]}
SO=${2:?usage: scripts/onchain.sh <PROGRAM> <SO> [URL]}
URL=${3:-devnet}
D=$(mktemp)
trap 'rm -f "$D"' EXIT
"${SOLANA:-solana}" program dump "$P" "$D" --url "$URL" > /dev/null
n=$(wc -c < "$SO")
built=$(sha256sum < "$SO" | cut -c1-64)
chain=$(head -c "$n" "$D" | sha256sum | cut -c1-64)
rest=$(tail -c +"$((n + 1))" "$D" | tr -d '\000' | wc -c)
echo "built from this commit: $built  $SO"
echo "running on chain:       $chain  $P"
if [ "$built" = "$chain" ] && [ "$rest" -eq 0 ]; then
  echo "the same program"
else
  echo "a different program from this commit's build"
  exit 1
fi
