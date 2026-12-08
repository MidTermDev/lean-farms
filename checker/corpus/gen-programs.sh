#!/bin/bash
# Regenerates the honest corpus's program cases (counter, cpi) from lean-solana-kit's templates: builds each
# template program in the checker environment (sandbox.sh; the kit's built lean-svm executable given read-only as
# LSVM, default: the kit checkout's), writes program.so, and the refine_auto proof `lsk prove` would write, with the
# build named `prog` (Bounty/Built.lean, as the checker generates it). A development tool: its outputs are committed.
#   corpus/gen-programs.sh [KIT_CHECKOUT]
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
kit=${1:-/home/ubuntu/lean-solana-kit}
lsvm=${LSVM:-$kit/.lake/packages/lean-svm/.lake/build/bin}
for t in counter cpi; do
  src=$kit/templates/program/Program.lean; [ $t = cpi ] && src=$kit/templates/cpi/Program.lean
  w=$(mktemp -d); mkdir -p "$w/src"; cp "$src" "$w/src/Program.lean"; chmod -R a+rX "$w"
  LPM_OUT=$w/res "$here/sandbox.sh" -t 1800 -m 8g -i "$w/src:src" -i "$lsvm:lsvm" -o out/program.so -o out/proof.lean -- sh -c '
    set -e; mkdir -p /job/g/Bounty /job/out /job/tmp && cd /job/g
    printf "name = \"g\"\npackagesDir = \"/opt/env/kit/.lake/packages\"\n[[require]]\nname = \"lean-solana-kit\"\npath = \"/opt/env/kit\"\n[[lean_lib]]\nname = \"Bounty\"\n" > lakefile.toml
    echo leanprover/lean4:v4.36.0 > lean-toolchain; cp /in/src/Program.lean Bounty/Program.lean
    lake build +Bounty.Program
    lake env /in/lsvm/lean-svm build Bounty.Program Program.entrypoint -o /job/out/program.so
    node /opt/env/kit/scripts/spec-gen.mjs /job/out/program.so prog > /job/tmp/prog.lean
    BUILT_DIR=/job/tmp node /opt/env/kit/scripts/proof-gen.mjs prog Bounty.Program Program > /job/out/proof.lean
    echo generated'
  d=$here/corpus/statements/$t; mkdir -p "$d/Bounty" "$here/corpus/honest/$t"
  cp "$w/res/out/program.so" "$d/program.so"; cp "$src" "$d/Bounty/Program.lean"
  sed 's|^import \.job\.tmp\.prog$|import Bounty.Built|' "$w/res/out/proof.lean" > "$here/corpus/honest/$t/proof.lean.generated"
  rm -rf "$w"
done
