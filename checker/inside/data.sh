#!/bin/sh
# Runs inside the sandbox (sandbox.sh) only: the data-only path's fixed programs (DESIGN.md §3.12). Nothing here
# builds or elaborates a stranger's file. The first two modes elaborate OUR files (the pinned standard; the decoding
# our generator writes from a program's bytes, which is numerals only); the others read an export as data.
#   data.sh trusted MODULE...   /in/pkg: the standard's pinned files → out/trusted.table, out/trusted.json
#                               (every declaration in scope of those modules, by name hash and structural hash)
#   data.sh built               /in/b/program.so, /in/t/trusted.table → out/built.table, out/built.json
#                               (`Spec.Built.prog`, the decoding of those bytes, and nothing the table already has)
#   data.sh bind ID [FLAG]      /in/e/export, /in/t/{trusted.table,standards.json[,built.table]} → out/result.json,
#                               out/norm.ndjson (the export in normal form: what the kernels are given)
#   data.sh leanchecker         /in/n/norm.ndjson → out/rc     (CPU seconds capped by LPM_CPU)
#   data.sh nanoda              /in/n/norm.ndjson → out/rc
set -u
mode=$1; shift
mkdir -p /job/out && cd /job || exit 1
workspace() {
  mkdir -p /job/ws && cd /job/ws || exit 1
  cat > lakefile.toml <<'TOML'
name = "job"
packagesDir = "/opt/env/kit/.lake/packages"
[[require]]
name = "lean-solana-kit"
path = "/opt/env/kit"
[[lean_lib]]
name = "Bounty"
TOML
  echo "leanprover/lean4:v4.36.0" > lean-toolchain
}
case $mode in
trusted)
  workspace; cp -R /in/pkg/. . || exit 1
  lake build "$@" || { echo "trusted: the standard does not build"; exit 1; }
  lake env leanexport "$@" | node /checker/bind.mjs table /dev/stdin --out /job/out/trusted.table > /job/out/trusted.json || { echo "trusted: failed"; exit 1; }
  ;;
built)
  workspace; mkdir -p Bounty
  node /opt/env/kit/scripts/spec-gen.mjs /in/b/program.so prog > /job/full.lean || { echo "built: the generator refuses these bytes"; exit 1; }
  # the definition alone (the generator's lemmas about it are a prover's business): up to its last field
  awk '{ print } /^  entry := [0-9]+$/ { found = 1; exit } END { if (!found) exit 1 }' /job/full.lean > Bounty/Built.lean || { echo "built: unexpected generator output"; exit 1; }
  printf '\nend Spec.Built\n' >> Bounty/Built.lean
  lake build Bounty.Built || { echo "built: the decoding does not build"; exit 1; }
  lake env leanexport Bounty.Built -- Spec.Built.prog > /job/built.ndjson || { echo "built: export failed"; exit 1; }
  node /checker/bind.mjs table /job/built.ndjson --trusted /in/t/trusted.table --out /job/out/built.table > /job/out/built.json || { echo "built: failed"; exit 1; }
  ;;
bind)
  id=$1; flag=${2:-}
  set -- /in/e/export --trusted /in/t/trusted.table --standards /in/t/standards.json --standard "$id" --norm /job/out/norm.ndjson --max-bytes "${LPM_MAX_BYTES:-268435456}"
  [ -f /in/t/built.table ] && set -- "$@" --built /in/t/built.table
  [ "$flag" = allow-source ] && set -- "$@" --allow-source
  ulimit -t "${LPM_CPU:-300}"
  node --max-old-space-size=1536 /checker/bind.mjs check "$@" > /job/out/result.json
  ;;
leanchecker)
  ulimit -t "${LPM_CPU:-900}"; ulimit -c 0
  leanchecker --from-export /in/n/norm.ndjson; rc=$?
  echo "$rc" > /job/out/rc
  ;;
nanoda)
  printf '{"export_file_path":"/in/n/norm.ndjson","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"pp_declars":[],"pp_to_stdout":false,"print_success_message":true}' > /job/nanoda.json
  ulimit -t "${LPM_CPU:-900}"; ulimit -c 0
  nanoda_bin /job/nanoda.json; rc=$?
  echo "$rc" > /job/out/rc
  ;;
*) echo "usage: data.sh trusted MODULE... | built | bind ID [allow-source] | leanchecker | nanoda"; exit 2 ;;
esac
