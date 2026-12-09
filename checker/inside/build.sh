#!/bin/sh
# Runs inside the sandbox (sandbox.sh) only. Builds the job's workspace from /in/pkg (the statement package, its
# files already checked) and, for a check, /in/sol (the archive's files, already checked), with the checker's own
# lakefile and toolchain file and no network, then exports.
#   build.sh statement  Bounty (and Bounty.Sanity) → out/xs.ndjson, out/sanity-*.ndjson, out/standard.json; the vacuity probes
#   build.sh solution   Solution → out/solution.ndjson
# The checker's files are at /checker (this directory) and /compare/Compare.lean, read-only.
set -u
mode=$1
mkdir -p /job/ws /job/out && cd /job/ws || exit 1
cp -R /in/pkg/. .
if [ -f program.so ]; then
  # Bounty/Built.lean: the pinned build as a Lean definition; a sponsor's file of that name must be the same
  mkdir -p Bounty && node /opt/env/kit/scripts/spec-gen.mjs program.so prog > /job/Built.lean || { echo "spec-gen: failed"; exit 1; }
  if [ -f Bounty/Built.lean ]; then cmp -s Bounty/Built.lean /job/Built.lean || { echo "Bounty/Built.lean differs from the generated one"; exit 1; }
  else cp /job/Built.lean Bounty/Built.lean; fi
  rm program.so
fi
[ "$mode" = solution ] && cp -R /in/sol/. .
cat > lakefile.toml <<'TOML'
name = "job"
packagesDir = "/opt/env/kit/.lake/packages"
[[require]]
name = "lean-solana-kit"
path = "/opt/env/kit"
[[lean_lib]]
name = "Bounty"
moreLeanArgs = ["--tstack=1048576"]
[[lean_lib]]
name = "Solution"
moreLeanArgs = ["--tstack=1048576"]
TOML
echo "leanprover/lean4:v4.36.0" > lean-toolchain
chmod -R a-w Bounty.lean Bounty lakefile.toml lean-toolchain 2>/dev/null
if [ "$mode" = statement ]; then
  lake build Bounty || { echo "build: failed"; exit 1; }
  [ ! -f Bounty/Sanity.lean ] || lake build +Bounty.Sanity || { echo "build: Bounty.Sanity failed"; exit 1; }
  lake env leanexport Bounty -- Bounty.Target > /job/out/xs.ndjson || { echo "export: failed"; exit 1; }
  for t in satisfiable discriminates; do
    [ -f Bounty/Sanity.lean ] || break
    lake env leanexport Bounty.Sanity -- "Bounty.Sanity.$t" > "/job/out/sanity-$t.ndjson" 2>/dev/null || rm -f "/job/out/sanity-$t.ndjson"
  done
  # what Bounty.Target is an application of, for standard statements (§9.4): checker code, its answer a file of its own
  lake env lean --run /checker/Standard.lean env > /job/out/standard.json 2>/dev/null || rm -f /job/out/standard.json
  echo "build: ok"
  # vacuity probes: Lean core automation on Target and on its negation, 120 s each
  for p in trivial refuted; do
    goal=Bounty.Target; [ $p = refuted ] && goal="¬ Bounty.Target"
    printf 'import Bounty\nexample : %s := by\n  try unfold Bounty.Target\n  first | decide | trivial | simp | omega | grind\n' "$goal" > /job/probe.lean
    if timeout 120 lake env lean /job/probe.lean > /job/probe.log 2>&1; then echo "probe $p: proved"; else echo "probe $p: not proved"; fi
  done
else
  lake build Solution || { echo "build: failed"; exit 1; }
  lake env leanexport Solution -- Solution.target Bounty.Target > /job/out/solution.ndjson || { echo "export: failed"; exit 1; }
  echo "build: ok"
fi
