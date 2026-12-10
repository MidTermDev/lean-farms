#!/bin/bash
# Regenerates the fixtures of test/bind.mjs (a development tool; its outputs are committed), in the checker
# environment's sandbox, from the stand-in standard demo-sem-v0, the corpus's small program and the Lean files in
# src/ (what a prover would write):
#   demo-trusted.table.gz    the table of OUR export of the stand-in standard's constants, the three axioms and the names
#                            a kernel treats specially (a small stand-in for the whole-environment table of a real standard)
#   demo-built.ndjson.gz     OUR export of Spec.Built.prog, the decoding of corpus/statements/std-sem-bytecode/program.so
#   demo-proof.ndjson.gz     a prover's export (src/Solution.lean): Solution.target, a proof of
#                            DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter
#   demo-adapter.ndjson.gz   a sponsor's export of the adapter constant alone
#   case-NAME.ndjson.gz      the export of src/Cases/NAME.lean (attacks a Lean build can produce, honest variants, and
#                            Heavy's three lemmas that a kernel cannot check within its limits: HeavyAck, HeavyGcd, HeavyTower)
#   demo-full.table.sha256   the hash of the whole-environment table of demo-sem-v0 (test/data.mjs checks it is reproduced)
set -eu
here=$(cd "$(dirname "$0")" && pwd); checker=$here/../..
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
mkdir -p "$w/src/Bounty"
cp -R "$here/src/." "$w/src/"
cp -R "$checker/corpus/standards/demo-sem-v0/Bounty/." "$w/src/Bounty/"
cp "$checker/corpus/statements/std-sem-bytecode/program.so" "$w/src/program.so"
cat > "$w/src/names.mjs" <<'JS'
// the constants of the small trusted export: the standard's, the axioms, and the specially treated names the environment declares
import { readFileSync } from 'node:fs';
import { loadTable, nameHashOf } from '/checker/bind.mjs';
const t = loadTable(process.argv[2]), src = readFileSync('/checker/bind.mjs', 'utf8');
const special = /const SPECIAL = \[([^\]]*)\]/.exec(src)[1].split(',').map((s) => s.trim().replace(/'/g, '')).filter(Boolean);
const want = ['DemoSem.S1', 'DemoSem.ofBuild', 'DemoSem.ofSource', 'DemoSem.Adapter', ...special];
console.log(want.filter((n) => t.map.has(nameHashOf(n.split('.')).toString('latin1'))).join(' '));
JS
cases=$(cd "$here/src/Cases" && ls *.lean | sed 's/\.lean$//' | tr '\n' ' ')
outs="-o out/demo-trusted.table.gz -o out/demo-built.ndjson.gz -o out/demo-proof.ndjson.gz -o out/demo-adapter.ndjson.gz -o out/full.json"
for c in $cases; do outs="$outs -o out/case-$c.ndjson.gz"; done
outs="$outs -o out/case-HeavyAck.ndjson.gz -o out/case-HeavyGcd.ndjson.gz -o out/case-HeavyTower.ndjson.gz"

chmod -R a+rX "$w"
# shellcheck disable=SC2086
LPM_OUT=$w/res "$checker/sandbox.sh" -t 1800 -m 16g -j 2g -i "$w/src:src" $outs -- sh -c '
  set -e; mkdir -p /job/ws /job/out && cd /job/ws
  printf "name = \"job\"\npackagesDir = \"/opt/env/kit/.lake/packages\"\n[[require]]\nname = \"lean-solana-kit\"\npath = \"/opt/env/kit\"\n[[lean_lib]]\nname = \"Bounty\"\n[[lean_lib]]\nname = \"Demo\"\n[[lean_lib]]\nname = \"Solution\"\n[[lean_lib]]\nname = \"Cases\"\nglobs = [\"Cases.+\"]\n" > lakefile.toml
  echo leanprover/lean4:v4.36.0 > lean-toolchain
  cp -R /in/src/Bounty /in/src/Cases /in/src/Demo.lean /in/src/Solution.lean .
  node /opt/env/kit/scripts/spec-gen.mjs /in/src/program.so prog > Bounty/Built.lean
  lake build Solution Cases 2>&1 | grep -v "^⚠\|^warning\|declaration uses" | tail -5
  lake env leanexport Bounty.DemoSem.Slots | node /checker/bind.mjs table /dev/stdin --out /job/full.table > /job/out/full.json
  lake env leanexport Bounty.DemoSem.Slots -- $(node /in/src/names.mjs /job/full.table) > /job/mini.ndjson
  node /checker/bind.mjs table /job/mini.ndjson --out /job/mini.table > /dev/null && gzip -9n < /job/mini.table > /job/out/demo-trusted.table.gz
  lake env leanexport Bounty.Built -- Spec.Built.prog | gzip -9n > /job/out/demo-built.ndjson.gz
  lake env leanexport Solution -- Solution.target | gzip -9n > /job/out/demo-proof.ndjson.gz
  lake env leanexport Demo -- Demo.adapter | gzip -9n > /job/out/demo-adapter.ndjson.gz
  for c in '"$cases"'; do lake env leanexport Cases.$c -- Solution.target | gzip -9n > /job/out/case-$c.ndjson.gz; done
  lake env leanexport Cases.Heavy -- Solution.target Demo.ack_slow | gzip -9n > /job/out/case-HeavyAck.ndjson.gz
  lake env leanexport Cases.Heavy -- Solution.target Demo.gcd_slow | gzip -9n > /job/out/case-HeavyGcd.ndjson.gz
  lake env leanexport Cases.Heavy -- Solution.target Demo.tower | gzip -9n > /job/out/case-HeavyTower.ndjson.gz
  echo generated'
for f in demo-trusted.table demo-built.ndjson demo-proof.ndjson demo-adapter.ndjson; do cp "$w/res/out/$f.gz" "$here/$f.gz"; done
for c in $cases HeavyAck HeavyGcd HeavyTower; do cp "$w/res/out/case-$c.ndjson.gz" "$here/case-$c.ndjson.gz"; done
rm -f "$here/case-Heavy.ndjson.gz" # (its lemmas are exported apart, above)
node -e 'console.log(JSON.parse(require("fs").readFileSync(process.argv[1])).sha256)' "$w/res/out/full.json" > "$here/demo-full.table.sha256"
ls -la "$here"
