#!/bin/sh
# scripts/prove.sh NAME MODULE NAMESPACE: the bytecode step for build/NAME.so. The kit's spec-gen writes the build as
# a Lean definition (Proof/Built/NAME.lean), its proof-gen the theorem that the build refines NAMESPACE.entrypoint
# (Proof/NAME.lean), and refine_auto proves it, or not. Prints PROVEN only if Lean's kernel checked the theorem and
# it rests on Lean's three standard axioms alone. The attempt runs niced, on 4 threads, in a systemd scope with a
# hard memory cap of PROVE_MEM_GB (no swap) and for at most PROVE_TIMEOUT seconds: the box is shared.
set -u
n=$1 mod=$2 ns=$3
kit=${KIT:-.lake/packages/lean-solana-kit}
limit=${PROVE_TIMEOUT:-3600}
mem=${PROVE_MEM_GB:-40}
mkdir -p Proof/Built build/prove
node "$kit/scripts/spec-gen.mjs" "build/$n.so" "$n" > "Proof/Built/$n.lean" || exit 1
BUILT_DIR=Proof/Built node "$kit/scripts/proof-gen.mjs" "$n" "$mod" "$ns" > "Proof/$n.lean" || exit 1
log=build/prove/$n.log
start=$(date +%s)
systemd-run --user --scope -q -p MemoryMax="${mem}G" -p MemorySwapMax=0 \
  /usr/bin/time -f "peak %M kB of resident memory in one process" \
  timeout -k 10 "$limit" nice -n 15 env LEAN_NUM_THREADS=4 lake build "Proof.$n" > "$log" 2>&1
rc=$?
took=$(( $(date +%s) - start ))
echo "$n: lake build Proof.$n: exit $rc after $took s (cap ${mem} GB, limit $limit s); $(grep -a 'peak' "$log" | tail -n 1)"
if [ $rc -ne 0 ]; then
  grep -av '^✔' "$log" | tail -n 12
  case $rc in 137 | 143) echo "(exit $rc: the build was stopped from outside: by the memory cap, if the journal shows an OOM kill in the scope, or by the time limit)" ;; esac
  echo "bytecode ($n): NOT PROVEN. refine_auto did not prove build/$n.so within the limits; what it handles is listed in"
  echo "  $kit/Spec/AUTO.md. The source theorems still hold; the compiled program is tested, not proven."
  exit 1
fi
printf 'import Proof.%s\n#print axioms Spec.Auto.%s_refines\n' "$n" "$n" > "build/prove/Axioms-$n.lean"
lake env lean "build/prove/Axioms-$n.lean" > "build/prove/axioms-$n.txt" 2>&1
cat "build/prove/axioms-$n.txt"
bad=$(tr -d '\n' < "build/prove/axioms-$n.txt" | grep -o '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' |
  grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [ -n "$bad" ] || ! grep -q "depends on axioms" "build/prove/axioms-$n.txt"; then
  echo "bytecode ($n): NOT PROVEN. Spec.Auto.${n}_refines rests on more than Lean's three standard axioms: $bad"
  exit 1
fi
echo "bytecode ($n): PROVEN. Spec.Auto.${n}_refines (Proof/$n.lean), with the assumptions its statement lists."
