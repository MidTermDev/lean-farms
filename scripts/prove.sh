#!/bin/sh
# scripts/prove.sh NAME MODULE NAMESPACE: `lsk prove`'s bytecode step for build/NAME.so (lsk itself expects one module
# named Program): the kit's spec-gen writes the build as a Lean definition (Proof/Built/NAME.lean), its proof-gen the
# theorem that the build refines NAMESPACE.entrypoint (Proof/NAME.lean), and refine_auto proves it, or not. Prints
# PROVEN only if Lean's kernel checked the theorem and it rests on Lean's three standard axioms alone.
# PROVE_TIMEOUT (seconds) and PROVE_MEM_GB (resident memory of the build, all processes) cap the attempt: the box is
# shared with a live validator.
set -u
n=$1 mod=$2 ns=$3
kit=${KIT:-.lake/packages/lean-solana-kit}
limit=${PROVE_TIMEOUT:-3600}
mem=$(( ${PROVE_MEM_GB:-24} * 1024 * 1024 ))
mkdir -p Proof/Built build/prove
node "$kit/scripts/spec-gen.mjs" "build/$n.so" "$n" > "Proof/Built/$n.lean" || exit 1
BUILT_DIR=Proof/Built node "$kit/scripts/proof-gen.mjs" "$n" "$mod" "$ns" > "Proof/$n.lean" || exit 1
log=build/prove/$n.log
start=$(date +%s)
setsid nice lake build "Proof.$n" > "$log" 2>&1 &
pid=$!
why=""
while kill -0 $pid 2> /dev/null; do
  sleep 2
  used=$(ps -o rss= -s $pid 2> /dev/null | awk '{s += $1} END {print s + 0}')
  peak=$(( used > ${peak:-0} ? used : ${peak:-0} ))
  if [ $(( $(date +%s) - start )) -ge "$limit" ]; then why="it ran over ${limit} s"; fi
  if [ "$used" -ge "$mem" ]; then why="it used over ${PROVE_MEM_GB:-24} GB"; fi
  if [ -n "$why" ]; then
    at=$(ps -o args= -s $pid 2> /dev/null | grep -o 'Proof/[^ ]*\.lean' | head -n 1)
    pkill -KILL -s $pid 2> /dev/null; break
  fi
done
wait $pid; rc=$?
took=$(( $(date +%s) - start ))
echo "$n: lake build Proof.$n: exit $rc after $took s, peak $(( ${peak:-0} / 1024 )) MB${why:+ (stopped: $why, checking ${at:-?})}"
if [ -n "$why" ] || [ $rc -ne 0 ]; then
  tail -n 20 "$log"
  echo "bytecode ($n): NOT PROVEN. refine_auto did not prove build/$n.so${why:+ ($why)}; what it handles is listed in"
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
