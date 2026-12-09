#!/bin/bash
# sandbox.sh [-t SECONDS] [-m MEM] [-c CPUS] [-p PIDS] [-j JOBSIZE] [-e NAME=VALUE]... [-i HOSTPATH:NAME]... [-o FILE]... -- CMD...
# Runs CMD in a fresh container of the checker environment (DESIGN.md §3.6): no network, read-only root, all
# capabilities dropped, no new privileges, user 65534, pids, memory (swap included) and CPU limits, low CPU weight
# and nice 19, LEAN_NUM_THREADS=4. Inputs are mounted read-only at /in/NAME. The only writable places are /job and
# /tmp, both tmpfs inside the container's memory limit, gone with the container. The wall clock is the container's
# first process (`sleep`), and docker kill from outside as well. What leaves: CMD's stdout (capped at 8 MB) and
# its exit code, and each -o FILE (relative to /job, capped at LPM_OUT_CAP bytes, default 256 MB) copied to
# $LPM_OUT/FILE. CMD's stderr is merged into its stdout. -p: the process limit (512); -j: the size of /job (8g);
# -e: a variable for CMD (the data-only path's limits, set by the checker's own code). Exit code: CMD's, or 124 on timeout, 125 if the sandbox could not start.
set -u -o pipefail
# LPM_LOCK=FILE: one sandbox at a time across processes (the build host and the signer on one small box)
# LPM_CGROUP=NAME.slice: the container's cgroup parent (systemd driver), so that a slice's limits (memory, CPU
# weight) cover the sandbox together with the services that start it
if [ -n "${LPM_LOCK:-}" ] && [ -z "${LPM_LOCKED:-}" ]; then exec env LPM_LOCKED=1 flock "$LPM_LOCK" "$0" "$@"; fi
here=$(dirname "$(readlink -f "$0")")
t=3600 mem=16g cpus=4 pids=512 job=8g mounts= outs= envs=
image=${LPM_IMAGE:-lean-proof-env:lean-4.36.0-kit-0.2.0}
while [ $# -gt 0 ]; do
  case $1 in
  -t) t=$2; shift 2 ;; -m) mem=$2; shift 2 ;; -c) cpus=$2; shift 2 ;; -p) pids=$2; shift 2 ;; -j) job=$2; shift 2 ;;
  -e) case $2 in LPM_[A-Z_]*=[A-Za-z0-9]*) ;; *) echo "sandbox: bad variable $2" >&2; exit 125 ;; esac
      case ${2#*=} in *[!A-Za-z0-9]*) echo "sandbox: bad variable $2" >&2; exit 125 ;; esac; envs="$envs -e $2"; shift 2 ;;
  -i) src=${2%:*} name=${2##*:}
      case $name in *[!A-Za-z0-9_.-]* | '') echo "sandbox: bad input name $name" >&2; exit 125 ;; esac
      mounts="$mounts --mount type=bind,src=$(readlink -f "$src"),dst=/in/$name,readonly"; shift 2 ;;
  -o) outs="$outs $2"; shift 2 ;;
  --) shift; break ;;
  *) echo "sandbox: unknown option $1" >&2; exit 125 ;;
  esac
done
name=lpm-$$-$(od -An -N4 -tx4 /dev/urandom | tr -d ' ')
# shellcheck disable=SC2086
docker run -d --name "$name" --network none --read-only --cap-drop ALL --security-opt no-new-privileges \
  --user 65534:65534 --pids-limit "$pids" --memory "$mem" --memory-swap "$mem" --cpus "$cpus" --cpu-shares 64 \
  --ulimit core=0 --ulimit nofile=4096:4096 --ipc none --hostname sandbox --log-driver none \
  ${LPM_CGROUP:+--cgroup-parent "$LPM_CGROUP"} \
  --tmpfs /tmp:rw,nosuid,nodev,size=1g,mode=1777 --tmpfs "/job:rw,nosuid,nodev,exec,size=$job,mode=1777" \
  $mounts --mount "type=bind,src=$here/inside,dst=/checker,readonly" \
  --mount "type=bind,src=$here/Compare.lean,dst=/compare/Compare.lean,readonly" \
  $envs -e HOME=/tmp -e LEAN_NUM_THREADS=4 -w /job "$image" sleep "$t" > /dev/null || exit 125
( sleep $((t + 5)); docker kill "$name" > /dev/null 2>&1 ) 2> /dev/null & watch=$!; disown $watch
start=$(date +%s)
docker exec -w /job "$name" nice -n 19 sh -c 'exec "$@" 2>&1' sh "$@" | head -c 8388608
rc=${PIPESTATUS[0]}
[ "$(docker inspect -f '{{.State.Running}}' "$name" 2>/dev/null)" = true ] && [ $(($(date +%s) - start)) -lt "$t" ] || rc=124
for f in $outs; do
  mkdir -p "${LPM_OUT:?}/$(dirname "$f")"
  docker exec "$name" cat "/job/$f" 2>/dev/null | head -c "${LPM_OUT_CAP:-268435456}" > "$LPM_OUT/$f"
done
pkill -P $watch 2>/dev/null; kill $watch 2>/dev/null
docker rm -f "$name" > /dev/null 2>&1
exit "$rc"
