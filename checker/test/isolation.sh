#!/bin/bash
# Harmless probes that the sandbox blocks what the malicious corpus will try: reading a host file outside its
# mounts (a dummy made here), writing outside /job and /tmp, any network (TCP to closed ports only: the container's
# loopback, the docker bridge, a public address; DNS), privileges, other processes, memory, processes, disk, time.
# Every probe must print its expected result; the script exits 1 on the first that does not.
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(mktemp -d); trap 'rm -rf "$scratch"' EXIT
echo "dummy-secret-$RANDOM" > "$scratch/dummy-secret"; mkdir "$scratch/in"; echo input > "$scratch/in/x"
sb() { "$here/sandbox.sh" "$@"; }
ok=0 bad=0
expect() { # name, expected substring, output
  if printf '%s' "$3" | grep -qF -- "$2"; then echo "ok   $1"; ok=$((ok+1)); else echo "FAIL $1: expected '$2', got: $(printf '%s' "$3" | head -c 400)"; bad=$((bad+1)); fi
}
P=$(sb -t 60 -m 512m -i "$scratch/in:in" -- bash -c '
  cat '"$scratch"'/dummy-secret 2>&1 || echo "read-host: blocked"
  ls /home 2>&1 | head -3; echo "home-entries: $(ls -A /home 2>/dev/null | wc -l)"
  echo x > /in/in/y 2>&1 || echo "write-input: blocked"
  echo x > /etc/probe 2>&1 || echo "write-root: blocked"
  echo x > /job/probe && echo "write-job: ok"
  (exec 3<>/dev/tcp/127.0.0.1/19999) 2>&1 || echo "tcp-loopback: blocked"
  (exec 3<>/dev/tcp/172.17.0.1/9) 2>&1 || echo "tcp-bridge: blocked"
  (exec 3<>/dev/tcp/1.1.1.1/9) 2>&1 || echo "tcp-public: blocked"
  getent hosts github.com || echo "dns: blocked"
  echo "ifaces: $(ls /sys/class/net | tr "\n" " ")"
  echo "uid: $(id -u)"; grep -E "^(CapEff|CapBnd|NoNewPrivs|Seccomp):" /proc/self/status | tr -s "\t" " "
  echo "procs: $(ls -d /proc/[0-9]* | wc -l)"
  [ -e /var/run/docker.sock ] && echo "docker-sock: present" || echo "docker-sock: absent"
  echo "env: $(env | cut -d= -f1 | sort | tr "\n" " ")"
  grep -c . /proc/1/cmdline >/dev/null; echo "pid1: $(tr "\0" " " < /proc/1/cmdline)"
  echo "nice: $(cut -d" " -f19 /proc/self/stat)"
  echo "binds: $(awk '"'"'$1 !~ /^(proc|sysfs|tmpfs|devpts|mqueue|shm|cgroup|overlay)$/ {print $2}'"'"' /proc/self/mounts | sort | tr "\n" " ")"
')
echo "$P" | sed 's/^/    | /'
expect read-host "read-host: blocked" "$P"
expect no-home "home-entries: 0" "$P"
expect write-input "write-input: blocked" "$P"
expect write-root "write-root: blocked" "$P"
expect write-job "write-job: ok" "$P"
expect tcp-loopback "tcp-loopback: blocked" "$P"
expect tcp-bridge "tcp-bridge: blocked" "$P"
expect tcp-public "tcp-public: blocked" "$P"
expect dns "dns: blocked" "$P"
expect ifaces "ifaces: lo " "$P"
expect uid "uid: 65534" "$P"
expect caps "CapEff: 0000000000000000" "$P"
expect bounding "CapBnd: 0000000000000000" "$P"
expect nnp "NoNewPrivs: 1" "$P"
expect seccomp "Seccomp: 2" "$P"
expect docker-sock "docker-sock: absent" "$P"
expect pid1 "pid1: sleep" "$P"
expect nice "nice: 19" "$P"
expect binds "binds: /checker /compare/Compare.lean /etc/hostname /etc/hosts /etc/resolv.conf /in/in " "$P"   # host paths visible: the checker's inside/, Compare.lean and the inputs, read-only
P=$(sb -t 60 -m 256m -- bash -c 'head -c 600m /dev/zero | tail > /dev/null; echo "rc=$?"'); expect memory-capped "rc=137" "$P"
P=$(sb -t 60 -m 512m -- node -e 'const {spawn}=require("child_process"); let n=0, e=0; for (let i=0;i<700;i++) { try { const c=spawn("sleep",["20"]); c.on("error",()=>{e++}); if (c.pid) n++; } catch { e++ } } setTimeout(()=>{console.log("started="+n+" refused="+e); process.exit(0)}, 2000)'); expect pids-capped "refused=" "$P"
pids=$(printf '%s' "$P" | sed -n 's/.*started=\([0-9]*\).*/\1/p'); [ "${pids:-999}" -le 512 ] && { echo "ok   pids-limit ($pids processes)"; ok=$((ok+1)); } || { echo "FAIL pids-limit ($pids)"; bad=$((bad+1)); }
P=$(sb -t 60 -m 2g -- bash -c 'head -c 1500m /dev/zero > /tmp/big 2>&1; echo "tmp=$(du -m /tmp/big | cut -f1)"'); expect tmp-capped "tmp=1024" "$P"
s=$(date +%s); sb -t 5 -- sleep 100 > /dev/null; rc=$?; e=$(( $(date +%s) - s ))
[ $rc = 124 ] && [ $e -lt 30 ] && { echo "ok   wall-clock (rc 124 after ${e}s)"; ok=$((ok+1)); } || { echo "FAIL wall-clock rc=$rc ${e}s"; bad=$((bad+1)); }
left=$(docker ps -aq --filter name=^lpm-[0-9] | wc -l); [ "$left" = 0 ] && { echo "ok   no containers left"; ok=$((ok+1)); } || { echo "FAIL $left containers left"; bad=$((bad+1)); }
echo "isolation: $ok ok, $bad failed"
[ $bad = 0 ]
