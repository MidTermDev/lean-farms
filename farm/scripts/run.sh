#!/bin/sh
# scripts/run.sh CMD...: run CMD niced, on 4 Lean threads, in a systemd scope with a hard memory cap (MEM, default
# 40G; no swap). The box is shared with a live validator: every Lean build goes through this.
exec systemd-run --user --scope -q -p MemoryMax="${MEM:-24G}" -p MemorySwapMax=0 \
  nice -n 15 env LEAN_NUM_THREADS=4 "$@"
