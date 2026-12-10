#!/bin/bash
# The end-to-end run of DESIGN.md §7.5: the programs, the backend and the checker (sandboxed, as built) together on a
# cluster, driven by scripts/e2e.mjs.
#   scripts/e2e.sh local    a fresh local validator (Agave 4.x: older ones refuse sBPF v3) with the SPL programs it
#                           ships (Token, Token-2022, associated token); deploys market, treasury and the Lean AMM build,
#                           makes the test $LEAN mint, the pool and both configs (scripts/devnet-setup.mjs), starts
#                           the backend and the checker, runs the scenario, and stops everything it started
#   scripts/e2e.sh devnet   devnet, set up beforehand with scripts/devnet-setup.mjs (KEYS): starts the backend and
#                           the checker here, runs the scenario, stops them
# Environment: SOLANA_BIN (the Agave 4.x bin directory), WORK (state, logs; default ~/lpm-e2e/<cluster>), KEYS (role
# key files; local: WORK/keys, made here), DEPLOYER (devnet: the funded wallet), PORT (backend, 18080),
# RPC_PORT (local validator, 18899; it also takes RPC_PORT+1 for websockets).
# The box is shared: the checker runs one sandbox at a time (LPM_LOCK), under nice, LEAN_NUM_THREADS=4, and builds
# only for the wallets in WORK/allow.txt (LPM_ALLOW, DESIGN.md §3.11), which the scenario fills with its own actors;
# the backend learns that list from the checker.
set -euo pipefail
cluster=${1:?usage: scripts/e2e.sh local|devnet}
repo=$(cd "$(dirname "$0")/.." && pwd)
export PATH="${SOLANA_BIN:-$HOME/.local/share/solana/install/releases/4.3.0/solana-release/bin}:$PATH"
WORK=${WORK:-$HOME/lpm-e2e/$cluster}
PORT=${PORT:-18080} RPC_PORT=${RPC_PORT:-18899}
mkdir -p "$WORK/logs"
pids=()
stop() { # by pid: SIGINT (the validator ignores SIGTERM), then SIGKILL after 15 s
  for p in "${pids[@]}"; do kill -INT "$p" 2>/dev/null || true; done
  for _ in $(seq 15); do alive=0; for p in "${pids[@]}"; do kill -0 "$p" 2>/dev/null && alive=1; done; [ $alive = 0 ] && break; sleep 1; done
  for p in "${pids[@]}"; do kill -KILL "$p" 2>/dev/null || true; done; wait 2>/dev/null || true
}
trap stop EXIT
log() { echo "[$(date +%T)] $*"; }

if [ "$cluster" = local ]; then
  export KEYS=${KEYS:-$WORK/keys} RPC=http://127.0.0.1:$RPC_PORT
  export DEPLOYER=$KEYS/deployer.json DELAY=${DELAY:-30} GRACE=${GRACE:-420} INTERVAL=${INTERVAL:-30}
  export POOL_SOL=${POOL_SOL:-2000000000} POOL_LEAN=${POOL_LEAN:-230000000000}
  REVEAL=${REVEAL:-180} REFUSE=${REFUSE:-240}
  export VAULT_TERM=${VAULT_TERM:-3600}
  rm -rf "$WORK/ledger" "$WORK/data" "$WORK/checker-state" "$KEYS"
  mkdir -p "$KEYS" && chmod 700 "$KEYS"
  for k in deployer market treasury amm mint admin checker treasury-admin buyback market-config treasury-config pool lp-mint receipt cranker; do
    solana-keygen new --no-bip39-passphrase -s -o "$KEYS/$k.json" > /dev/null; chmod 600 "$KEYS/$k.json"
  done
  log "local validator: rpc $RPC_PORT, ledger $WORK/ledger"
  nice solana-test-validator --ledger "$WORK/ledger" --rpc-port "$RPC_PORT" --faucet-port $((RPC_PORT + 11)) \
    --gossip-port $((RPC_PORT + 21)) --dynamic-port-range $((RPC_PORT + 31))-$((RPC_PORT + 91)) --bind-address 127.0.0.1 \
    --limit-ledger-size 50000000 --quiet > "$WORK/logs/validator.log" 2>&1 &
  pids+=($!); echo $! > "$WORK/validator.pid"
  for _ in $(seq 90); do [ "$(solana -u "$RPC" slot 2> /dev/null || echo 0)" -gt 20 ] && break; sleep 1; done
  u=(-u "$RPC")
  solana "${u[@]}" airdrop 100 "$(solana-keygen pubkey "$DEPLOYER")" > /dev/null
  solana "${u[@]}" transfer --allow-unfunded-recipient --keypair "$DEPLOYER" "$(solana-keygen pubkey "$KEYS/admin.json")" $((POOL_SOL / 1000000000 + 1)) > /dev/null
  log "deploy: market, treasury, Lean AMM (sBPF v3, Agave $(solana --version | cut -d' ' -f2))"
  for p in market:build/market-devnet.so treasury:build/treasury.so amm:tests/programs/lean_amm.so; do   # (the devnet build: delay floor 30 s)
    for try in 1 2 3; do
      solana "${u[@]}" program deploy "$repo/${p#*:}" --program-id "$KEYS/${p%%:*}.json" --keypair "$DEPLOYER" --upgrade-authority "$DEPLOYER" \
        >> "$WORK/logs/deploy.log" 2>&1 && break
      [ $try = 3 ] && { echo "deploy of ${p%%:*} failed (logs/deploy.log)"; exit 1; }; sleep 5
    done
  done
  log "test \$LEAN: Token-2022, 6 decimals, metadata pointer and token metadata, no freeze authority"
  admin=$(solana-keygen pubkey "$KEYS/admin.json") mint=$(solana-keygen pubkey "$KEYS/mint.json")
  T22=TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb
  spl-token "${u[@]}" create-token "$KEYS/mint.json" --program-id $T22 --enable-metadata --decimals 6 --mint-authority "$admin" --fee-payer "$DEPLOYER" > /dev/null
  spl-token "${u[@]}" initialize-metadata "$mint" "Lean Client (local)" LEAN https://proofs.leanclient.app/lean-devnet.json --mint-authority "$KEYS/admin.json" --fee-payer "$DEPLOYER" > /dev/null
  spl-token "${u[@]}" create-account "$mint" --owner "$admin" --fee-payer "$DEPLOYER" > /dev/null
  spl-token "${u[@]}" mint "$mint" 10000000 --recipient-owner "$admin" --mint-authority "$KEYS/admin.json" --fee-payer "$DEPLOYER" > /dev/null
  log "pool, market config, treasury config"
  (cd "$repo" && node scripts/devnet-setup.mjs pool && node scripts/devnet-setup.mjs treasury-accounts && VAULT_TERM=$VAULT_TERM node scripts/devnet-setup.mjs configs) > "$WORK/logs/setup.log"
else
  export KEYS=${KEYS:-$HOME/.config/lean-proof-market/devnet} RPC=${RPC:-https://api.devnet.solana.com}
  export DEPLOYER=${DEPLOYER:-$HOME/.config/lean-proof-market/devnet-deployer.json}
  REVEAL=${REVEAL:-300} REFUSE=${REFUSE:-600}
  # (the public node limits requests: the backend reads the chain less often)
  POLL_MS=${POLL_MS:-8000}
  mkdir -p "$WORK"
fi

pk() { solana-keygen pubkey "$KEYS/$1.json"; }
token=$(od -An -N16 -tx1 /dev/urandom | tr -d ' \n')
log "backend on :$PORT"
CLUSTER=devnet RPC_URL=$RPC PORT=$PORT MARKET_PROGRAM=$(pk market) MARKET_CONFIG=$(pk market-config) \
  TREASURY_PROGRAM=$(pk treasury) TREASURY_CONFIG=$(pk treasury-config) REVEAL_WINDOW=$REVEAL REFUSE_AFTER=$REFUSE DATA_DIR=$WORK/data \
  CHECKER_TOKEN=$token RECEIPT_KEY=$KEYS/receipt.json CRANK_KEY=$KEYS/cranker.json BUYBACK_KEY=$KEYS/buyback.json \
  RELEASE_EVERY=10 BUYBACK_EVERY=15 POLL_MS=${POLL_MS:-3000} LISTING_MIN_SOL=0 LISTING_MIN_LEAN=0 \
  CRANK_FLOOR=${CRANK_FLOOR:-5000000} CRANK_DAILY_BUDGET=${CRANK_DAILY_BUDGET:-500000000} \
  nice node "$repo/server/index.mjs" > "$WORK/logs/backend.log" 2>&1 &
pids+=($!)
for _ in $(seq 60); do curl -sf "http://127.0.0.1:$PORT/health" > /dev/null && break; sleep 1; done
log "checker: build host and signer (one sandbox at a time, allow-list $WORK/allow.txt)"
: > "$WORK/allow.txt"
export LPM_ALLOW=$WORK/allow.txt
export LPM_API=http://127.0.0.1:$PORT LPM_TOKEN=$token LPM_KEY=$KEYS/checker.json LPM_CLUSTER=devnet LPM_RPC=$RPC \
  LPM_MARKET=$(pk market) LPM_CONFIG=$(pk market-config) LPM_REVEAL=$REVEAL LPM_REFUSE_AFTER=$REFUSE LPM_STATE=$WORK/checker-state \
  LPM_BACKEND_KEY=$(pk receipt) LPM_SEND=1 LPM_LOCK=$WORK/sandbox.lock LEAN_NUM_THREADS=4
nice node "$repo/checker/buildhost.mjs" > "$WORK/logs/buildhost.log" 2>&1 & pids+=($!)
nice node "$repo/checker/sign.mjs" serve > "$WORK/logs/signer.log" 2>&1 & pids+=($!)
unset LPM_KEY LPM_TOKEN
log "scenario (scripts/e2e.mjs)"
API=http://127.0.0.1:$PORT ACTORS=$WORK/actors-$(date +%s).json ALLOW_FILE=$WORK/allow.txt node "$repo/scripts/e2e.mjs" 2>&1 | tee "$WORK/logs/e2e.log"
rc=${PIPESTATUS[0]}
log "watchdog"
# (exit 3: no mismatch, but an Award rests on a refused lower index whose veto window is still open: a warning to review)
set +e
node "$repo/scripts/watch.mjs" --rpc "$RPC" --api "http://127.0.0.1:$PORT" --market "$(pk market)" --config "$(pk market-config)" --once --skew "$([ "$cluster" = local ] && echo 900 || echo 120)" | tee -a "$WORK/logs/e2e.log"
w=${PIPESTATUS[0]}
set -e
[ "$w" = 0 ] || [ "$w" = 3 ] || rc=1
exit "$rc"
