#!/bin/bash
# local-check.sh STATEMENT ARCHIVE (DESIGN.md §3.10): the check a prover runs before committing, in the checker
# environment's sandbox: builds the statement and the submission (build.sh: the build host's B2-B3), then the two
# kernels and Compare.lean on the exports (sign.mjs kernels: the signer's S3). No key, no chain. STATEMENT and
# ARCHIVE are .tar.gz files or directories. Needs docker, node and the environment image (LPM_IMAGE; envs.json).
set -u
[ $# = 2 ] || { echo "usage: local-check.sh STATEMENT ARCHIVE" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
if ! "$here/build.sh" statement "$1" "$w/s"; then cat "$w/s/build.log"; echo "verdict: the statement does not build"; exit 1; fi
if ! "$here/build.sh" solution "$1" "$2" "$w/b"; then cat "$w/b/build.log"; echo "verdict: rejected (build)"; exit 1; fi
if LPM_STATE=$w/state node "$here/sign.mjs" kernels "$w/s/xs.ndjson" "$w/b/solution.ndjson"; then echo "verdict: accepted"
else echo "verdict: rejected"; exit 1; fi
