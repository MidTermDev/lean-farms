# Deviations from DESIGN.md (checker builder)

Where the checker (`checker/`) does not follow the design to the letter, the smallest thing that works was done and
is recorded here, for the owner to accept or send back.

## The sandbox on this box (§3.6, §6.7)

* **Runtime.** Docker 29 (rootful daemon; the `ubuntu` user is in the `docker` group) with runc, Docker's default
  seccomp profile and AppArmor profile. gVisor (`runsc`) is not installed, rootless Docker/Podman is not possible
  (no `newuidmap`; Podman, bubblewrap, firejail and nsjail are absent), and `unshare -r` fails
  (`kernel.apparmor_restrict_unprivileged_userns = 1`). Installing any of them needs sudo, which was not used.
  Consequence: the container shares the host kernel, and a kernel or runc escape would be root on this machine (the
  validator's). This is acceptable only for our own test corpus, as §6.7 says; public uploads need the dedicated build
  host (§3.10), ideally with gVisor. Membership of the `docker` group is itself root-equivalent: the signer's user
  (which reads the checker key) needs it to start sandboxes; on the mainnet signer host the sandbox should be
  rootless (Podman or rootless Docker) so that the key holder is not root-equivalent.
* **Measured isolation** (`checker/test/isolation.sh`, 25 probes, all pass): a host file outside the mounts cannot be
  read (not in the mount namespace); `/`, the inputs, the checker's files, the toolchain and the kit are read-only;
  only `/job` (tmpfs, 8 GB) and `/tmp` (tmpfs, 1 GB) are writable, both counted in the memory limit and gone with the
  container; network namespace with `lo` only (TCP to the container's loopback refused, to the host's docker bridge
  and to a public address "network unreachable", no DNS); uid 65534, no capabilities (effective and bounding sets 0),
  `NoNewPrivs` 1, seccomp filter on; no Docker socket; own PID namespace (only the container's processes visible);
  environment limited to HOME, PATH, LEAN_NUM_THREADS, HOSTNAME; memory limit enforced (OOM kill at the limit, swap
  included); pids limit 512 (504 processes started, then refused); `/tmp` stops at 1 GB; wall clock enforced (the
  container's first process is `sleep T`, and `docker kill` from outside at T + 5 s); no container left behind.
  Not isolated: the kernel itself (shared), CPU caches and timing side channels, `/proc/cpuinfo`, `/proc/meminfo`
  and similar host-wide information, and the host's disk I/O bandwidth (no I/O limit set).
* **Limits on this box** (low priority, §6.7): `--memory 16g` (design 32g), `--cpus 4` (design 8), `--cpu-shares 64`,
  `nice -n 19`, `LEAN_NUM_THREADS=4`; jobs run one at a time (the scripts never start two). `LPM_MEM` raises the
  memory limit for larger proofs.
* **Job directory**: a tmpfs inside the container (size-capped and memory-counted) rather than a quota'd host
  filesystem. Outputs leave through `docker exec cat`, capped on the host (stdout 8 MB, each output file
  `LPM_EXPORT_CAP`).
* **Export cap**: 256 MB by default (design: 2 GB), `LPM_EXPORT_CAP`; a larger export is rejected.

## Files and formats

* **Unpacking (B2).** Archives and statement packages are read in memory by trusted Node code (`common.mjs`, a
  ustar/pax reader over `zlib.gunzipSync` with `maxOutputLength`), checked against the rules, and only the checked
  regular files are written out and mounted read-only into the sandbox. No `tar` runs on untrusted input. The design
  places the unpacking inside the sandbox; parsing in memory with the same rules is at least as strict.
* **Package file rules.** Only `Bounty.lean`, `Bounty/**/*.lean` (path segments `[A-Za-z0-9_]+`), `program.so`,
  `README.md` and `bounty.json` are accepted; any other file is refused (the design forbids some names and allows the
  listed ones; nothing else is listed). Directory entries are allowed and ignored. macOS archives need
  `COPYFILE_DISABLE=1` (AppleDouble `._*` files are refused).
* **Lint.** Token level, over the source with comments and string/char literals blanked: refused tokens (the
  design's list plus `admit`, `run_tac`, `by_elab`, `attribute`, `declare_syntax_cat`, `ofReduceBool`,
  `trustCompiler`, `addDecl`, `skipKernelTC`, `debug`, `native`, `prelude`, `meta`, `module`, `seal`, simprocs,
  `register_*` and others) wherever they occur as a dotted component; any `#command`; any identifier ending in `%`;
  any backtick (quotations, name literals); control and bidirectional characters; `set_option` other than
  `maxHeartbeats`/`maxRecDepth`; imports other than `Init`, `Std*`, `Kit*`, `Spec*`, `LeanSVM*`, `Bounty*`;
  attributes other than `simp reducible irreducible semireducible inline noinline specialize ext grind instance
  local scoped`. It errs on the side of refusing (an identifier with a component such as `prefix` or `export` is
  refused). It does not check that commands are in the design's allowed list one by one; the blacklist and the
  kernel's printing beside the source stand in for that. `Bounty/Built.lean` is not linted when `program.so` is
  present: it is generated by `spec-gen.mjs` in the sandbox and a sponsor's file must equal it byte for byte.
* **Environment hash.** `checker/envs.json` holds the local image ID of the image built on this box from
  `checker/env/lean-4.36.0-kit-0.2.0/Dockerfile` until CI pushes the image and the registry digest replaces it.
  The CI workflow is `checker/env/ci.yml` (this builder writes only `checker/`): it must move to
  `.github/workflows/` to run.
* **Job objects (§5.4)**, additions: every job carries `statement_file` (sha256 of the package's `.tar.gz`, so that
  `/internal/files` can serve it; `statement_hash` is a manifest hash, not a file hash); `role=sign` check jobs carry
  the build host's `export_sha256`, `log_sha256` and `exit_code`, and a check job whose `archive_sha256` is null
  asks for the lapse decision.
* **POST bodies (§5.4).** `/internal/jobs/:id/export`: `{exit_code, log, log_sha256, export_sha256, export}` (log
  and export base64). `/internal/jobs/:id/result`: the signed record `{record, verdict_hash, signature, checker}`
  plus `award_signature` (or null).
* **Upload receipt** (§3.5 S1 names it, the design does not freeze it): `{receipt: {v: 1, kind: "receipt", bounty,
  index, archive_sha256, uploaded}, signature, signer}`, ed25519 by the backend's key over
  `0xff ‖ "lean-proof-market receipt v1\n" ‖ sha256(receipt JSON in that key order, no whitespace)`; helpers
  `signReceipt`/`verifyReceipt` in `checker/common.mjs`.
* **Preflight record** key order (§3.8 lists its fields, not their order): `v, kind, cluster, statement_hash,
  env_hash, build_hash, program, x_s_sha256, kernel_print, flags, sanity, tools, chain_match, result, reason,
  started, finished, checker_commit, prev` (`result` is `ok` or `refused`; `sanity` is
  `{satisfiable, discriminates}`; `chain_match` is `match`, `differs`, `not_checked` or `none`).
* **Signed objects**: `{record, verdict_hash, signature, checker}`, signature and key in base58.
* **Records with result `error`** (infrastructure faults: retried) are not signed or published, so the record
  chain holds final verdicts only.

## Checking

* **Kernel disagreement.** nanoda refuses axioms outside the three (`unpermitted_axiom_hard_error`), which
  leanchecker does not judge; so a nanoda refusal counts as a disagreement (verdict `error`) only when Compare (which
  checks the axioms) accepts, and a leanchecker refusal only when nanoda accepts.
* **Vacuity probes.** `try unfold Bounty.Target; first | decide | trivial | simp | omega | grind` on `Target` and
  `¬ Target`, 120 s each, in the statement's sandbox. The hypothesis heuristic of §3.4.6 ("∀ x, H x → … with no
  ∃ x, H x") is replaced by the flag `NO_SATISFIABLE` when `Sanity.lean` has no `Bounty.Sanity.satisfiable`; only the
  two recommended sanity names are recognized (badges: both kernels accept their export).
* **Flags**: `TRIVIAL`, `REFUTED`, `NO_SANITY`, `NO_SATISFIABLE`, `MODEL_LEVEL` (no `program.so`),
  `UNMODELLED_SYSCALL:<hashes>`, `NOT_SBPF_V3:<e_flags>`, `BAD_ELF`, `CHAIN_DIFFERS`, `CHAIN_NOT_CHECKED`.
* **Chain reads.** The Submit of an index is found among the market's top-level instructions of the bounty's
  finalized transactions, matched with the index logs the market itself writes (a Submit made through a call from
  another program is not recognized); at most 50,000 signatures are scanned. The on-chain program comparison runs
  only when `bounty.json` names a program and `LPM_RPC` is set. The RPC paths are written to the design but untested
  against a cluster (no market is deployed yet); the tests read the chain from fixtures.
* **A bounty that is not OPEN** (awarded to another index) gives `error` (retried) rather than a final rejection,
  since a Veto can reopen it.
* **Observation, as designed:** a build failure reported by the build host is a final `rejected` (§3.5 S4), so a
  compromised build host can reject honest submissions (it cannot get a false one accepted). Re-building a
  rejected submission on a second host before the verdict would close this; not done.
* **Awards.** One per bounty, logged in `state/awards.jsonl` when sent. "The checker never awards a vetoed
  submission again" is not implemented (it needs the bounty's Veto history from chain).
