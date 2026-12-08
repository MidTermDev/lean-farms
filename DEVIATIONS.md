# Deviations from DESIGN.md (program builder)

Where the programs, tests or scripts on branch `program` differ from DESIGN.md, and why. Each is the smallest change
that works; DESIGN.md itself is unchanged (its §7.2 asks for an edit there first: these are proposals for it).
Other builders: items 1–4 change what you read or send.

## Interfaces that changed

1. **Market config is 200 bytes, not 160: a checker change waits out the veto window** (owner's default, §6.7).
   Two fields after `grace`: `next_checker` at 160..192 and `next_from` (u64) at 192..200 (0: nothing pending).
   Rent 2,282,880 lamports. The key `Award` accepts at time `now` is `next_checker` if `next_from != 0 && now ≥
   next_from`, else `checker` (`checkerAt` in `web/src/market.js`). `SetConfig` with a checker other than the current
   one records it as pending with `next_from = now + delay` (the delay before the change, so the same call cannot
   shorten it); sent again with the same pending checker it keeps its time; with the current checker it clears what
   is pending; a change that has come due becomes `checker` at the next `SetConfig`. Admin, fee vault and times
   change at once. Offsets 0..160 are as designed. The signer and watchdog must use the effective checker.
2. **The $LEAN vault is closed when a bounty closes** (owner's default, §6.7; §2.3 said it stays open). `Release`
   and `Refund` of a $LEAN bounty, after the signed `TransferChecked` of the whole balance (skipped when 0), call
   Token-2022 `CloseAccount` (`[9]`; vault (W), sponsor (W), vault_auth signed by `["vlt1", bounty, bump]`): the
   vault's rent goes to the sponsor. Account lists unchanged. A top-up sent after close now fails instead of being lost.
3. **Two accounts may repeat account 0.** DESIGN says every duplicate entry is refused; that refuses a `SetConfig`
   that keeps the same admin and a `Submit` whose payee is the prover's own wallet (the app's default payee for SOL
   bounties, §5.5). So `SetConfig`'s `new_admin`, `Submit`'s `payee` and treasury `Set`'s `new_admin` may be the same
   account as account 0; every other account of every instruction must be distinct, as designed.
4. **Treasury `Buyback` has 15 accounts: `system_program` appended (index 14), and `auth` is writable.** The fees go
   fee vault → `auth` (the program's own lamport move) → `wsol` by a System `Transfer` that `auth` signs with its
   seeds, then `SyncNative`, then the AMM `Swap`. Reason: Agave refuses a call when the caller's instruction looks
   unbalanced to it, and it brings the caller's lamport changes into a call only for the accounts the call names
   (`TransactionContext::push`). Moving lamports to `wsol` and then calling `SyncNative` (one account) fails with
   `UnbalancedInstruction`; p-token refuses a second account in `SyncNative` (it expects only the Rent sysvar
   there). The System transfer names the treasury config as a third, unused writable account, so both sides of the
   fee vault's move are seen. Tested against the real p-token, System program and Lean AMM build.

## Smaller differences

5. Treasury error codes (DESIGN gives none): 1 NotOpen, 4 TooEarly, 6 WrongAdmin (also: not the buyback authority),
   7 WrongAccount, 8 BadVault (wSOL / $LEAN account checks, authority signed), 9 BadKind, 14 BadConfig (market
   config not the market's, or of another mint), 15 BadAmount (amount 0 or over `max_in`, `min_out` 0),
   16 MinOutNotMet (the program's own check after the swap), 17 BelowBase.
6. Treasury `Init` also requires `market_config.lean_mint == lean_mint`.
7. Market `InitConfig` also requires `lean_mint` to be a mint (82 bytes, or account type 1 at byte 165).
8. Instruction data lengths are checked exactly (17, 17, 139, 33, 69, 1, 1, 1; treasury 18, 17, 17, 9).
   `Release`/`Refund` with the account list of the other kind fail with `NotEnoughAccountKeys`; `Submit` at
   `submissions = 2^32 − 1` fails with `ArithmeticOverflow`.
9. `Post`, `InitConfig` and treasury `Init` zero the account's data before writing the record.
10. `Award` refuses a payee whose key is all zeros as a side effect (the zero `vault` of a SOL bounty, the zero
    `fee_vault` of a $LEAN one).
11. `lsk prove` expects one module named `Program`; `scripts/prove.sh` runs the same steps (kit spec-gen, proof-gen,
    refine_auto, axiom check) for `Market.Program` and `Treasury.Program`, with a time and memory cap (`make prove`).

## Deliverables and where they are

* `build/market.so`, `build/treasury.so` (committed; `make` rebuilds them byte for byte, sha256 printed).
* `web/src/market.js`: instruction builders (market, treasury, and the System/token instructions a page sends with
  them), decoders of the three accounts, `checkerAt`, `solPayout`, the commitment, program addresses
  (`vaultAuth`, `treasuryAuth`, `ataAddress`, `findProgramAddress` with its own SHA-256 and curve check), `submitIndex`
  (the index from a Submit's log line). No dependencies; u64 fields decode as BigInt.
* `web/src/market-fixtures.json`: every instruction kind the LiteSVM run sent (program id, accounts with flags, data,
  and the parameters it was built from) and account images (config, SOL bounty open and awarded, $LEAN bounty,
  treasury config). Regenerated by `make fixtures` (keys differ from run to run), which also checks market.js
  against it (`tests/market-js.mjs`).
* `scripts/devnet-setup.mjs`: prints the devnet steps; `pool`, `market`, `treasury`, `show` send the transactions
  that have no CLI (its serializer matches the Solana CLI's byte for byte).

## Proof status

* Source theorems (`make proofs`; all on Lean's three standard axioms): see the module docs of
  `Market/Proofs.lean` and `Treasury/Proofs.lean`.
* Bytecode (`make prove`, 2026-12-08): **NOT PROVEN, either program.** Neither attempt reached `refine_auto`: Lean
  ran out of the 20 GB cap while checking the kit's spec-gen module of the build itself (`Proof/Built/<name>.lean`,
  the instruction words decoded and checked by the kernel): market (2,109 instructions) after 843 s, treasury
  (1,787) after 238 s. The kit documents the same wall (Spec/AUTO.md: DutchAuction's module, 937 instructions,
  takes about 25 GB; the run itself did not finish). Paths, as DESIGN.md §2.8 lists: per-handler proofs in the kit
  (each `@[noinline]` handler proven once), splitting SOL and $LEAN bounties into two programs, or a hand proof.
  Until then: **source proven, bytecode tested** (146 LiteSVM checks against Agave's runtime and the real token
  programs). On this shared box do not raise the cap much: the first attempt's watchdog missed a child process and
  it grew past 40 GB before it was killed by hand (fixed: the watchdog now kills the whole session).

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

# Deviations and choices of the app/backend branch

Places where this branch (server/, web/, scripts/watch.mjs) adds to DESIGN.md or fills in a detail the design leaves
open. Nothing here changes an account layout, an instruction, a hash, a record format or a signature prefix.

## Additions to the public API (§5.3)

* `GET /api/statements/:hash/package`: the statement package as uploaded (packages are public). The bounty page's
  "run the check yourself" needs it for `checker/local-check.sh`; §5.3 lists only the file list and sources.
* `GET /api/bounties?wallet=<key>`: the bounties a wallet sponsored or committed to, each with `mine: {sponsor, claims}`;
  the "Mine" page (§5.5) needs it. The other filters are as listed.
* `GET /api/verdicts?after=<hash>` pages forward from that record (oldest first); `after=000…0` (64 zeros) starts at
  the first record. Without `after`, the newest `limit` records. The watchdog reads the whole chain this way.

## Details the design leaves open

* **Upload receipt** (§3.5 S1, §5.3): `{receipt: {v:1, kind:"receipt", bounty, index, archive_sha256, uploaded},
  signature, signer}`, ed25519 by the backend's key over `0xff ‖ "lean-proof-market receipt v1\n" ‖
  sha256(JSON of receipt, keys in that order)`, base58. This is the format the checker branch's `common.mjs`
  verifies. The backend's key comes from `RECEIPT_KEY` (else an ephemeral one); its public key is `receipt_key`
  in `/api/config`.
* **Internal API bodies** (§5.4): `POST /internal/jobs/:id/export` takes JSON `{exit_code, log, export}` (up to
  64 MB) or, for large exports, `application/octet-stream` with headers `X-Exit-Code` and `X-Log-Length` and the log
  followed by the export as the body (up to 2 GB, streamed to disk). `POST /internal/jobs/:id/result` takes
  `{record, signature, log?, award_signature?}`, the record as an object or its exact text, the signature in base58
  or hex (as checker/sign.mjs sends it; its `verdict_hash` and `checker` fields are recomputed, not trusted). The
  backend accepts a record only if the config's checker key signed it, its `prev` is the last stored record's hash,
  and it is about the job's bounty, index and archive (or statement). Jobs carry `statement_file` (the package's
  sha256 for `/internal/files/`), and after the build `export_sha256`, `log_sha256`, `exit_code`.
* **Taking jobs**: `GET /internal/jobs` leases the jobs it returns (70 min for a build, 20 min for a signature); a job
  whose lease runs out is offered again. A result `error` (which checker/sign.mjs does not publish) therefore just
  lets the lease run out; a posted `error` record re-queues the job after 5 minutes, at most 5 times.
* **Lapsed submissions**: when an index passes `R` without an upload, the backend queues a `check` job for the signer
  with `lapsed: true` and no archive, so the signer can publish the `lapsed` record (§3.5 S4).
* **Statement kind** (§6.7): a bounty is labelled *bytecode* when its package pins `program.so` and the preflight did
  not flag `MODEL_LEVEL`, *model-level* otherwise. A preflight record field `subject: "bytecode"|"model"` would be
  used if the checker adds one.
* **File rules**: web/src/pkg.js applies the checker branch's reading of §3.2 (a leading `./` dropped; `Solution/`
  and `Bounty/` folder entries allowed; only `Bounty.lean`, `Bounty/**.lean`, `program.so`, `README.md`,
  `bounty.json` in a package; links, devices and GNU long-name entries refused; bounty.json's six keys only). An
  archive that matches its commitment but breaks the rules is refused at upload (it then lapses).
* **Client address**: `X-Real-IP`, as Lean AMM's backend on Railway (Railway's edge sets it). Run elsewhere, the
  backend must sit behind a proxy that overwrites that header.

## Stand-in

* `web/src/market.js` is written by this branch from §2.3-§2.5 and marked as a stand-in; the program builder's
  module replaces it at the same path. Its API: `ix.{initConfig, setConfig, post, submit, award, veto, release,
  refund}` and `treasuryIx.{buyback, fund}` returning `{programId, keys: [{pubkey, isSigner, isWritable}], data}`
  with base58 keys; `decodeBounty`, `decodeConfig`, `decodeTreasury`, `decodeIx`, `decodeTreasuryIx`;
  `commitment`, `submitIndices`, `vaultAuthOf`, `split`. If the real module differs, server/, the page and the
  watchdog need adjusting where they call it. Release and Refund follow §2.4's account lists; §6.7's default
  "the $LEAN vault is closed at payout" may add an account there.

## Deployment note

* The server imports `../web/src/market.js` and `../web/src/pkg.js`, so it must be deployed from the repository root
  (or with web/src copied next to it), not with `railway up` from `server/` alone as Lean AMM's backend is.
