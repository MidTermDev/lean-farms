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
