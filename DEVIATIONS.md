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
