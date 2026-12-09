# Lean Farms: the reference farm

A staking farm for Solana written in Lean, with no owner and nothing to administer, and proofs of what it can and
cannot do. It is meant as the first entry of the Lean Farms directory: a protocol that is only code.

* `LeanFarms/Program.lean`: the program (about 300 lines). It compiles to sBPF with
  [lean-svm](https://github.com/aeyakovenko/lean-svm) through [lean-solana-kit](https://github.com/MidTermDev/lean-solana-kit).
* `standard/`: the Farm Safety Standard v1.3, seven statements (P1 to P7) any farm can be checked against, and
  `standard/README.md`, which says what they mean, what they assume and what they do not cover.
* `LeanFarms/*.lean`: the proofs that this farm's source meets all seven.
* `tests/`: the program run in LiteSVM against the real SPL Token, Token-2022 and associated-token programs, with
  the mainnet mint accounts of the two tokens it is meant for (`tests/fixtures/`).

## The farm

Anyone opens a farm for a token as stake and a token as reward (each of SPL Token or of Token-2022, see
"Tokens" below) by depositing the whole reward budget:
a rate per slot between a start slot and an end slot. From then on nothing about the farm can change. There is no
owner, no pause, no fee, no parameter to set, and no instruction for anyone but stakers.

A farm has two token accounts, a stake vault and a reward vault, both owned by an address derived from the farm
that only the program can sign for. Stakers keep a position each.

| instruction | data | what it does |
|---|---|---|
| Open | `0`, bump, rate, start, end | makes an account a farm, checks its two vaults, takes the budget `rate * (end - start)` from the funder into the reward vault |
| Stake | `1`, amount | brings the schedule up to now, settles the position's rewards, takes `amount` from the user into the stake vault |
| Claim | `2` | brings the schedule up to now and pays the position what it is owed from the reward vault |
| Exit | `3` | returns the position's whole stake from the stake vault |

Every instruction takes eight accounts; `LeanFarms/Program.lean` lists them and the two record layouts.

Things worth knowing before using it:

* **Exit does no reward arithmetic.** It checks the accounts, subtracts the stake from the farm's total and
  transfers it. Rewards not claimed before are forfeited, so send a Claim and an Exit in one transaction to take
  both. There is no partial withdrawal: Exit, then Stake what should stay.
* **Wrapped SOL vaults are refused.**
* **Rewards released while nobody is staked belong to nobody.** They stay in the reward vault for ever, as does
  anything sent to a vault from outside and what rounding leaves. Every rounding is in the vault's favour.
* **The budget fixes the precision.** The reward-per-staked-unit accumulator is a 64-bit fixed-point number whose
  scale is the largest with `budget * scale < 2^64`. No reward computation of a farm can then overflow. Rewards
  are handed out in steps of `total staked / scale` units, a fraction `total staked / 2^64` of the budget each;
  what one step cannot hand out is carried to the next.
* **A position is an account its staker creates** (96 bytes, owned by the program) and signs for when first used;
  a farm likewise (152 bytes). Their rent is not returned: there is no instruction to close them.
* **The token's own powers remain.** A mint authority can inflate a token and a freeze authority can freeze a
  vault. The farm cannot rule that out; look at the mints.

## Tokens

Each of a farm's two tokens is a token of SPL Token or of Token-2022; a farm may stake one kind and pay the other.

* **Mints.** A Token-2022 mint is accepted only if every extension it carries is one of six that have no part in a
  transfer: metadata pointer (18), token metadata (19), group pointer (20), token group (21), group member pointer
  (22), token group member (23). A mint with anything else is refused with error 7: transfer fee, transfer hook,
  permanent delegate, non-transferable, confidential transfers, default account state, pausable, interest-bearing
  and scaled amounts, mint close authority, permissioned burn, or an extension number not yet assigned.
* **Where it is checked.** In every instruction, on the mint account of the transfer that instruction makes: Open
  reads the reward mint, Stake and Exit the stake mint, Claim the reward mint. The token program refuses a mint
  account that is not the mint of the two token accounts, so no token moves whose mint the farm has not just read.
  Nothing is remembered of the check, so there is nothing to forge. (A farm can be opened on a stake vault of a
  mint that is refused: nobody can then stake in it, and nothing is at risk but its opener's budget.)
* **It cannot turn against stakers.** The six allowed extensions are also all that Token-2022 lets a mint
  authority add after a mint is made, and a mint without the close-authority extension can never be closed and
  made again. So a mint that was accepted once is accepted for ever: an Exit cannot come to be refused for its mint.
* **Vaults.** A token account of either program, 165 bytes, or 170 with the immutable-owner extension alone (what
  an associated token account of Token-2022 is), whose token owner is the farm's authority, initialized, not
  frozen, not native, with no delegate and no close authority. Only its token owner can add an extension to a
  token account, set a delegate or close it, and the authority signs nothing but this program's transfers.
* **Users' accounts.** Any token account (at least 165 bytes: none of the program's own records). An extension that
  makes the token program refuse a transfer blocks that user's instruction and nothing else: an Exit to an account
  that requires memos fails, and the same position exits to another account; a Stake from an account with a CPI
  guard fails.
* The token program passed must be the one the accounts belong to; with the other one the token program itself
  refuses and nothing moves.

Errors: 1 wrong vault, 2 wrong farm, 3 wrong owner, 4 bad schedule, 5 bad vault, 6 the authority signed, 7 a mint
with an extension that is not allowed; the rest are Solana's (`IncorrectProgramId` for a token program that is
neither, `InvalidAccountData` for a user's token account shorter than 165 bytes, and so on).

## Build and test

Needs [elan](https://github.com/leanprover/elan) (Lean 4.36), and Rust for the tests.

```
make          # build/lean_farms.so
make test     # every instruction and refusal, and a random run checked against a model after each step
make proofs   # check the standard and the farm's theorems; print the axioms each rests on
make prove    # the bytecode step (PROVING.md): at present of the build before Token-2022, to be redone
```

On a shared machine every Lean build runs through `scripts/run.sh`: niced, four threads, a hard memory cap.

## What is proven

Of the **source** (`LeanFarms.entrypoint`), by Lean's kernel, on Lean's three standard axioms:

| theorem | file | statement |
|---|---|---|
| `open_ok`, `stake_ok`, `claim_ok`, `exit_ok`, `entrypoint_ok` | `Source`, `Open`, `Entry` | what each successful instruction checked, stored and moved, byte for byte, for all parsed accounts; every successful run is exactly one of the four |
| `lift` | `Model` | every step of the program on the chain, with any input and any signers, is an Open, a Stake, a Claim or an Exit |
| `inv_reach` | `Steps` | the invariant holds of every chain that can come about |
| `p1` | `Safety` | `FarmSafety.P1`: no step changes a farm's terms or lowers what a non-signer holds or is owed |
| `p2` | `Safety` | `FarmSafety.P2`: tokens leave a token account the program holds only against the signer's own position; what the program takes is credited |
| `p3` | `Safety` | `FarmSafety.P3`: every token account holds at least what positions claim of it, stakes and rewards |
| `p5` | `Safety` | `FarmSafety.P5`: a farm never pays or owes more than it was funded with, and the funding is a real deposit |
| `p4` | `Exit` | `FarmSafety.P4`: an Exit signed by the position's owner succeeds and returns the whole stake, whatever the reward state holds |
| `p6` | `Safety` | `FarmSafety.P6`: no step changes any account's lamports, owner or data length: the farm moves tokens (SPL Token, and Token-2022 mints on the allow-list) and nothing else |
| `p7` | `Safety` | `FarmSafety.P7`: a position is owed its settled rewards plus its stake times the rise of the farm's one per-unit figure, rounded down; no step rewrites a position's record in its favour |

`standard/README.md` lists what these assume: the model of the runtime's input, SPL Token's `TransferChecked` as
the kit specifies it, the same of Token-2022 for mints on the standard's allow-list (an assumption about
Token-2022 argued from its source, not proven), the signer rule, what other programs can do to the program's
accounts, and for P4 that a token program does not refuse a valid transfer.

`LeanFarms/Sanity.lean` evaluates the allow-list on real bytes: the mainnet mint account of $LEAN is allowed
(`lean_mint_allowed`) and the program's own check accepts it (`lean_mint_checked`); a mint with a transfer fee is
not allowed (`fee_mint_refused`).

## What is not proven

* **The compiled program.** The slots are proven of the Lean source only; no slot is proven of
  `build/lean_farms.so`, and nothing at all is proven of the present build: what `Proof/` and `PROVING.md` hold
  (every Exit of the build reaches an exit, and P4 of the build from an unproven refinement) was done for the build
  before Token-2022 was added and has to be done again for this one. Everything about the build is tested
  (`make test`), not proven.
* That Stake and Claim succeed when they should: Exit's success is proven for every valid Exit (`p4`, source),
  Open's for one concrete input (`LeanFarms/Witness.lean`: a kernel-checked successful Open, so the slots' premises
  can be met: a step exists and a reachable chain holds a farm; no reachable chain with a position is exhibited).
* When rewards are released is fixed by this program (a rate per slot between two slots) but by no slot of the
  standard: P7 fixes the shares, not the pace.
* Anything about the tokens' prices or their mints' authorities, compute limits, or memory faults.
