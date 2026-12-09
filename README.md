# Lean Farms: the reference farm

A staking farm for Solana written in Lean, with no owner and nothing to administer, and proofs of what it can and
cannot do. It is meant as the first entry of the Lean Farms directory: a protocol that is only code.

* `LeanFarms/Program.lean`: the program (about 300 lines). It compiles to sBPF with
  [lean-svm](https://github.com/aeyakovenko/lean-svm) through [lean-solana-kit](https://github.com/MidTermDev/lean-solana-kit).
* `standard/`: the Farm Safety Standard v1.2, seven statements (P1 to P7) any farm can be checked against, and
  `standard/README.md`, which says what they mean, what they assume and what they do not cover.
* `LeanFarms/*.lean`: the proofs that this farm's source meets all seven.
* `tests/`: the program run in LiteSVM against the real SPL Token program.

## The farm

Anyone opens a farm for any SPL Token as stake and any SPL Token as reward by depositing the whole reward budget:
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
* **SPL Token only.** Token-2022 mints and accounts are refused; so are wrapped SOL vaults.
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

## Build and test

Needs [elan](https://github.com/leanprover/elan) (Lean 4.36), and Rust for the tests.

```
make          # build/lean_farms.so
make test     # every instruction and refusal, and a random run checked against a model after each step
make proofs   # check the standard and the farm's theorems; print the axioms each rests on
make prove    # what is proven of the compiled program (PROVING.md): today one theorem about every Exit, no slot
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
| `p6` | `Safety` | `FarmSafety.P6`: no step changes any account's lamports, owner or data length: the farm moves SPL tokens and nothing else |
| `p7` | `Safety` | `FarmSafety.P7`: a position is owed its settled rewards plus its stake times the rise of the farm's one per-unit figure, rounded down; no step rewrites a position's record in its favour |

`standard/README.md` lists what these assume: the model of the runtime's input, SPL Token's `TransferChecked` as
the kit specifies it, the signer rule, what other programs can do to the program's accounts, and for P4 that the
token program does not refuse a valid transfer.

## What is not proven

* **The compiled program.** The slots are proven of the Lean source only; no slot is proven of
  `build/lean_farms.so`. What is proven of the build (`make prove`, `PROVING.md`): on every laid-out input whose
  instruction data begins with 3, its run reaches an exit, whatever the token program answers (`exit_exits`); and
  P4 of the build follows from that and one statement that is not proven, that the build refines its source on Exit
  inputs (`lean_farms_p4_of_exit_refines`; 30 of an Exit's 32 exits check, the two through the token call do not
  within 40 GB). Open, Stake and Claim are not related to the build at all, so P1, P2, P3, P5, P6 and P7 of the
  build are open. Everything else about the build is tested (`make test`), not proven.
* That Stake and Claim succeed when they should: Exit's success is proven for every valid Exit (`p4`, source),
  Open's for one concrete input (`LeanFarms/Witness.lean`: a kernel-checked successful Open, so the slots' premises
  can be met: a step exists and a reachable chain holds a farm; no reachable chain with a position is exhibited).
* When rewards are released is fixed by this program (a rate per slot between two slots) but by no slot of the
  standard: P7 fixes the shares, not the pace.
* Anything about the tokens' prices or their mints' authorities, compute limits, or memory faults.
