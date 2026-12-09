# Farm Safety Standard v1

Five statements about a staking program ("farm") on Solana, written in Lean, that a proof can be checked against.
They are meant to be read with this threat model: **the project claiming them is a hostile, well-funded attacker,
and the claim is to be verified, not believed.**

The files (pin them by hash; a claim is a theorem whose statement is `FarmSafety.Pn <program> <adapter>`):

| file | what it holds |
|---|---|
| `FarmSafety/Chain.lean` | the model: accounts, SPL Token accounts read from their bytes, what one invocation of a program is (`Step`), what everything else may do (`Env`), the chains that can come about (`Reach`), and that a build proven to refine its source takes only its source's steps |
| `FarmSafety/Standard.lean` | the adapter and the five slots `P1` … `P5` |
| `FarmSafety.lean` | imports the two |

They depend on [lean-solana-kit](https://github.com/MidTermDev/lean-solana-kit) v0.2.0 (`Kit`, and `Spec` for the
sBPF semantics) and on Lean 4.36.

## What a slot is about

`Pn sem A`, where `sem` is the program and `A` an adapter.

**The program is the whole program.** `sem` is `ofBuild b` for a build's instruction words `b`, or `ofSource e` for
a Lean entrypoint `e`. A step of the program (`Step`) is ANY successful invocation: any instruction data, any list
of accounts, any signers, at any clock slot. No slot quantifies over "the program's instructions" as its author
lists them, so an instruction nobody mentioned, or an input that behaves differently, is inside every slot.

**The chain is real bytes.** An account is its owner, its length and its data bytes. A token balance is bytes 64
to 72 of an account owned by the SPL Token program, 165 bytes long, initialized. A token account the program
*holds* (`Held`) is one whose token owner (bytes 32 to 64) is an address derived from the program's id, with no
delegate and no close authority: only the program can sign for it.

**The adapter is small.** It says which accounts are the program's records and where they keep what the slots read:

* a farm: an account owned by the program, of a given length, whose first 8 bytes are a given tag; the offsets of
  the addresses of its stake vault and its reward vault; the byte ranges of its parameters;
* a position: likewise owned, sized and tagged; the offsets of its farm's address, its owner's address and its
  staked amount (a u64);
* three numbers computed from those bytes: what a position is `owed` in rewards at a slot (from its farm's record
  and its own), what a farm was `funded` with, what it has `paid`;
* the exit instruction: its data, the order of its accounts, and the byte ranges of the reward state it must not
  depend on.

## The slots

**P1, no admin path.** In every step, whoever signs: every farm stays a farm with the same vaults, the same funded
amount and the same parameter bytes; and every position whose owner did not sign stays a position of the same farm
and the same owner, with the same stake, owed no less at that slot than before. So no key can change a farm's terms
or lower what somebody else holds.

**P2, custody.** In every step: (i) every token account the program holds stays one it holds, of the same mint;
(ii) whatever leaves a token account the program holds leaves against the claim of a position whose owner signed:
that position's claim on that very account goes down by at least as much; (iii) whatever the step takes from any
other token account arrives, all of it, in a token account the program holds, and is either added to the stake of a
position of the signer whose farm's stake vault that account is, or is the funded amount of a farm that this step
opens, in its reward vault. (i) and (ii) are about EVERY token account the program holds, named by the adapter or
not.

**P3, solvency.** On every chain that can come about, for every token account, every slot and every list of
distinct positions: what those positions claim of that account (their stakes if it is their farm's stake vault, the
rewards owed at that slot if it is their farm's reward vault) is together at most its balance.

**P4, exit.** Take any chain that can come about and replace the reward state of every farm and position by
anything at all. An exit of a position, signed by its owner, to a token account that can receive the stake,
succeeds; afterwards the position's stake is 0 and the token account holds the whole stake more. So no reward
state, reachable or not, can stop principal from coming back. This slot assumes more than the others (below).

**P5, rewards bounded by what was funded.** On every chain that can come about, for every farm and slot and every
list of its positions: what the farm has paid plus what those positions are owed is at most what it was funded
with. The funding is real: the step that makes an account a farm leaves its reward vault, held by the program, up
by exactly the funded amount. The count is honest: `paid` never goes down, and whatever leaves a token account the
program holds is either a position's stake (which goes down by exactly that) leaving its farm's stake vault, or a
payment that some farm's `paid` goes up by exactly.

## What is assumed

Everything below is a hypothesis of the model (`Machine`, `Env`, `ofBuild`), not something proven about Solana.

* **The runtime's input** (`InputLaidOut`, and `Machine.distinct`): accounts are serialized as Agave serializes
  them, a repeated account as a repeat. The stack is where the loader puts it.
* **SPL Token's `TransferChecked`** (`TransferCheckedSpec`): when a `TransferChecked` call of the SPL Token
  program succeeds, it made its checks (mint, owner, decimals, balances) and moved exactly the amount between the
  two balances. **Nothing is assumed of any other call**: a program that calls anything else with accounts that
  matter cannot prove the slots.
* **Where that is narrower than the real token program, a claim must be read with care.** SPL Token also
  (a) accepts a transfer signed by the source's *delegate*, (b) accepts a transfer from an account to itself and
  moves nothing, (c) moves lamports for wrapped SOL. A run that makes such a call is not a step of the model, so
  the slots say nothing about it. A hostile program could aim at exactly these: pull from the accounts of users
  who approved one of its addresses as delegate, or credit a deposit for a transfer from an account to itself.
  A reviewer of a claim should therefore check, in the source, that every transfer the program makes is either
  from an account whose owner signed the transaction or from an account it holds, that it refuses repeated
  accounts, and that it never asks users for a delegation. (The reference farm: every transfer is from the
  signer's account on the signer's authority, or from a vault on the farm's own authority; an instruction with a
  repeated account is refused; no delegation is used.)
* **Signatures** (`AgaveSigners`, `Machine.keysHeld`): a call succeeds only if every account it asks to sign
  signed the invocation or is derived from the seeds passed. And no signer of an invocation is an address derived
  from the program: no key pair signs for one, and only the program itself could pass one on, by calling itself
  with seeds (a program that does that is outside the model).
* **Everything else on the chain** (`Env`): an account the program owns keeps its bytes; an account that becomes
  the program's is all zero; a token account the program holds keeps its mint and its owner field, stays without
  delegate and close authority, and does not lose tokens. The first two are the runtime's rules; the third is SPL
  Token's, given that only the program can sign for the token owner.
* **The start** (`Reach.init`): before the program's first step, every account it owns is all zero.
* **For a build** (`ofBuild`): the kit's sBPF semantics (tested against Agave, not proven equal to it), with no
  compute meter and no memory faults, and a call handler that answers from what a call contains
  (`CpiSeesContents`, the kit's assumption relating a build to its source). `P1.of_build` … `P5.of_build` carry a
  slot from a source to a build the kit proves to refine it, provided the source never fails with code 0.
* **For P4 only** (`TransferCheckedLive`): the token program does not refuse a transfer that meets its checks
  (accounts initialized, not frozen, not native, of one mint; enough balance; the authority signing or derived).
  And P4 asks that a run exists, which the kit's refinement does not give for a build: P4 is proven of sources
  only. On a real chain an exit can still fail for reasons the model does not have: the compute budget, a frozen
  token account, a transaction that is malformed.

## What the slots do not say

* Nothing about **price**: what the staked token or the reward token is worth.
* Nothing about **the tokens themselves**: a mint authority can inflate a token, a freeze authority can freeze a
  vault or a user's account (then an exit fails: P4 asks for an unfrozen vault). The slots are about SPL Token
  accounts only: Token-2022 accounts and lamports (SOL held by the program's accounts) are not covered at all.
* Nothing about **other programs** the program calls, beyond SPL Token's `TransferChecked`.
* Nothing about **upgrades**: a slot is about one build. Whether the deployed program is that build and can
  never change is checked on chain, not here.
* **No liveness but exit's**: P1 to P3 and P5 say what cannot happen. That a stake or a claim succeeds is not a
  slot. Rewards can be lost to nobody (left in the vault) without breaking any slot.
* Nothing at the level of **bytecode for P4**, and nothing about compute limits or memory faults anywhere.

## What a hostile adapter could still hide, and how to read one

The proofs are checked by Lean; the adapter is read by a person. It is a dozen numbers and three functions. Check:

1. **The records are the program's real records.** The tags, lengths and offsets must be those the program's
   positions and farms actually use. An adapter that names a record type nobody uses makes P1, P3 and P5 say
   nothing (no account is ever a "position"). What limits this: P2 (iii) says every token the program takes from
   anyone is credited to a position *as the adapter defines it* (or funds a farm as it defines it), so a program
   that takes deposits cannot be given an adapter whose positions do not record them. A program that holds user
   funds some other way (SOL, Token-2022, an account it does not sign for) is outside every slot: check that it
   does not.
2. **`owed` is what a claim pays.** P2 (ii) forces `owed` to be at least what is paid out against it, and P3 and
   P5 are harder to prove the larger it is, so an adapter gains nothing by overstating. It can understate: a
   program may promise more in its documentation than `owed` says. Read `owed` against what the protocol
   advertises.
3. **`funded` and `paid` are read from the bytes they should be.** P5 ties `funded` to a real deposit and `paid`
   to real payments; check they are not constants.
4. **The parameter ranges cover what users rely on.** P1 freezes the vault addresses and `funded` whatever the
   adapter says, and the listed ranges besides: a rate or an end date outside the ranges is not frozen by P1.
5. **The exit is the instruction users would send**, with accounts they can supply, and the reward ranges cover
   the whole reward state: a narrow range makes P4 weaker (it then only says an exit works when those other bytes
   are as on a reachable chain).

**Known gap of v1: how rewards are shared is not fixed.** The slots bound rewards (P3, P5) and protect what a
position is already owed (P1), but they do not say that rewards accrue in proportion to stake. A hostile farm
could direct rewards not yet accrued to positions of its choosing, within the funded budget, and still meet P1 to
P5. Principal, and rewards already owed, are covered; the fairness of future rewards is not. Read the program's
accrual, or wait for a later version of the standard.

What no adapter can hide: a second vault. P2 (i) and (ii) quantify over every token account whose token owner is
derived from the program, so an account the adapter never names is still one from which nothing leaves except
against a signer's recorded claim.
