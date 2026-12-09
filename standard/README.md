# Farm Safety Standard v1.1

Seven statements about a staking program ("farm") on Solana, written in Lean, that a proof can be checked against.
They are meant to be read with this threat model: **the project claiming them is a hostile, well-funded attacker,
and the claim is to be verified, not believed.**

## What a program that has all seven is, and is not

In plain words, a program with P1 to P7 proven of its deployed, frozen bytecode:

* keeps users' stake in SPL Token accounts only it can sign for, returns it only to the staker who signs, and
  always has it (P2, P3); cannot stop a staker from taking principal back, whatever happens to rewards (P4);
* has nobody who can change a farm's terms or reduce what someone else holds or is owed (P1);
* never owes or pays more reward than was really deposited for it (P5), and credits rewards through one figure
  per farm, in proportion to stake (P7);
* moves nothing else: no SOL, no Token-2022 token, nothing through any other program (P6).

It is **not** a statement that farming there is safe. It says nothing about:

* **price**: what the staked or the reward token is worth;
* **the tokens**: a mint authority can inflate a token, a freeze authority can freeze a vault or your account
  (then even an exit fails);
* **anything that is not an SPL Token account**: the slots are about "SPL Token custody only". A program that
  has P6 holds nothing else, so nothing else is at stake; a program without P6 may hold SOL or Token-2022 tokens
  that no slot protects;
* **the chain and the model**: the proofs are about a model of Solana's runtime and of the SPL Token program
  (below, "What is assumed"), with no compute limits and no memory faults;
* **whether rewards come at a fair pace**: P7 fixes how they are shared, not when they are released.

And today P4 is proven of sources only, never of bytecode: there is no `P4.of_build` (below).

## The files

Pin them by hash; a claim is a theorem whose statement is `FarmSafety.Pn <program> <adapter>`.

| file | what it holds |
|---|---|
| `FarmSafety/Chain.lean` | the model: accounts (owner, lamports, length, data), SPL Token accounts read from their bytes, what one invocation of a program is (`Step`), what everything else may do (`Env`), the chains that can come about (`Reach`), and that a build proven to refine its source takes only its source's steps |
| `FarmSafety/Standard.lean` | the adapter and the seven slots `P1` … `P7` |
| `FarmSafety.lean` | imports the two |

They depend on [lean-solana-kit](https://github.com/MidTermDev/lean-solana-kit) v0.2.0 (`Kit`, and `Spec` for the
sBPF semantics) and on Lean 4.36.

## What a slot is about

`Pn sem A`, where `sem` is the program and `A` an adapter.

**The program is the whole program.** `sem` is `ofBuild b` for a build's instruction words `b`, or `ofSource e` for
a Lean entrypoint `e`. A step of the program (`Step`) is ANY successful invocation: any instruction data, any list
of accounts, any signers, at any clock slot. No slot quantifies over "the program's instructions" as its author
lists them, so an instruction nobody mentioned, or an input that behaves differently, is inside every slot.

**The chain is real bytes.** An account is its owner, its lamports, its length and its data bytes. A token balance
is bytes 64 to 72 of an account owned by the SPL Token program, 165 bytes long, initialized. A token account the
program *holds* (`Held`) is one whose token owner (bytes 32 to 64) is an address derived from the program's id:
only the program can sign for it. It is *sealed* (`Sealed`) if it also has no delegate and no close authority:
then nobody else can take from it, close it or give it away.

**The adapter is small.** It says which accounts are the program's records and where they keep what the slots read:

* a farm: an account owned by the program, of a given length, whose first 8 bytes are a given tag; the offsets of
  the addresses of its stake vault and its reward vault; the byte ranges of its parameters;
* a position: likewise owned, sized and tagged; the offsets of its farm's address, its owner's address and its
  staked amount (a u64);
* numbers computed from those bytes: what a position is `owed` in rewards at a slot (from its farm's record and
  its own), what a farm was `funded` with, what it has `paid`; and how `owed` is made up: a position's `settled`
  rewards and `mark`, a farm's reward `perUnit` at a slot and its `scale`;
* the exit instruction: its data, the order of its accounts, and the byte ranges of the reward state it must not
  depend on.

## The slots

**P1, no admin path.** In every step, whoever signs: every farm stays a farm with the same vaults, the same funded
amount and the same parameter bytes; and every position whose owner did not sign stays a position of the same farm
and the same owner, with the same stake, owed no less at that slot than before.

**P2, custody.** In every step: (i) every token account the program holds stays one it holds, of the same mint, and
a sealed one stays sealed; (ii) whatever leaves a token account the program holds leaves against the claim of a
position whose owner signed: that position's claim on that very account goes down by at least as much; (iii)
whatever the step takes from any other token account arrives, all of it, in a sealed token account the program
holds, and is either added to the stake of a position of the signer whose farm's stake vault that account is, or is
the funded amount of a farm that this step opens, in its reward vault. (i) and (ii) are about EVERY SPL token
account whose token owner is derived from the program, named by the adapter or not, with or without a delegate.

**P3, solvency.** On every chain that can come about, for every token account, every slot and every list of
distinct positions: what those positions claim of that account (their stakes if it is their farm's stake vault, the
rewards owed at that slot if it is their farm's reward vault) is together at most its balance.

**P4, exit.** Take any chain that can come about and replace the reward state of every farm and position by
anything at all. An exit of a position, signed by its owner, to a token account that can receive the stake,
succeeds; afterwards the position's stake is 0 and the token account holds the whole stake more. This slot assumes
more than the others, and is proven of sources only (below).

**P5, rewards bounded by what was funded.** On every chain that can come about, for every farm and slot and every
list of its positions: what the farm has paid plus what those positions are owed is at most what it was funded
with. The funding is real: the step that makes an account a farm leaves its reward vault, a sealed token account
the program holds, up by exactly the funded amount. The count is honest: `paid` never goes down, and whatever
leaves a token account the program holds is either a position's stake (which goes down by exactly that) leaving its
farm's stake vault, or a payment that some farm's `paid` goes up by exactly.

**P6, nothing else is moved.** In every step, on any input: no account's lamports change, no account's owner
changes, no account's data length changes. The model assumes nothing of a call to any program but SPL Token's
`TransferChecked` (not the System program, not Token-2022, not any other SPL Token instruction): such a call
could change the lamports of every account it is given writable. So a program that makes one with a writable
account cannot prove P6, and a program that has P6 moves value in one way only, `TransferChecked` between SPL
Token accounts. It can hold no SOL that it could ever move, and nothing in Token-2022.

**P7, rewards per staked unit.** (i) What a position is owed is its settled rewards plus its stake times the rise,
since its mark, of ONE figure of its farm (the reward per staked unit at that slot), over the farm's scale, rounded
down: every position of a farm is measured against the same figure, each rounded in the vault's favour. (ii) In
every step, a position that was there before either keeps its farm, its stake, its mark and its settled rewards,
or is owed at that slot no more than before: no step rewrites a position's record in its favour. (iii) A position a
step brings into being is owed nothing at that slot. With P1 (no record is rewritten against its owner) and P3 (no
stake without tokens behind it), rewards reach a position in one way: through the farm's one figure, in proportion
to stake.

## What is assumed

Everything below is a hypothesis of the model (`Machine`, `Env`, `ofBuild`), not something proven about Solana.

* **The runtime's input** (`InputLaidOut`, `Machine.distinct`): accounts are serialized as Agave serializes them, a
  repeated account as a repeat. The stack is where the loader puts it.
* **SPL Token's `TransferChecked`** (`TransferCheckedSpec`): when a `TransferChecked` call of the SPL Token program
  succeeds, it made its checks (mint, owner, decimals, balances) and moved exactly the amount between the two
  balances, changing nothing else. **Nothing is assumed of any other call.**
* **Where that is narrower than the real token program, a claim must be read with care.** SPL Token also (a)
  accepts a transfer signed by the source's *delegate*, (b) accepts a transfer from an account to itself and moves
  nothing, (c) moves lamports for wrapped SOL. A run that makes such a call is not a step of the model, so the
  slots say nothing about it. A hostile program could aim at exactly these: pull from the accounts of users who
  approved one of its addresses as delegate, or credit a deposit for a transfer from an account to itself. A
  reviewer of a claim should check, in the source, that every transfer the program makes is from an account whose
  owner signed the transaction or from an account it holds, that it refuses repeated accounts, and that it never
  asks users for a delegation. (The reference farm: every transfer is from the signer's account on the signer's
  authority, or from a vault on the farm's own authority; an instruction with a repeated account is refused; no
  delegation is used; wrapped SOL vaults are refused.)
* **Signatures** (`AgaveSigners`, `Machine.keysHeld`): a call succeeds only if every account it asks to sign signed
  the invocation or is derived from the seeds passed. And no signer of an invocation is an address derived from
  the program (only the program itself could pass one on, by calling itself with seeds; a program that does that
  is outside the model).
* **Everything else on the chain** (`Env`): an account the program owns keeps its bytes; an account that becomes
  the program's is all zero; a *sealed* token account the program holds keeps its mint and its owner field, stays
  sealed, and does not lose tokens. Lamports may change freely (anyone can send lamports to any account). A held
  account that is not sealed is not protected here: its delegate could empty it. P2 (i) says no step unseals one;
  a farm's own vaults are shown sealed by P5's funding clause and by the claimant's invariant.
* **The start** (`Reach.init`): before the program's first step, every account it owns is all zero.
* **For a build** (`ofBuild`): the kit's sBPF semantics (tested against Agave, not proven equal to it), with no
  compute meter and no memory faults, and a call handler that answers from what a call contains
  (`CpiSeesContents`). `P1.of_build`, `P2.of_build`, `P3.of_build`, `P5.of_build`, `P6.of_build` and `P7.of_build`
  carry a slot from a source to a build the kit proves to refine it, provided the source never fails with code 0.
  **There is no `P4.of_build`**: P4 asks that a run exists, and a refinement that speaks only of runs that finish
  cannot give that.
* **For P4 only** (`TransferCheckedLive`): the token program does not refuse a transfer that meets its checks
  (accounts initialized, not frozen, not native, of one mint; enough balance; the authority signing or derived).
  On a real chain an exit can still fail for reasons the model does not have: the compute budget, a frozen token
  account, a malformed transaction.

## What the slots do not say

* Nothing about **price**, or about **the tokens themselves** (mint and freeze authorities).
* Nothing about value a program without P6 keeps outside SPL Token accounts. With P6 there is none it can move.
* Nothing about **upgrades**: a slot is about one build. Whether the deployed program is that build and can never
  change is checked on chain, not here.
* **No liveness but exit's**: P1 to P3 and P5 to P7 say what cannot happen. That a stake or a claim succeeds is not
  a slot. Rewards can be lost to nobody (left in the vault) without breaking any slot.
* Nothing at the level of **bytecode for P4**, and nothing about compute limits or memory faults anywhere.
* **The pace of rewards.** P5 bounds the total and P7 fixes the shares, but when the farm's per-unit figure rises
  is not fixed. A hostile farm whose figure rises only when an insider triggers it could favour whoever is staked
  at those moments (for instance the insider, staked for an instant). What would close it is a slot that fixes
  the figure as a function of the record and the clock alone (a rate, a start, an end, the staked total) and
  says that steps change it only by bringing it up to the clock: that prescribes one accrual rule to every farm,
  and is left for a later version.

## What a hostile adapter could still hide, and how to read one

The proofs are checked by Lean; the adapter is read by a person. It is two dozen numbers and seven functions.
Check:

1. **The records are the program's real records.** The tags, lengths and offsets must be those the program's
   positions and farms actually use. An adapter that names a record type nobody uses makes P1, P3, P5 and P7 say
   nothing (no account is ever a "position"). What limits this: P2 (iii) says every SPL token the program takes
   from anyone is credited to a position *as the adapter defines it* (or funds a farm as it defines it), and P6
   says the program takes nothing else. So a program that takes deposits of any kind cannot be given an adapter
   whose positions do not record them.
2. **`owed` is what a claim pays.** P2 (ii) forces `owed` to be at least what is paid out against it, and P3 and
   P5 are harder to prove the larger it is, so an adapter gains nothing by overstating. It can understate: a
   program may promise more in its documentation than `owed` says. Read `owed` against what the protocol
   advertises. P7 (i) shows how it is made up.
3. **`funded` and `paid` are read from the bytes they should be.** P5 ties `funded` to a real deposit and `paid`
   to real payments; check they are not constants.
4. **The parameter ranges cover what users rely on.** P1 freezes the vault addresses and `funded` whatever the
   adapter says, and the listed ranges besides: a rate or an end date outside the ranges is not frozen by P1.
5. **The exit is the instruction users would send**, with accounts they can supply, and the reward ranges cover
   the whole reward state: a narrow range makes P4 weaker.

What no adapter can hide: a second vault. P2 (i) and (ii) quantify over every SPL token account whose token owner
is derived from the program, sealed or not, so from an account the adapter never names nothing leaves in a step
except against a signer's recorded claim; and by P6 there is no other kind of account the program can move value
out of.

## Changes from v1

* `Account` has lamports; a `Step` ties them to the machine before and after (`Lamports`).
* `Held` no longer asks for no delegate and no close authority (that is `Sealed`); P2 (i), (ii) and P5's outflow
  clause now cover every held account; P2 (iii) and P5's funding clause promise a sealed one; `Env.held` is about
  sealed accounts.
* New slots `P6` and `P7`, with `P6.of_build` and `P7.of_build`; the adapter has four new fields (`settled`,
  `mark`, `perUnit`, `scale`).
