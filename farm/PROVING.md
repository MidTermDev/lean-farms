# The compiled program: what is proven of it, and what is not

**This file is about the build before Token-2022 was added**, sha256
`47271d70694f10cd45aadad0b8fdd8e07c9d6c1f57d62c09efd74db59fada996` (16,568 bytes, 2,029 instructions). The program
has since changed (every instruction checks the token program and the mint's extensions; a vault may be a
Token-2022 account): the present `build/lean_farms.so` is another file, `Proof/Built/` does not describe it
(`make check-built` fails), and `Proof/Farm/` does not build against the present source and standard (v1.3).
**Nothing below is proven of the present build.** What follows records what was done and how, for doing it again.

The theorems in `LeanFarms/` are about the Lean source.

## Summary

**No slot of the standard is proven of the build.** What is proven at bytecode level is one theorem about every
Exit, and the pieces around it:

| | statement | status |
|---|---|---|
| `Spec.Farm.exit_exits` | on every input laid out as the runtime lays it out whose instruction data begins with 3, the build's run reaches an `exit` instruction with an empty call stack (no fault, no endless loop), whatever the token program answers | **proven** (kernel, standard axioms) |
| `Spec.Farm.lean_farms_p4_of_exit_refines` | P4 of the build's runs over the chains the *source* reaches (`FarmSafety.P4Build`; not the slot) **if** the build refines its source on Exit inputs | proven as an implication; **its hypothesis is not proven** |
| `Spec.Farm.lean_farms_p4_of_refines` | slot P4 of the build (the standard's `P4 (ofBuild lean_farms)`, v1.2, over the chains the build reaches) **if** the whole build refines its source | proven as an implication (the standard's `P4.of_build` with `exit_exits`); **its hypothesis is not proven** |
| the build refines its source on Exit inputs (`attempts/Exit.lean`) | the kit's `RefinesOn`, for inputs whose tag is not 0, 1 or 2 | **not proven**: the tactic closes 30 of 32 exits (kernel not run on them), the two through the token call it does not within 40 GB |
| the build refines its source on Open, Stake, Claim inputs | | **not attempted** |
| P1, P2, P3, P5, P6, P7 of the build | `FarmSafety.Pn.of_build` | **not proven** (need the whole refinement) |
| `LeanFarms.entrypoint_nz` | the source never fails with code 0 (the side condition of every `Pn.of_build`) | **proven** (source level) |
| `LeanFarms.Witness.step`, `.reach`, `.farm` | a concrete successful Open on a concrete machine whose token program model meets `TransferCheckedSpec`, `AgaveSigners` and `TransferCheckedLive` together; a reachable chain that holds a farm | **proven** (source level) |

At source level P1 to P7 stay as they were (`LeanFarms.p1` … `p7`). The build is tested in LiteSVM (`make test`).

## Reproduce

    make check-built    # the Lean definitions of the build are the file's (below); about 6 minutes the first time
    make prove          # builds Proof.Farm.Slots and prints what each theorem rests on
    make proofs         # the source-level theorems, with the witness (4 minutes, 4.5 GB) and entrypoint_nz

Costs measured on this machine (4 threads, niced): the build's definitions `Proof.Built.lean_farms_insns` 340 s and
5.3 GB; `Proof.Farm.ExitTerm` (`exit_exits`) 50 s; the rest seconds. Nothing in `make prove` needs more than
6 GB. Every Lean run goes through `scripts/run.sh` (a systemd scope with a hard memory cap, default 24 GB).

## The build as Lean definitions (`Proof/Built/`, `scripts/built-gen.mjs`)

The kit's `spec-gen` writes the instruction words, a second table of the decoded instructions, a theorem that the
whole decoding of the first is the second, and one lemma per instruction over the second table. For 2,029
instructions Lean needs more than 40 GB for that (the previous attempt was stopped at 41.7 GB before any proof
began). `scripts/built-gen.mjs` writes what lean-amm uses for its 2,759 instructions instead: the words
(`Spec.Built.lean_farms`), and one lemma per instruction stated on `lean_farms.insns` and proven by having the
kernel decode that one word (`Spec.insns_getD`, `decide +kernel`). No second table, no whole-program decoding:
340 s, 5.3 GB.

**How the definitions are tied to the file.** By a test, not by a kernel theorem: `make check-built` (1) compares the
file's sha256 with `Spec.Built.lean_farms_sha256`, (2) runs the generator again and compares its output byte for
byte with `Proof/Built/`, (3) runs the kit's own reader of a program file, `Spec.ofElf`, on the file and compares
words, constants and entry with `Spec.Built.lean_farms`, and hashes the file with lean-svm's SHA-256
(`scripts/CheckBuilt.lean`, compiled evaluation). A third party re-checks it with that one command, or by reading
the 2,029 words at the file's text offset. A kernel proof of `Spec.ofElf bytes = Spec.Built.lean_farms` and of the
hash was tried (the 16,568 bytes as a literal, `decide +kernel`): Lean exceeded 16 GB in under a minute and it was
dropped.

## `exit_exits`: every Exit reaches an exit (`Proof/Farm/ExitTerm.lean`, `Term.lean`)

    theorem exit_exits (env : SvmState) (hP : InputLaidOut env) (hT : ixTag env = 3) :
        Exits is (start lean_farms env)

`ixTag env` is the byte 8 past where the account walk ends (the first byte of the instruction data); `Exits is m`
is `∃ r e, Halts is m (.exit r e)` in the kit's sBPF semantics. Assumptions: the kit's `InputLaidOut` only. Nothing
is assumed of the call handler: the run reaches an exit whatever the token program answers.

The kit steps a finished run backward in a hypothesis and so can never say that a run finishes. `Term.lean` steps
forward in the goal (`exits_iff`), with forward twins of the kit's loop lemmas (`next_fwd`, `walk_fwd` for the
account walk with any number of accounts, `keyfn_fwd`, `invoke_fwd`). Every path of an Exit is stepped.

One thing had to be found: as a single proof term, a run of about a hundred steps made Lean's kernel exceed 10 GB
(deep recursion, then the memory cap) though the tactic built it in seconds; closing the rest of each path by a
lemma of its own every 25 instructions (`as_aux_lemma`) makes the kernel check the whole theorem in under a minute.

What it does not say: that the exit code is 0, or what the memory is. For that the build has to be related to its
source on Exit inputs, failure exits included (so that the build's code is the source's, which `LeanFarms.p4` shows
is 0 on an input holding an exit call). `Proof/Farm/Forward.lean` proves that this is all that is missing
(`P4Build.of_source`), and `lean_farms_p4_of_exit_refines` instantiates it.

The standard (v1.2) states P4 so that it can hold of a build: a program is the machines its runs are claimed of
(`on`: for a build, loaded and with a handler that answers from what a call contains) and what a run does (`run`),
and P4 assumes the first and concludes the second. In v1.1 both were one conjunction, which P4 had to prove of
every machine: no build could have it. `P4Build reach p A` here is that P4 with the chains as a parameter: over the
chains the build reaches it is the slot (`P4Build.slot`), over the chains the source reaches it is what the Exit
refinement alone gives. The standard's `P4.of_build` adds the step between the two (every chain the build reaches
the source reaches, from the refinement of the whole build), and `lean_farms_p4_of_refines` instantiates it.

## The refinement on Exit inputs: where it stands (`attempts/`)

`attempts/Exit.lean` states it (`rest_refines`: every input whose tag is not 0, 1 or 2, so every Exit and every
input refused before the dispatch) and proves it up to its last line; it is kept out of the build because the last
line does not finish. `attempts/ExitLeaves.lean` is the driver used to look at single exits.

What works (`Proof/Farm/Tactic.lean`, each item a change to how the kit's `refine_auto` goes about it):

* **Terms stay small.** The kit leaves every read as it is until the exit; over a run of a few hundred instructions
  a register read back from a stack slot holds the whole memory, repeatedly (19 GB after 5 minutes, not at the
  first exit yet). `normH` resolves reads past stores after each instruction, and the cursors are placed in the
  input region (`farm_regions`) as soon as the accounts are parsed. Stepping all 32 paths of an Exit to their exits
  then takes 10 to 14 s.
* **The dispatch is cheap**, about 1 s from the entry to the four handlers. So the proof splits by instruction tag
  with a hypothesis on `ixTag`, each handler a theorem of its own, and `refinesOn_or` (as in lean-amm) joins them.
* **The key comparison is a function here**, not inline: `KeyFn.lean` runs a call of it as one step with the
  source's flag (`keyfn_call`); without it the source's `pubkeyEq` and the build's four word compares do not meet.
* **30 of the 32 exits close** with the kit's leaf (source evaluated on the build's path facts), 10 to 27 s each,
  8 minutes together: every refusal before the token call. This was measured with the kernel's check switched off
  (`attempts/ExitLeaves.lean`, the other exits closed by `sorry`): the tactic's proofs exist, Lean's kernel has not
  checked them, and as one term it would need the splitting into lemmas that `exit_exits` uses.

What does not: the two exits through the call of the token program (it answers 0, or not). The program stores into
two accounts (the farm's total, the position's amount) before the call. The kit's `cpi_far` knows only that an
account's field is far from the stack, so on the build's side each of the several hundred bytes the call's
contents are read from stops at those two stores with every stack store still beneath it, and the two sides do not
meet. `farm_gaps` and `input_far` supply what is missing (the first eight accounts are in full, so each begins at
least 10,336 bytes past the one before: reads of one account's header pass stores into another's data), and
`farm_view` uses it; with that the comparison of the two calls' contents ran out of memory at 40 GB after about
5 minutes (twice), and with the kit's own `cpi_view` it stays at 10 GB but leaves the mismatch. Not diagnosed
further. Likely ways on: read the build's call contents once, when the call is stepped, in the small context there;
or prove the transfer helper (`cpiExecTransferChecked`, instructions 364 to 444) once as a function, as
`keyfn_call` does for the key comparison.

## Open, Stake, Claim: what they need (not attempted)

* `checkedMul64`, `mulDiv64Ceil`, `readDataU32`, `copyKey` are not in the kit's list of library functions its leaf
  unfolds (`libDefs`).
* `mulDiv64` (instruction 616) and `mulDiv64Ceil` (677) are functions with 4 and about 8 ways to return; `settle`
  is called from 9 places and the code after `accrue` is copied per path. Stepped through, Claim has over a hundred
  successful paths. Each needs a statement of its own used at its calls (the kit's `CallDoes`), as `keyfn_call`.
* Open makes two calls; after the first the build reads spilled registers back from the stack through the memory
  the call left, which needs the frame the runtime guarantees (`sysInvokeSignedC_preserves_non_writable`) brought
  into the stepping.
* The call leaves, as above.

With the four per-tag refinements and `LeanFarms.entrypoint_nz`, `FarmSafety.Pn.of_build` give P1, P2, P3, P5, P6
and P7 of the build, and `lean_farms_p4_of_refines` gives slot P4 (over the chains the build reaches). Only the
successful exits matter for those six (`Step.of_build` uses the refinement at exit code 0 only); P4 needs the
failure exits of Exit as well.

## For lean-solana-kit

1. `spec-gen`: write per-instruction lemmas over `Prog.insns` (as `scripts/built-gen.mjs`), not a decoded table.
2. `refine_auto`: resolve reads past stores after each step, place the cursors once parsed, allow several stop
   instructions and a hook per instruction (`Proof/Farm/Tactic.lean`: `normH`, `fsym`, `farm_regions`).
3. `pubkeyEq` compiled as a function (`KeyFn.lean`), and `proof-gen` finding it.
4. `Far` between accounts (`gap`, `input_far`), for programs that store before they call.
5. Forward stepping (`Term.lean`: `Exits`, `exits_iff`, `next_fwd`, `walk_fwd`, `invoke_fwd`), and `halts_run`
   (a finished run has a step count: the converse of `runI_halts`).
6. Long proofs closed in pieces (`as_aux_lemma` every 25 steps, as `ffwd` does): the kernel's cost of one term
   for a whole run is not linear in its length.
7. Progress written as it happens (`note`): Lean shows a command's messages only when the command ends.
