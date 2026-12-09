import Proof.Farm.ExitTerm
import LeanFarms.Program

/-!
# The build refines its source on every input that is not an Open, a Stake or a Claim

`rest_refines`: on every input laid out as the runtime lays it out whose instruction data does not begin with 0, 1
or 2, for every call handler that answers from what a call contains (the kit's `CpiSeesContents`), whenever the
build's run finishes, the source exits with the same code and leaves every byte of the input region as the build
did. That is every Exit (tag 3), with each of its 20 refusals and the token program's answer whatever it is, and
every input the program refuses before it looks at an instruction (too few accounts, a repeated account among the
first eight, no instruction data, an unknown tag).

The run is stepped by the kit's rules with the additions of Proof/Farm/Tactic.lean; at the dispatch the three
other handlers are ruled out by the hypothesis on the tag (`ixTag`, Proof/Farm/ExitTerm.lean). Not covered, and not
proven here of the build: Open, Stake and Claim (PROVING.md says what they need).
-/

namespace Spec.Farm
open LeanSVM Spec.Built

/-- The inputs this file covers: the instruction data's first byte is not 0, 1 or 2. -/
def NotOpenStakeClaim (env : SvmState) : Prop := ixTag env ≠ 0 ∧ ixTag env ≠ 1 ∧ ixTag env ≠ 2

macro "fs " "[" us:num,* "]" : tactic => `(tactic| farm_sym [walk_35, ncall_8, ncall_11, ncall_14, ncall_17, ncall_20,
  ncall_23, ncall_26, ncall_29, inv_438, key_243, key_276, key_292, key_301, key_467]
  [429 => 433] calls [slow_563 div_540] until [$us,*])

set_option hygiene false in
/-- At the dispatch, a handler the hypothesis on the tag rules out (`hT : ixTag env ≠ k`, `hc` the build's test). -/
macro "other_tag " hT:ident : tactic => `(tactic| (
  have hw := tag_at (by assumption) hs (by assumption)
  exact absurd (by rw [ixTag, hw]; exact hc) $hT))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rest_refines : RefinesOn (fun env => InputLaidOut env ∧ CpiSeesContents env.cpiHandler ∧ NotOpenStakeClaim env)
    lean_farms LeanFarms.entrypoint := by
  apply refinesOn_of_halts; intro env env' r0 hl hP h; obtain ⟨hP, hH, hT0, hT1, hT2⟩ := hP
  have hsp := hl.2; clear hl
  simp only [start, lean_farms_entry, start_R] at h
  timed "to 42" => fs [42]
  at_pc 42 => farm_regions
  timed "to dispatch" => fs [169, 148, 127, 106]
  at_pc 169 => other_tag hT0
  at_pc 148 => other_tag hT1
  at_pc 127 => other_tag hT2
  all_goals clear hT0 hT1 hT2
  at_pc 106 => farm_gaps
  timed "exit" => fs []
  each_goal "leaf" => (subst hc; subst h; farm_leaf LeanFarms)

/-- The same for an Exit alone. -/
theorem exit_refines : RefinesOn (fun env => InputLaidOut env ∧ CpiSeesContents env.cpiHandler ∧ ixTag env = 3)
    lean_farms LeanFarms.entrypoint :=
  fun env env' fuel r0 hl hp hr => rest_refines env env' fuel r0 hl
    ⟨hp.1, hp.2.1, by rw [hp.2.2]; decide, by rw [hp.2.2]; decide, by rw [hp.2.2]; decide⟩ hr

end Spec.Farm
