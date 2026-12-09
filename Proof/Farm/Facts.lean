import Spec.Auto
import Proof.Built.lean_farms_insns

/-! What the kit's stepping tactic needs to know about this build (found by the kit's proof-gen in the decoded
instructions; each fact is checked here by the kernel against the per-instruction lemmas): where lean-svm's account
walk and its `nextCursor` were compiled, the multiply-and-divide callee and its division loop, the one call of
another program. -/

namespace Spec.Farm
open LeanSVM Spec.Built

abbrev is : Array Insn := lean_farms.insns

theorem walk_35 : SkipCallFact is 35 42 7 9 197 2 := by simp [SkipCallFact, SkipCallAt, NextFnAt]
theorem ncall_8 : NextCallAt is 8 197 2 := by simp [NextCallAt, NextFnAt]
theorem ncall_11 : NextCallAt is 11 197 2 := by simp [NextCallAt, NextFnAt]
theorem ncall_14 : NextCallAt is 14 197 2 := by simp [NextCallAt, NextFnAt]
theorem ncall_17 : NextCallAt is 17 197 2 := by simp [NextCallAt, NextFnAt]
theorem ncall_20 : NextCallAt is 20 197 2 := by simp [NextCallAt, NextFnAt]
theorem ncall_23 : NextCallAt is 23 197 2 := by simp [NextCallAt, NextFnAt]
theorem ncall_26 : NextCallAt is 26 197 2 := by simp [NextCallAt, NextFnAt]
theorem ncall_29 : NextCallAt is 29 197 2 := by simp [NextCallAt, NextFnAt]
theorem slow_563 : SlowAt is 563 540 := by simp [SlowAt]
theorem div_540 : DivLoopAt is 540 := by simp [DivLoopAt]
theorem inv_438 : InvokeAt is 438 := by simp [InvokeAt]

end Spec.Farm
