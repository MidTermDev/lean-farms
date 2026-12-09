import Spec.Auto

/-!
# lean-svm's 32-byte key comparison compiled as a function

In small builds lean-svm compiles `pubkeyEq` inline (the kit's `KeyEqAt`); in this one it is a function of its own,
called twelve times. `KeyFnAt` is its shape, `keyfn_R` runs a call of it as one step: r0 becomes the flag
`keyEqB env p q`, the value the source's `pubkeyEq` returns (the kit's `pubkeyEq_eq`), r1..r5 anything. Stepped
instruction by instruction, each call would split a run five ways and leave four word comparisons where the
source has one flag.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Farm
open LeanSVM Spec

/-- The compiled `pubkeyEq` at `f`: four word compares of the keys at r1 and r2, the flag in r0. -/
def KeyFnAt (is : Array Insn) (f : Nat) : Prop :=
  is.getD f .bad = .load 8 3 1 0 ∧ is.getD (f + 1) .bad = .load 8 4 2 0 ∧
  is.getD (f + 2) .bad = .alu true 0xb0 5 (.imm 1) ∧ is.getD (f + 3) .bad = .jmp true 0x10 3 (.reg 4) (f + 5) ∧
  is.getD (f + 4) .bad = .alu true 0xb0 5 (.imm 0) ∧ is.getD (f + 5) .bad = .jmp true 0x10 3 (.reg 4) (f + 8) ∧
  is.getD (f + 6) .bad = .alu true 0xb0 1 (.reg 5) ∧ is.getD (f + 7) .bad = .ja (f + 24) ∧
  is.getD (f + 8) .bad = .load 8 3 1 8 ∧ is.getD (f + 9) .bad = .load 8 4 2 8 ∧
  is.getD (f + 10) .bad = .jmp true 0x10 3 (.reg 4) (f + 13) ∧ is.getD (f + 11) .bad = .alu true 0xb0 1 (.imm 0) ∧
  is.getD (f + 12) .bad = .ja (f + 24) ∧
  is.getD (f + 13) .bad = .load 8 3 1 16 ∧ is.getD (f + 14) .bad = .load 8 4 2 16 ∧
  is.getD (f + 15) .bad = .jmp true 0x10 3 (.reg 4) (f + 18) ∧ is.getD (f + 16) .bad = .alu true 0xb0 1 (.imm 0) ∧
  is.getD (f + 17) .bad = .ja (f + 24) ∧
  is.getD (f + 18) .bad = .load 8 1 1 24 ∧ is.getD (f + 19) .bad = .load 8 2 2 24 ∧
  is.getD (f + 20) .bad = .alu true 0xb0 0 (.imm 1) ∧ is.getD (f + 21) .bad = .jmp true 0x10 1 (.reg 2) (f + 23) ∧
  is.getD (f + 22) .bad = .alu true 0xb0 0 (.imm 0) ∧ is.getD (f + 23) .bad = .exit ∧
  is.getD (f + 24) .bad = .alu true 0xb0 0 (.reg 1) ∧ is.getD (f + 25) .bad = .exit

/-- A call of it at `p`. -/
def KeyCallAt (is : Array Insn) (p f : Nat) : Prop := is.getD p .bad = .call f ∧ KeyFnAt is f

set_option maxHeartbeats 4000000 in
theorem keyfn_call {is : Array Insn} {p f : Nat} (hk : KeyCallAt is p f) {o : Out} (reg : Nat → UInt64)
    (fr : List Frame) (env : SvmState) (hfr : fr.length + 1 < 64) (h : Halts is ⟨reg, p, fr, env⟩ o) :
    ∃ reg' : Nat → UInt64, reg' 0 = (if keyEqB env (reg 1) (reg 2) then 1 else 0) ∧ reg' 6 = reg 6 ∧ reg' 7 = reg 7 ∧
      reg' 8 = reg 8 ∧ reg' 9 = reg 9 ∧ reg' 10 = reg 10 ∧ Halts is ⟨reg', p + 1, fr, env⟩ o := by
  obtain ⟨hc, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22,
    k23, k24, k25⟩ := hk
  have hfr' : ¬ 64 ≤ fr.length + 1 := by omega
  simp only [keyEqB]
  by_cases e0 : env.readU64 (reg 1) = env.readU64 (reg 2)
  · by_cases e1 : env.readU64 (reg 1 + 8) = env.readU64 (reg 2 + 8)
    · by_cases e2 : env.readU64 (reg 1 + 16) = env.readU64 (reg 2 + 16)
      · by_cases e3 : env.readU64 (reg 1 + 24) = env.readU64 (reg 2 + 24)
        · iterate 17 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, hfr', hc,
            k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23,
            k24, k25, e0, e1, e2, e3] at h)
          exact ⟨_, by simp [set, e0, e1, e2, e3], by simp [set], by simp [set], by simp [set], by simp [set],
            by simp [set], h⟩
        · iterate 18 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, hfr', hc,
            k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23,
            k24, k25, e0, e1, e2, e3] at h)
          exact ⟨_, by simp [set, e0, e1, e2, e3], by simp [set], by simp [set], by simp [set], by simp [set],
            by simp [set], h⟩
      · iterate 16 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, hfr', hc,
          k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23,
          k24, k25, e0, e1, e2] at h)
        exact ⟨_, by simp [set, e0, e1, e2], by simp [set], by simp [set], by simp [set], by simp [set],
          by simp [set], h⟩
    · iterate 13 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, hfr', hc,
        k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23,
        k24, k25, e0, e1] at h)
      exact ⟨_, by simp [set, e0, e1], by simp [set], by simp [set], by simp [set], by simp [set], by simp [set], h⟩
  · iterate 11 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, hfr', hc,
      k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23,
      k24, k25, e0] at h)
    exact ⟨_, by simp [set, e0], by simp [set], by simp [set], by simp [set], by simp [set], by simp [set], h⟩

/-- The same, for a register file kept as its eleven values. -/
theorem keyfn_R {is : Array Insn} {p f : Nat} (hk : KeyCallAt is p f) {o : Out}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} {fr : List Frame} {env : SvmState}
    (hfr : fr.length + 1 < 64) (h : Halts is ⟨R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b, p, fr, env⟩ o) :
    ∃ (t1 t2 t3 t4 t5 : UInt64) (b' : Nat → UInt64),
      Halts is ⟨R (if keyEqB env v1 v2 then 1 else 0) t1 t2 t3 t4 t5 v6 v7 v8 v9 v10 b', p + 1, fr, env⟩ o := by
  obtain ⟨r, e0, e6, e7, e8, e9, e10, h'⟩ := keyfn_call hk _ fr env hfr h
  simp only [R_0, R_1, R_2, R_6, R_7, R_8, R_9, R_10] at e0 e6 e7 e8 e9 e10
  exact ⟨r 1, r 2, r 3, r 4, r 5, r, by rw [← e0, ← e6, ← e7, ← e8, ← e9, ← e10, R_self]; exact h'⟩

end Spec.Farm
