import Proof.Farm.Tactic

/-!
# Runs that reach an exit: stepping forward

The kit's refinement speaks of runs that finish (`Halts … o → …`): it cannot say that a run finishes. `Exits is m`
says the run from `m` reaches an `exit` (no fault, no endless loop), and is stepped forward in the goal
(`exits_iff`), the way the kit steps `Halts` backward in a hypothesis. `next_fwd` and `walk_fwd` are the forward
twins of the kit's `next_call` and `skip_call` (lean-svm's compiled `nextCursor` and the account walk calling it).
-/

set_option linter.unusedSimpArgs false

namespace Spec.Farm
open LeanSVM Spec Lean Meta Elab Tactic

/-- The run from `m` reaches an `exit`. -/
def Exits (is : Array Insn) (m : Mach) : Prop := ∃ r e, Halts is m (.exit r e)

theorem exits_iff {is : Array Insn} {m : Mach} :
    Exits is m ↔ match step is m with | .running m' => Exits is m' | .exit _ _ => True | .fault _ => False := by
  constructor
  · rintro ⟨r, e, h⟩
    rw [halts_iff] at h
    cases hm : step is m with
    | running m' => rw [hm] at h; exact ⟨r, e, h⟩
    | exit r' e' => trivial
    | fault pc => rw [hm] at h; cases h
  · intro h
    cases hm : step is m with
    | running m' => rw [hm] at h; obtain ⟨r, e, h'⟩ := h; exact ⟨r, e, .next hm h'⟩
    | exit r' e' => exact ⟨r', e', .stop hm (by intro _ h'; cases h')⟩
    | fault pc => rw [hm] at h; exact h.elim

theorem exits_congr_reg {is : Array Insn} {r r' : Nat → UInt64} {pc : Nat} {f : List Frame} {e : SvmState}
    (hr : ∀ i, r i = r' i) (h : Exits is ⟨r, pc, f, e⟩) : Exits is ⟨r', pc, f, e⟩ := by
  rw [← funext hr]; exact h

theorem exits_pc_ite {is : Array Insn} {c : Prop} {_ : Decidable c} {r : Nat → UInt64} {a b : Nat} {f : List Frame}
    {e : SvmState} (h1 : c → Exits is ⟨r, a, f, e⟩) (h2 : ¬c → Exits is ⟨r, b, f, e⟩) :
    Exits is ⟨r, if c then a else b, f, e⟩ := by
  by_cases hc : c
  · simpa [hc] using h1 hc
  · simpa [hc] using h2 hc

set_option maxHeartbeats 1000000 in
/-- A call of the compiled `nextCursor`, forward: the run goes on after the call with `r0` the next cursor. -/
theorem next_fwd {is : Array Insn} {p F T : Nat} (hk : NextCallAt is p F T) (hT : 2 ≤ T ∧ T ≤ 5)
    (reg : Nat → UInt64) (frames : List Frame) (env : SvmState) (hfr : frames.length + 1 < 64)
    (H : ∀ b t, Exits is ⟨set (set (set reg 0 (nextAcc env (reg 1))) 1 b) T t, p + 1, frames, env⟩) :
    Exits is ⟨reg, p, frames, env⟩ := by
  obtain ⟨h0, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hk
  obtain ⟨hT2, hT5⟩ := hT
  have hT0 : T ≠ 0 := by omega
  have hT1 : T ≠ 1 := by omega
  have := hT0.symm; have := hT1.symm
  have : T ≠ 6 := by omega
  have : T ≠ 7 := by omega
  have : T ≠ 8 := by omega
  have : T ≠ 9 := by omega
  have : T ≠ 10 := by omega
  have hfr' : ¬ 64 ≤ frames.length + 1 := by omega
  have hdup := u8_toUInt64_eq (env.readU8 (reg 1)) 255 (by decide)
  by_cases hd : env.readU8 (reg 1) = 0xFF
  · have hd' : (env.readU8 (reg 1)).toUInt64 = 255 := hdup.mpr hd
    iterate 9 (rw [exits_iff]; simp [step, set, load, Src.get, alu64, jumpTaken, hd', hfr', h0, f0, f1, f2, f3,
      f4, f5, f6, f7, f8, f9, f10, f11, Nat.add_assoc, *])
    refine exits_congr_reg (fun i => ?_) (H (reg 1 + (env.readU64 (reg 1 + 80) + 10343 &&& 18446744073709551608))
      (env.readU64 (reg 1 + 80) + 10343 &&& 18446744073709551608))
    by_cases a : i = T <;> by_cases b : i = 1 <;> by_cases c : i = 0 <;> simp_all [set, nextAcc, UInt64.add_comm]
  · have hd' : (env.readU8 (reg 1)).toUInt64 ≠ 255 := fun e => hd (hdup.mp e)
    iterate 7 (rw [exits_iff]; simp [step, set, load, Src.get, alu64, jumpTaken, hd', hfr', h0, f0, f1, f2, f3,
      f4, f5, f6, f7, f8, f9, f10, f11, Nat.add_assoc, *])
    refine exits_congr_reg (fun i => ?_) (H (reg 1) (reg 1 + 8))
    by_cases a : i = T <;> by_cases b : i = 1 <;> by_cases c : i = 0 <;> simp_all [set, nextAcc, UInt64.add_comm]

set_option maxHeartbeats 1000000 in
/-- lean-svm's account walk calling `nextCursor`, forward: the run goes on at `exit` with N zero and the cursor C
where the walk ends. -/
theorem walk_fwd {is : Array Insn} {pc exit N C F T : Nat} (hl : SkipCallAt is pc exit N C F)
    (hf : NextFnAt is F T) (hd : SkipCallRegs N C T) (frames : List Frame) (env : SvmState)
    (hfr : frames.length + 1 < 64) :
    ∀ (n : Nat) (reg : Nat → UInt64), (reg N).toNat = n →
    (∀ a b t, Exits is ⟨set (set (set (set (set reg N 0) C (skipV env (reg C) n)) 0 a) 1 b) T t, exit, frames, env⟩) →
    Exits is ⟨reg, pc, frames, env⟩ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hl
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hf
  obtain ⟨hN6, hN9, hC6, hC9, hNC, hT2, hT5⟩ := hd
  have hN0 : N ≠ 0 := by omega
  have hN1 : N ≠ 1 := by omega
  have hNT : N ≠ T := by omega
  have hC0 : C ≠ 0 := by omega
  have hC1 : C ≠ 1 := by omega
  have hCT : C ≠ T := by omega
  have hT0 : T ≠ 0 := by omega
  have hT1 : T ≠ 1 := by omega
  have hN10 : N ≠ 10 := by omega
  have hC10 : C ≠ 10 := by omega
  have := hNC.symm; have := hN0.symm; have := hN1.symm; have := hNT.symm; have := hC0.symm; have := hC1.symm
  have := hCT.symm; have := hT0.symm; have := hT1.symm
  intro n
  induction n with
  | zero =>
    intro reg hr H
    have hz : reg N = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    rw [exits_iff]
    simp [step, h0, Src.get, jumpTaken, hz]
    refine exits_congr_reg (fun i => ?_) (H (reg 0) (reg 1) (reg T))
    by_cases a : i = T <;> by_cases b : i = 1 <;> by_cases c : i = 0 <;> by_cases d : i = C <;>
      by_cases e : i = N <;> simp_all [set, skipV]
  | succ n ih =>
    intro reg hr H
    have hz : reg N ≠ 0 := by intro e; rw [e] at hr; simp at hr
    have hn : (reg N + 18446744073709551615).toNat = n := by
      rw [UInt64.toNat_add]; have := (reg N).toNat_lt; simp; omega
    have hfr' : ¬ 64 ≤ frames.length + 1 := by omega
    have hdup := u8_toUInt64_eq (env.readU8 (reg C)) 255 (by decide)
    by_cases hd : env.readU8 (reg C) = 0xFF
    · have hd' : (env.readU8 (reg C)).toUInt64 = 255 := hdup.mpr hd
      iterate 15 (rw [exits_iff]; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', hfr', h0, h1, h2,
        h3, h4, h5, h6, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, Nat.add_assoc, *])
      refine ih _ (by simp [set, ite_chain4, *]) (fun a b t => exits_congr_reg (fun i => ?_) (H a b t))
      by_cases a : i = T <;> by_cases b : i = 1 <;> by_cases c : i = 0 <;> by_cases d : i = C <;>
        by_cases e : i = N <;> simp_all [set, skipV, nextAcc, UInt64.add_comm]
    · have hd' : (env.readU8 (reg C)).toUInt64 ≠ 255 := fun e => hd (hdup.mp e)
      iterate 13 (rw [exits_iff]; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', hfr', h0, h1, h2,
        h3, h4, h5, h6, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, Nat.add_assoc, *])
      refine ih _ (by simp [set, ite_chain4, *]) (fun a b t => exits_congr_reg (fun i => ?_) (H a b t))
      by_cases a : i = T <;> by_cases b : i = 1 <;> by_cases c : i = 0 <;> by_cases d : i = C <;>
        by_cases e : i = N <;> simp_all [set, skipV, nextAcc, UInt64.add_comm]

set_option maxHeartbeats 4000000 in
/-- A call of the compiled key comparison, forward (the twin of `keyfn_call`). -/
theorem keyfn_fwd {is : Array Insn} {p f : Nat} (hk : KeyCallAt is p f) (reg : Nat → UInt64)
    (fr : List Frame) (env : SvmState) (hfr : fr.length + 1 < 64)
    (H : ∀ reg' : Nat → UInt64, reg' 0 = (if keyEqB env (reg 1) (reg 2) then 1 else 0) → reg' 6 = reg 6 →
      reg' 7 = reg 7 → reg' 8 = reg 8 → reg' 9 = reg 9 → reg' 10 = reg 10 → Exits is ⟨reg', p + 1, fr, env⟩) :
    Exits is ⟨reg, p, fr, env⟩ := by
  obtain ⟨hc, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22,
    k23, k24, k25⟩ := hk
  have hfr' : ¬ 64 ≤ fr.length + 1 := by omega
  simp only [keyEqB] at H
  by_cases e0 : env.readU64 (reg 1) = env.readU64 (reg 2)
  · by_cases e1 : env.readU64 (reg 1 + 8) = env.readU64 (reg 2 + 8)
    · by_cases e2 : env.readU64 (reg 1 + 16) = env.readU64 (reg 2 + 16)
      · by_cases e3 : env.readU64 (reg 1 + 24) = env.readU64 (reg 2 + 24)
        · iterate 17 (rw [exits_iff]; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, hfr', hc,
            k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23,
            k24, k25, e0, e1, e2, e3])
          exact H _ (by simp [set, e0, e1, e2, e3]) (by simp [set]) (by simp [set]) (by simp [set]) (by simp [set])
            (by simp [set])
        · iterate 18 (rw [exits_iff]; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, hfr', hc,
            k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23,
            k24, k25, e0, e1, e2, e3])
          exact H _ (by simp [set, e0, e1, e2, e3]) (by simp [set]) (by simp [set]) (by simp [set]) (by simp [set])
            (by simp [set])
      · iterate 16 (rw [exits_iff]; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, hfr', hc,
          k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23,
          k24, k25, e0, e1, e2])
        exact H _ (by simp [set, e0, e1, e2]) (by simp [set]) (by simp [set]) (by simp [set]) (by simp [set])
          (by simp [set])
    · iterate 13 (rw [exits_iff]; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, hfr', hc,
        k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23,
        k24, k25, e0, e1])
      exact H _ (by simp [set, e0, e1]) (by simp [set]) (by simp [set]) (by simp [set]) (by simp [set]) (by simp [set])
  · iterate 11 (rw [exits_iff]; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, hfr', hc,
      k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23,
      k24, k25, e0])
    exact H _ (by simp [set, e0]) (by simp [set]) (by simp [set]) (by simp [set]) (by simp [set]) (by simp [set])

theorem keyfn_fwd_R {is : Array Insn} {p f : Nat} (hk : KeyCallAt is p f)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {b : Nat → UInt64} {fr : List Frame} {env : SvmState}
    (hfr : fr.length + 1 < 64)
    (H : ∀ (t1 t2 t3 t4 t5 : UInt64) (b' : Nat → UInt64),
      Exits is ⟨R (if keyEqB env v1 v2 then 1 else 0) t1 t2 t3 t4 t5 v6 v7 v8 v9 v10 b', p + 1, fr, env⟩) :
    Exits is ⟨R v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 b, p, fr, env⟩ := by
  refine keyfn_fwd hk _ fr env hfr fun r e0 e6 e7 e8 e9 e10 => ?_
  simp only [R_0, R_1, R_2, R_6, R_7, R_8, R_9, R_10] at e0 e6 e7 e8 e9 e10
  have := H (r 1) (r 2) (r 3) (r 4) (r 5) r
  rw [← e0, ← e6, ← e7, ← e8, ← e9, ← e10, R_self] at this; exact this

/-- A call of another program, forward: whatever it answers, the run goes on. -/
theorem invoke_fwd {is : Array Insn} {pc : Nat} (hi : InvokeAt is pc) {reg : Nat → UInt64} {fr : List Frame}
    {env : SvmState}
    (H : ∀ rc M, sysInvokeSignedC (reg 1) (reg 2) (reg 3) (reg 4) (reg 5) env = .ok rc { env with mem := M } →
      Exits is ⟨set reg 0 rc, pc + 1, fr, { env with mem := M }⟩) : Exits is ⟨reg, pc, fr, env⟩ := by
  obtain ⟨rc, M, hI⟩ := invoke_ok (reg 1) (reg 2) (reg 3) (reg 4) (reg 5) env
  rw [exits_iff]
  unfold InvokeAt at hi
  simpa [step, hi, syscall, hI] using H rc M hI

/-- Where the instruction data is: the walk past the first eight accounts and then past the rest ends where the
walk past all of them does. -/
theorem tag_at {env : SvmState} {c w : UInt64} (hk : skipV env 17179869192 8 = c)
    (hs : skipV env c (env.readU64 17179869184 + 18446744073709551608).toNat = w)
    (hn : ¬ env.readU64 17179869184 < 8) :
    skipV env 0x400000008 (env.readU64 0x400000000).toNat = w := by
  have h8 : (8 : UInt64).toNat ≤ (env.readU64 17179869184).toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hn)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e : (env.readU64 17179869184 + 18446744073709551608).toNat = (env.readU64 17179869184).toNat - 8 := by
    rw [UInt64.toNat_add, show (18446744073709551608 : UInt64).toNat = 2 ^ 64 - 8 from rfl]
    have := (env.readU64 17179869184).toNat_lt; omega
  subst hs hk
  rw [skipV_add, e]
  exact congrArg (skipV env 17179869192) (by omega)

/-- The goal `Exits is ⟨_, pc, _, _⟩`: its `pc` (a numeral, or `none` at a branch not yet split). -/
def exitsPc (g : MVarId) : MetaM (Option (Option Nat)) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``Exits 2 do return none
  let m := ty.getArg! 1
  unless m.isAppOfArity ``Mach.mk 4 do return none
  return some (m.getArg! 1).nat?

/-- In the goal, each register holding lean-svm's `nextCursor` (`if s.readU8 c = 255 then …`) becomes a variable `c`
with `hj : (if …) = c` (the kit's `genIte`, for a goal). -/
def genIteGoal : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``Exits 2 do return
  let m := ty.getArg! 1
  unless m.isAppOfArity ``Mach.mk 4 do return
  let r := m.getArg! 0
  unless r.isAppOfArity ``R 12 do return
  let vs := r.getAppArgs.filter isCursor
  if vs.isEmpty then return
  let args := vs.toList.eraseDups.toArray.map fun v => { expr := v, xName? := `c, hName? := `hj : GeneralizeArg }
  let (_, g') ← g.generalize args
  replaceMainGoal [g']

set_option hygiene false in
def normG : TacticM Unit :=
  runT `(tactic| try simp (disch := cpi_far) only [r8_w8_far, r8_w16_far, r8_w32_far, r8_w64_far, r16_w8_far,
    r16_w16_far, r16_w32_far, r16_w64_far, r32_w8_far, r32_w16_far, r32_w32_far, r32_w64_far, r64_w8_far, r64_w16_far,
    r64_w32_far, r64_w64_far, Kit.readU64_writeU64_same, keyEqB_w8, keyEqB_w16, keyEqB_w32, keyEqB_w64,
    UInt64.add_assoc, UInt64.reduceAdd])

set_option hygiene false in
/-- Step every goal `Exits is ⟨…⟩` forward until it is closed (the run exits) or stands at one of `stops`; every
branch is split; at an instruction named in `hooks` its tactic runs first (and may close the goal).

With no `stops`, the rest of a path is closed by a lemma of its own every 25 instructions (`as_aux_lemma`, `self`
being this tactic's own syntax): Lean's kernel checks a run of a hundred steps as one term only with tens of
gigabytes, and the same run in pieces in seconds. -/
partial def ffwd (loops : Array (Nat × Term × Name)) (hooks : Array (Nat × Syntax)) (stops : Array Nat)
    (self : Syntax) (n : Nat) : TacticM Unit := do
  let mut acc := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    one n
    acc := acc ++ (← getUnsolvedGoals)
  setGoals acc.toList
where
  one (n : Nat) : TacticM Unit := do
    let [g] ← getUnsolvedGoals | return
    match ← exitsPc g with
    | none => return
    | some none =>
      runT `(tactic| refine exits_pc_ite (fun hc => ?_) (fun hc => ?_))
      ffwd loops hooks stops self n
    | some (some pc) =>
      if stops.contains pc then return
      if n ≥ 25 && stops.isEmpty then
        runT `(tactic| as_aux_lemma => $(⟨self⟩):tactic)
        return
      if let some (_, t) := hooks.find? (·.1 == pc) then
        evalTactic t
        let [g'] ← getUnsolvedGoals | return
        -- (a hook that left the run where it was: go on with the step below)
        unless (← exitsPc g') == some (some pc) do return
      if let some (_, l, ``NextCallAt) := loops.find? (·.1 == pc) then
        runT `(tactic| refine next_fwd $l (by decide) _ _ _ (by simp) ?_)
        runT `(tactic| intro _ _)
        runT `(tactic| simp only [R_0, R_1, R_2, R_3, R_4, R_5, R_6, R_7, R_8, R_9, R_10, set_R_0, set_R_1, set_R_2,
          set_R_3, set_R_4, set_R_5, set_R_6, set_R_7, set_R_8, set_R_9, set_R_10, nextAcc, Nat.reduceAdd])
        normG
        genIteGoal
        one (n + 1)
      else if let some (_, l, ``KeyCallAt) := loops.find? (·.1 == pc) then
        runT `(tactic| refine keyfn_fwd_R $l (by simp) ?_)
        runT `(tactic| intro _ _ _ _ _ _)
        runT `(tactic| simp only [Nat.reduceAdd])
        normG
        one (n + 1)
      else if let some (_, l, ``SkipCallFact) := loops.find? (·.1 == pc) then
        runT `(tactic| refine walk_fwd ($l).1 ($l).2 (by decide) _ _ (by simp) _ _ rfl ?_)
        runT `(tactic| intro _ _ _)
        runT `(tactic| simp only [R_0, R_1, R_2, R_3, R_4, R_5, R_6, R_7, R_8, R_9, R_10, set_R_0, set_R_1, set_R_2,
          set_R_3, set_R_4, set_R_5, set_R_6, set_R_7, set_R_8, set_R_9, set_R_10])
        runT `(tactic| generalize hs : skipV _ _ _ = w)
        one (n + 1)
      else if let some (_, l, ``InvokeAt) := loops.find? (·.1 == pc) then
        runT `(tactic| refine invoke_fwd $l ?_)
        runT `(tactic| intro _ _ hI)
        runT `(tactic| simp only [set_R_0, Nat.reduceAdd])
        runT `(tactic| clear hI)
        one (n + 1)
      else
        runT `(tactic| (rw [exits_iff]; simp [step, load, store, Src.get, alu64, mov32_ones, jumpTaken, syscall,
          sysSha256, sysGetClock, sysMemcmp]))
        normG
        ffwd loops hooks stops self (n + 1)

syntax "farm_fwd " "[" term,* "]" (" hooks " "[" (num " => " tactic),* "]")? " until " "[" num,* "]" : tactic
elab_rules : tactic
  | `(tactic| farm_fwd [$ls,*] $[hooks [$[$ps => $ts],*]]? until [$us,*]) => do
    let loops ← ls.getElems.mapM fun l => do
      let ty ← instantiateMVars (← inferType (← Term.elabTerm l none))
      let some pc := (ty.getArg! 1).nat? | throwError "not a fact about an instruction: {l}"
      return (pc, (⟨l⟩ : Term), ty.getAppFn.constName?.getD .anonymous)
    let hk := match ps, ts with
      | some ps, some ts => (ps.zip ts).map fun (p, t) => (p.getNat, t.raw)
      | _, _ => #[]
    ffwd loops hk (us.getElems.map (·.getNat)) (← getRef) 0

/-- `at_fpc n => tac`: `tac` on each goal `Exits is ⟨_, n, _, _⟩`. -/
syntax "at_fpc " num " => " tacticSeq : tactic
elab_rules : tactic
  | `(tactic| at_fpc $n => $t) => do
    let mut out := #[]
    for g in ← getUnsolvedGoals do
      if (← exitsPc g) == some (some n.getNat) then
        setGoals [g]; evalTactic t; out := out ++ (← getUnsolvedGoals)
      else out := out.push g
    setGoals out.toList

end Spec.Farm
