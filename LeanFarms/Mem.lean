import Kit
import LeanFarms.Program
import LeanFarms.Arith

/-!
# Memory: what a step leaves unchanged

Two notions the instruction proofs are built from.

`Scratch n s s'`: `s'` is `s` but for at most `n` bytes of stack taken below `s`'s stack pointer (the clock
buffer, the scratch word of a multiply-and-divide): no byte at or above the stack pointer changed, and nothing else
of the machine did.

`Frame s s' sp ws`: every byte at or above `sp` and outside the ranges `ws` (address, length) is the same in `s'`
as in `s`.
-/

namespace LeanFarms

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math

/-- Address arithmetic on the goal, by `omega` on the numbers the words stand for. -/
macro "addr" : tactic => `(tactic| first
  | omega
  | (simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.reduceToNat,
      Nat.reducePow, ne_eq, ← UInt64.toNat_inj] <;> omega))

/-! ## Scratch -/

structure Scratch (n : Nat) (s s' : SvmState) : Prop where
  handler : s'.cpiHandler = s.cpiHandler
  slot : s'.slot = s.slot
  sp_le : s'.stackSp.toNat ≤ s.stackSp.toNat
  sp_ge : s.stackSp.toNat ≤ s'.stackSp.toNat + n
  mem : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x

theorem Scratch.refl (s : SvmState) : Scratch 0 s s := ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

theorem Scratch.mono {n m : Nat} {s s' : SvmState} (h : Scratch n s s') (hnm : n ≤ m) : Scratch m s s' :=
  ⟨h.handler, h.slot, h.sp_le, by have := h.sp_ge; omega, h.mem⟩

theorem Scratch.trans {n m : Nat} {s t u : SvmState} (h1 : Scratch n s t) (h2 : Scratch m t u) :
    Scratch (n + m) s u :=
  ⟨h2.handler.trans h1.handler, h2.slot.trans h1.slot, Nat.le_trans h2.sp_le h1.sp_le,
    by have := h1.sp_ge; have := h2.sp_ge; omega,
    fun x hx => (h2.mem x (Nat.le_trans h1.sp_le hx)).trans (h1.mem x hx)⟩

theorem rd_w64 (s : SvmState) (w v p : UInt64) (h : p.toNat + 8 ≤ w.toNat ∨ w.toNat + 8 ≤ p.toNat)
    (hp : p.toNat + 8 < 2 ^ 64) (hw : w.toNat + 8 < 2 ^ 64) : (s.writeU64 w v).readU64 p = s.readU64 p :=
  readU64_writeU64_disjoint _ _ _ _ (by addr) (by addr) (by addr)

theorem m_w64 (s : SvmState) (w v x : UInt64) (h : x.toNat < w.toNat ∨ w.toNat + 8 ≤ x.toNat)
    (hw : w.toNat + 8 < 2 ^ 64) : (s.writeU64 w v).mem x = s.mem x :=
  mem_writeU64_outside _ _ _ _ (by addr) (by addr)

/-- The 128-bit multiply-and-divide: `⌊a·b/d⌋`, with at most 8 bytes of stack. -/
theorem mulDiv64_scratch {a b d q : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64 a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ Scratch 8 s s' := by
  obtain ⟨hd, hq, -, hm⟩ := Kit.mulDiv64_ok 8 hsp (Nat.le_refl 8) h
  refine ⟨hd, hq, ?_⟩
  have hd' : d ≠ 0 := fun e => by subst e; simp at hd
  rw [MD.slow_eq] at h
  unfold MD.mulDiv64 at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
  split at h
  · obtain ⟨-, hs'⟩ := pure_ok h; rw [hs']; exact (Scratch.refl s).mono (by omega)
  · split at h
    · obtain ⟨-, hs'⟩ := pure_ok h; rw [hs']; exact (Scratch.refl s).mono (by omega)
    · obtain ⟨buf, s2, h2, h⟩ := bind_ok h
      simp only [stackAlloc, rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨_, s3, h3, h⟩ := bind_ok h
      obtain ⟨v, rfl, -⟩ := MD.mulDiv128Slow_ok _ _ _ _ _ _ _ hd' h3
      simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have e : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))
      refine ⟨rfl, rfl, ?_, ?_, fun x hx => hm x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩
      · simp only [stackSp_writeU64]; omega
      · simp only [stackSp_writeU64]; omega

/-- The same, rounded up: `⌈a·b/d⌉`. -/
theorem mulDiv64Ceil_scratch {a b d q : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64Ceil a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ Scratch 8 s s' := by
  obtain ⟨hd, hq, -⟩ := Kit.mulDiv64Ceil_ok 8 hsp (Nat.le_refl 8) h
  refine ⟨hd, hq, ?_⟩
  rw [MD.ceil_eq] at h
  unfold MD.mulDiv64Ceil at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
  split at h
  · obtain ⟨-, hs'⟩ := pure_ok h; rw [hs']; exact (Scratch.refl s).mono (by omega)
  · obtain ⟨q0, s2, h2, h⟩ := bind_ok h
    rw [← MD.slow_eq] at h2
    obtain ⟨-, -, hsc⟩ := mulDiv64_scratch hsp h2
    have fin : ∀ {r : UInt64} {t : SvmState}, checkedAdd64 q0 1 s2 = .ok r t → Scratch 8 s t := fun hc => by
      obtain ⟨-, -, rfl⟩ := checkedAdd64_ok hc; exact hsc
    split at h
    · split at h
      · obtain ⟨-, rfl⟩ := pure_ok h; exact hsc
      · exact fin h
    · split at h
      · obtain ⟨-, rfl⟩ := pure_ok h; exact hsc
      · exact fin h

/-- The clock's slot, with 40 bytes of stack. -/
theorem clockSlot_ok {t : UInt64} {s s' : SvmState} (hsp : 40 < s.stackSp.toNat)
    (hhi : s.stackSp.toNat + 4096 < 2 ^ 64) (h : clockSlot s = .ok t s') : t = s.slot ∧ Scratch 40 s s' := by
  have e : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  have hne : (s.stackSp - 40 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, e]; simp; omega
  have hb : (s.stackSp - 40).toNat + 4096 < 2 ^ 64 := by omega
  unfold clockSlot stackAlloc getClock loadU64 at h
  obtain ⟨buf, s1, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  unfold sysGetClock at h2
  simp only [hne, Bool.false_eq_true, ite_false, SvmStep.ok.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  simp only [rawLoadU64_apply, SvmStep.ok.injEq, UInt64.add_zero] at h
  obtain ⟨rfl, rfl⟩ := h
  generalize hbuf : s.stackSp - 40 = b at e hb
  refine ⟨?_, rfl, rfl, ?_, ?_, fun x hx => ?_⟩
  · rw [rd_w64 _ _ _ _ (by addr) (by addr) (by addr), rd_w64 _ _ _ _ (by addr) (by addr) (by addr),
      rd_w64 _ _ _ _ (by addr) (by addr) (by addr), rd_w64 _ _ _ _ (by addr) (by addr) (by addr),
      readU64_writeU64_same]
  · simp only [stackSp_writeU64]; omega
  · simp only [stackSp_writeU64]; omega
  · rw [m_w64 _ _ _ _ (by addr) (by addr), m_w64 _ _ _ _ (by addr) (by addr), m_w64 _ _ _ _ (by addr) (by addr),
      m_w64 _ _ _ _ (by addr) (by addr), m_w64 _ _ _ _ (by addr) (by addr)]

/-! ## Frame -/

def Frame (s s' : SvmState) (sp : UInt64) (ws : List (UInt64 × Nat)) : Prop :=
  ∀ x : UInt64, sp.toNat ≤ x.toNat → (∀ w ∈ ws, x.toNat < w.1.toNat ∨ w.1.toNat + w.2 ≤ x.toNat) → s'.mem x = s.mem x

theorem Frame.refl (s : SvmState) (sp : UInt64) : Frame s s sp [] := fun _ _ _ => rfl

theorem Frame.of_scratch {n : Nat} {s s' : SvmState} (h : Scratch n s s') : Frame s s' s.stackSp [] :=
  fun x hx _ => h.mem x hx

theorem Frame.weaken {s s' : SvmState} {sp sp' : UInt64} {ws ws' : List (UInt64 × Nat)} (h : Frame s s' sp ws)
    (hsp : sp.toNat ≤ sp'.toNat) (hws : ∀ w ∈ ws, w ∈ ws') : Frame s s' sp' ws' :=
  fun x hx hw => h x (Nat.le_trans hsp hx) fun w hin => hw w (hws w hin)

theorem Frame.trans {s t u : SvmState} {sp : UInt64} {ws ws' : List (UInt64 × Nat)} (h1 : Frame s t sp ws)
    (h2 : Frame t u sp ws') : Frame s u sp (ws ++ ws') :=
  fun x hx hw => (h2 x hx fun w hin => hw w (List.mem_append_right _ hin)).trans
    (h1 x hx fun w hin => hw w (List.mem_append_left _ hin))

/-- A stored word. -/
theorem Frame.write64 {s t : SvmState} {sp : UInt64} {ws : List (UInt64 × Nat)} (h : Frame s t sp ws)
    (w v : UInt64) (hw : w.toNat + 8 < 2 ^ 64) : Frame s (t.writeU64 w v) sp ((w, 8) :: ws) := by
  intro x hx hall
  have h0 : x.toNat < w.toNat ∨ w.toNat + 8 ≤ x.toNat := hall (w, 8) (List.mem_cons_self ..)
  rw [m_w64 _ _ _ _ h0 hw]
  exact h x hx fun w' hin => hall w' (List.mem_cons_of_mem _ hin)

/-- A copied key. -/
theorem Frame.copyKey {s t t' : SvmState} {sp : UInt64} {ws : List (UInt64 × Nat)} {u : Unit} (h : Frame s t sp ws)
    {dst src : UInt64} (hd : dst.toNat + 32 < 2 ^ 64) (hc : Kit.copyKey dst src t = .ok u t') :
    Frame s t' sp ((dst, 32) :: ws) := by
  intro x hx hall
  have h0 : x.toNat < dst.toNat ∨ dst.toNat + 32 ≤ x.toNat := hall (dst, 32) (List.mem_cons_self ..)
  obtain ⟨-, hfr, -⟩ := copyKey_ok (by addr) hc
  rw [hfr x (by unfold Outside32; addr)]
  exact h x hx fun w' hin => hall w' (List.mem_cons_of_mem _ hin)

/-- A byte range read through a frame. -/
theorem Frame.bytes {s s' : SvmState} {sp : UInt64} {ws : List (UInt64 × Nat)} (h : Frame s s' sp ws) {p : UInt64}
    {n : Nat} (hp : sp.toNat ≤ p.toNat) (hn : p.toNat + n ≤ 2 ^ 64)
    (hw : ∀ w ∈ ws, p.toNat + n ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ p.toNat) :
    ∀ i < n, s'.mem (p + i.toUInt64) = s.mem (p + i.toUInt64) := by
  intro i hi
  have e : (p + i.toUInt64).toNat = p.toNat + i := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  exact h _ (by omega) fun w hin => by have := hw w hin; omega

theorem Frame.mem {s s' : SvmState} {sp : UInt64} {ws : List (UInt64 × Nat)} (h : Frame s s' sp ws) {p : UInt64}
    (hp : sp.toNat ≤ p.toNat) (hw : ∀ w ∈ ws, p.toNat + 1 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ p.toNat) :
    s'.mem p = s.mem p :=
  h p hp fun w hin => by have := hw w hin; omega

theorem Frame.read64 {s s' : SvmState} {sp : UInt64} {ws : List (UInt64 × Nat)} (h : Frame s s' sp ws) {p : UInt64}
    (hp : sp.toNat ≤ p.toNat) (hn : p.toNat + 8 ≤ 2 ^ 64)
    (hw : ∀ w ∈ ws, p.toNat + 8 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ p.toNat) : s'.readU64 p = s.readU64 p :=
  readU64_congr fun k hk => by
    have hk' : k.toNat < 8 := by simpa using UInt64.lt_iff_toNat_lt.mp hk
    have e : (p + k).toNat = p.toNat + k.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact h _ (by omega) fun w hin => by have := hw w hin; omega

theorem Frame.bytesAt {s s' : SvmState} {sp : UInt64} {ws : List (UInt64 × Nat)} (h : Frame s s' sp ws) {p : UInt64}
    {n : Nat} (hp : sp.toNat ≤ p.toNat) (hn : p.toNat + n ≤ 2 ^ 64)
    (hw : ∀ w ∈ ws, p.toNat + n ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ p.toNat) :
    Kit.bytesAt s'.mem p n = Kit.bytesAt s.mem p n :=
  bytesAt_congr (h.bytes hp hn hw)

theorem Frame.key {s s' : SvmState} {sp : UInt64} {ws : List (UInt64 × Nat)} (h : Frame s s' sp ws) {p : UInt64}
    (hp : sp.toNat ≤ p.toNat) (hn : p.toNat + 32 ≤ 2 ^ 64)
    (hw : ∀ w ∈ ws, p.toNat + 32 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ p.toNat) : Kit.key s' p = Kit.key s p := by
  have r : ∀ o : UInt64, o.toNat ≤ 24 → s'.readU64 (p + o) = s.readU64 (p + o) := fun o ho => by
    have e : (p + o).toNat = p.toNat + o.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact h.read64 (by omega) (by omega) fun w hin => by have := hw w hin; omega
  have r0 := r 0 (by decide); rw [UInt64.add_zero] at r0
  unfold Kit.key; rw [r0, r 8 (by decide), r 16 (by decide), r 24 (by decide)]

/-- The side condition of a read through a frame with a literal list of ranges: one address fact per range. -/
macro "ranges" : tactic => `(tactic| (
  simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  repeat' apply And.intro
  all_goals addr))

end LeanFarms
