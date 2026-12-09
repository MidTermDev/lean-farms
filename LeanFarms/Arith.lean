/-!
# The farm's reward arithmetic, on natural numbers

`accrueSpec` is what the program's `accrue` computes, without the 64-bit bounds; `earnedSpec` what `settle`
adds. The lemmas here are the whole of the argument that rewards are never handed out beyond what the schedule
released: every rounding is down for the stakers and up for the vault.
-/

namespace LeanFarms

/-- The schedule brought up to slot `now`: the new `(last, acc, carry)`. -/
def accrueSpec (rate endSlot scale last acc carry total now : Nat) : Nat × Nat × Nat :=
  if min now endSlot ≤ last then (last, acc, carry)
  else if total = 0 then (min now endSlot, acc, carry)
  else
    (min now endSlot, acc + (carry + rate * (min now endSlot - last)) * scale / total,
      carry + rate * (min now endSlot - last) -
        ((carry + rate * (min now endSlot - last)) * scale / total * total + scale - 1) / scale)

/-- `⌈x / S⌉ ≤ r` when `x ≤ r * S`. -/
theorem ceil_le {x S r : Nat} (hS : 0 < S) (h : x ≤ r * S) : (x + S - 1) / S ≤ r := by
  have : (x + S - 1) / S < r + 1 := (Nat.div_lt_iff_lt_mul hS).mpr (by rw [Nat.add_mul]; omega)
  omega

/-- `x ≤ ⌈x / S⌉ * S`. -/
theorem le_ceil_mul (x : Nat) {S : Nat} (hS : 0 < S) : x ≤ (x + S - 1) / S * S := by
  have := Nat.lt_div_mul_add (a := x + S - 1) hS
  omega

theorem accrueSpec_last (rate endSlot scale last acc carry total now : Nat) :
    (accrueSpec rate endSlot scale last acc carry total now).1 = max last (min now endSlot) := by
  unfold accrueSpec
  split
  · simp only; omega
  · split <;> (simp only; omega)

theorem accrueSpec_acc_le (rate endSlot scale last acc carry total now : Nat) :
    acc ≤ (accrueSpec rate endSlot scale last acc carry total now).2.1 := by
  unfold accrueSpec
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.le_add_right _ _

/-- A slot at or before `last` changes nothing. -/
theorem accrueSpec_past {rate endSlot scale last acc carry total now : Nat} (h : min now endSlot ≤ last) :
    accrueSpec rate endSlot scale last acc carry total now = (last, acc, carry) := by
  unfold accrueSpec; simp [h]

/-- The heart of solvency: what `acc`'s rise hands to stakers holding `w ≤ total` units together, plus what is
carried on, is at most what was carried in plus what the schedule released since `last`. -/
theorem accrueSpec_budget {rate endSlot scale last acc carry total now w : Nat} (hS : 0 < scale) (hw : w ≤ total) :
    ((accrueSpec rate endSlot scale last acc carry total now).2.1 - acc) * w +
        scale * (accrueSpec rate endSlot scale last acc carry total now).2.2 ≤
      scale * carry + scale * (rate * ((accrueSpec rate endSlot scale last acc carry total now).1 - last)) := by
  unfold accrueSpec
  split
  · simp
  · split
    · simp
    · rename_i ht htot
      simp only
      generalize hr : carry + rate * (min now endSlot - last) = r
      generalize hinc : r * scale / total = inc
      have h1 : inc * total ≤ r * scale := by rw [← hinc]; exact Nat.div_mul_le_self _ _
      have hused : (inc * total + scale - 1) / scale ≤ r := ceil_le hS h1
      have h2 : inc * total ≤ (inc * total + scale - 1) / scale * scale := le_ceil_mul _ hS
      generalize (inc * total + scale - 1) / scale = used at hused h2
      have h3 : inc * w ≤ inc * total := Nat.mul_le_mul_left _ hw
      have e1 : acc + inc - acc = inc := by omega
      rw [e1, Nat.mul_sub, ← Nat.mul_add, hr]
      have h4 : scale * used ≤ scale * r := Nat.mul_le_mul_left _ hused
      have h5 : used * scale = scale * used := Nat.mul_comm _ _
      omega

/-- With somebody staked, `acc`'s rise alone is covered too (the case `w = 1`); with nobody, nothing rises. -/
theorem accrueSpec_budget_acc {rate endSlot scale last acc carry total now : Nat} (hS : 0 < scale) :
    ((accrueSpec rate endSlot scale last acc carry total now).2.1 - acc) +
        scale * (accrueSpec rate endSlot scale last acc carry total now).2.2 ≤
      scale * carry + scale * (rate * ((accrueSpec rate endSlot scale last acc carry total now).1 - last)) := by
  rcases Nat.eq_zero_or_pos total with h0 | hpos
  · subst h0
    unfold accrueSpec
    split <;> simp
  · have := accrueSpec_budget (rate := rate) (endSlot := endSlot) (last := last) (acc := acc) (carry := carry)
      (now := now) hS (w := 1) hpos
    rwa [Nat.mul_one] at this

/-- Fewer staked units make `acc` rise at least as much (an exit of others never lowers what one is owed). -/
theorem accrueSpec_acc_mono {rate endSlot scale last acc carry total total' now : Nat} (h0 : 0 < total')
    (hle : total' ≤ total) :
    (accrueSpec rate endSlot scale last acc carry total now).2.1 ≤
      (accrueSpec rate endSlot scale last acc carry total' now).2.1 := by
  unfold accrueSpec
  split
  · exact Nat.le_refl _
  · have ht : ¬ min now endSlot ≤ last := by assumption
    simp only [↓reduceIte, show total ≠ 0 by omega, show total' ≠ 0 by omega]
    exact Nat.add_le_add_left (Nat.div_le_div_left hle h0) _

/-- What a position holding `amount` since `mark` has earned at `acc`. -/
def earnedSpec (amount mark acc scale : Nat) : Nat := amount * (acc - mark) / scale

/-- A settlement never credits more than the exact share. -/
theorem earnedSpec_le (amount mark acc : Nat) {scale : Nat} :
    scale * earnedSpec amount mark acc scale ≤ amount * (acc - mark) := by
  unfold earnedSpec; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _

/-- When `acc` rises to `acc'`, a position's exact share rises by at most `amount * (acc' - acc)`. -/
theorem share_rise (amount mark : Nat) {acc acc' : Nat} :
    amount * (acc' - mark) ≤ amount * (acc - mark) + (acc' - acc) * amount := by
  rw [Nat.mul_comm (acc' - acc), ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

/-! ## Sums over positions

A position is `(amount, mark, rewards)`; `weight` is the staked sum and `claims` the exact reward claim scaled by
`scale`: `Σ scale * rewards + amount * (acc - mark)`. -/

def weight (ps : List (Nat × Nat × Nat)) : Nat := (ps.map (·.1)).sum

def claims (scale acc : Nat) (ps : List (Nat × Nat × Nat)) : Nat :=
  (ps.map fun p => scale * p.2.2 + p.1 * (acc - p.2.1)).sum

theorem claims_rise (scale : Nat) {acc acc' : Nat} (ps : List (Nat × Nat × Nat)) :
    claims scale acc' ps ≤ claims scale acc ps + (acc' - acc) * weight ps := by
  induction ps with
  | nil => simp [claims, weight]
  | cons p ps ih =>
    simp only [claims, weight, List.map_cons, List.sum_cons] at ih ⊢
    have := share_rise p.1 p.2.1 (acc := acc) (acc' := acc')
    rw [Nat.mul_add]
    omega

/-- The reward invariant survives bringing the schedule up to any slot: if the claims at `acc`, the reward paid and
the carry are within what the schedule released up to `last`, then at the new `acc` and carry they are within what it
released up to the new `last`. -/
theorem claims_accrue {rate endSlot scale start last acc carry total now paid : Nat} {ps : List (Nat × Nat × Nat)}
    (hS : 0 < scale) (hw : weight ps ≤ total) (hstart : start ≤ last)
    (h : claims scale acc ps + scale * (paid + carry) ≤ scale * (rate * (last - start))) :
    claims scale (accrueSpec rate endSlot scale last acc carry total now).2.1 ps +
        scale * (paid + (accrueSpec rate endSlot scale last acc carry total now).2.2) ≤
      scale * (rate * ((accrueSpec rate endSlot scale last acc carry total now).1 - start)) := by
  have h1 := claims_rise scale (acc := acc) (acc' := (accrueSpec rate endSlot scale last acc carry total now).2.1) ps
  have h2 := accrueSpec_budget (rate := rate) (endSlot := endSlot) (last := last) (acc := acc) (carry := carry)
    (now := now) hS hw
  have h3 : last ≤ (accrueSpec rate endSlot scale last acc carry total now).1 := by
    rw [accrueSpec_last]; omega
  generalize accrueSpec rate endSlot scale last acc carry total now = x at h1 h2 h3 ⊢
  obtain ⟨l', a', c'⟩ := x
  simp only at h1 h2 h3 ⊢
  have e : rate * (l' - start) = rate * (last - start) + rate * (l' - last) := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [e, Nat.mul_add, Nat.mul_add] at *
  omega

end LeanFarms
