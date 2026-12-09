/-!
# The farm's reward arithmetic, on natural numbers

`accrueSpec` is what the program's `accrue` computes, without the 64-bit bounds; `earnedSpec` what `settle`
adds. The lemmas here are the whole of the argument that rewards are never handed out beyond what the schedule
released: every rounding is down for the stakers and up for the vault.
-/

namespace LeanFarms

/-- The schedule brought up to slot `now`: the new `(last, acc, carry)`. `acc` is the reward per staked unit in
units of `1 / scale`; `carry` is reward released and not yet in `acc`: the program keeps none (its `scale` is
`2^64 - 1` and it passes 0), what `acc`'s rounding leaves stays in the vault. -/
def accrueSpec (rate endSlot scale last acc carry total now : Nat) : Nat × Nat × Nat :=
  if min now endSlot ≤ last then (last, acc, carry)
  else if total = 0 then (min now endSlot, acc, carry)
  else (min now endSlot, acc + (carry + rate * (min now endSlot - last)) * scale / total, 0)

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
      have h3 : inc * w ≤ inc * total := Nat.mul_le_mul_left _ hw
      have e1 : acc + inc - acc = inc := by omega
      rw [e1, Nat.mul_zero, Nat.add_zero, ← Nat.mul_add, hr, Nat.mul_comm scale r]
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

/-! ## The pace of rewards

With the program's scale `S = 2^64 - 1`, bringing the schedule up by a release of `r` reward units among `total`
staked units, and settling a position of `a ≤ S` units, gives that position at least its share `⌊a * r / total⌋`
less one unit, and at most its share plus one. -/

/-- A settlement after `acc` rose by `⌊r * S / total⌋` credits at least the share by stake, less one unit. -/
theorem earned_pace_lower {a r total S D : Nat} (hS : 0 < S) (ht : 0 < total) (ha : a ≤ S) :
    a * r / total ≤ a * (D + r * S / total) / S - a * D / S + 1 := by
  generalize hI : r * S / total = I
  have h1 : r * S < I * total + total := by rw [← hI]; exact Nat.lt_div_mul_add ht
  generalize hq : a * I / S = q
  have h3 : a * I < q * S + S := by rw [← hq]; exact Nat.lt_div_mul_add hS
  have h2 : a * r / total < q + 2 := by
    rw [Nat.div_lt_iff_lt_mul ht]
    refine Nat.lt_of_mul_lt_mul_right (a := S) ?_
    have A : a * (r * S) ≤ a * (I * total + total) := Nat.mul_le_mul_left a (Nat.le_of_lt h1)
    have B : a * I * total < (q * S + S) * total := (Nat.mul_lt_mul_right ht).mpr h3
    have C : a * total ≤ S * total := Nat.mul_le_mul_right total ha
    have e1 : a * (r * S) = a * r * S := by rw [Nat.mul_assoc]
    have e2 : a * (I * total + total) = a * I * total + a * total := by rw [Nat.mul_add, Nat.mul_assoc]
    have e3 : (q * S + S) * total = q * S * total + S * total := Nat.add_mul _ _ _
    have e4 : (q + 2) * total * S = q * S * total + 2 * (S * total) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm q total S, Nat.mul_assoc 2 total S, Nat.mul_comm total S]
    omega
  have h9 : a * D / S + q ≤ a * (D + I) / S := by
    rw [Nat.le_div_iff_mul_le hS, Nat.add_mul, Nat.mul_add, ← hq]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  omega

/-- And at most the share by stake, plus one unit. -/
theorem earned_pace_upper {a r total S D : Nat} (hS : 0 < S) (ht : 0 < total) :
    a * (D + r * S / total) / S - a * D / S ≤ a * r / total + 1 := by
  generalize hI : r * S / total = I
  have h1 : I * total ≤ r * S := by rw [← hI]; exact Nat.div_mul_le_self _ _
  -- a * I / S ≤ a * r / total
  have h2 : a * I / S ≤ a * r / total := by
    rw [Nat.le_div_iff_mul_le ht]
    have h3 : a * I / S * S ≤ a * I := Nat.div_mul_le_self _ _
    have A : a * I / S * S * total ≤ a * I * total := Nat.mul_le_mul_right total h3
    have B : a * (I * total) ≤ a * (r * S) := Nat.mul_le_mul_left a h1
    have e1 : a * I / S * total * S = a * I / S * S * total := Nat.mul_right_comm _ _ _
    have e2 : a * (I * total) = a * I * total := by rw [Nat.mul_assoc]
    have e3 : a * (r * S) = a * r * S := by rw [Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right (by omega : a * I / S * total * S ≤ a * r * S) hS
  have h4 : a * (D + I) / S ≤ a * D / S + a * I / S + 1 := by
    have x1 := Nat.lt_div_mul_add (a := a * D) hS
    have x2 := Nat.lt_div_mul_add (a := a * I) hS
    have : a * (D + I) / S < a * D / S + a * I / S + 1 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hS, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
    omega
  generalize a * r / total = g at h2 ⊢
  generalize a * I / S = h at h2 h4
  omega

/-- `⌊r * S / T⌋`, as the program computes it: from the quotient and the remainder of `r` by `T`. -/
theorem mul_div_split (r S : Nat) {T : Nat} (hT : 0 < T) : r * S / T = r / T * S + r % T * S / T := by
  have h := Nat.div_add_mod r T
  have e : r * S = T * (r / T * S) + r % T * S := by
    conv => lhs; rw [← h]
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [e, Nat.mul_add_div hT]

/-- `⌊a * (x * S + y) / S⌋`, as the program computes it: whole units and fraction apart. -/
theorem earned_split (a x y : Nat) {S : Nat} (hS : 0 < S) : a * (x * S + y) / S = a * x + a * y / S := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.add_comm]

end LeanFarms
