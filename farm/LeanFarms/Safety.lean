import LeanFarms.Steps

/-!
# The farm meets the Farm Safety Standard

`p1`, `p2`, `p3`, `p5`: slots P1, P2, P3 and P5 of the standard for the farm's source and its adapter, for every
program id, every chain that can come about and every step on any input. (`P4`, that an Exit succeeds, is in
`LeanFarms/Exit.lean`.)
-/

namespace LeanFarms

open LeanSVM Kit FarmSafety

/-! ## The standard's words, for this adapter -/

theorem isPos_iff {pid : Key} {c : Chain} {p : Key} :
    IsPos adapter pid c p ↔ PosAcc pid (c p) ∧ FarmAcc pid (c ((c p).key 8)) :=
  ⟨fun ⟨a, b, d, e⟩ => ⟨⟨a, b, d⟩, e⟩, fun ⟨⟨a, b, d⟩, e⟩ => ⟨a, b, d, e⟩⟩

/-- What a position is owed at a slot, in the invariant's words. -/
theorem owed_def (f p : Account) (slot : UInt64) :
    adapter.owed f p slot = qRew p + earnedSpec (qAmt p) (qMark p) (sched f slot).2.1 (aScale f) := rfl

/-! ## Rewards are within the budget -/

theorem mul_sum {α : Type} (S : Nat) (g : α → Nat) : ∀ l : List α, S * (l.map g).sum = (l.map fun x => S * g x).sum
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.sum_cons, Nat.mul_add, mul_sum S g l]

/-- What a farm has paid and what any of its positions are owed at any slot are together within its budget. -/
theorem owed_sum_le {pid : Key} {c : Chain} {f : Key} (I : FarmInv pid c f) (slot : UInt64) {ps : List Key}
    (hn : ps.Nodup) (hL : ∀ p ∈ ps, PosOf pid c f p) :
    aPaid (c f) + (ps.map fun p => adapter.owed (c f) (c p) slot).sum ≤ aFunded (c f) := by
  have A := I.accrued slot hn hL
  obtain ⟨-, hle⟩ := I.sched_le slot
  have h2 : aScale (c f) * (aRate (c f) * ((sched (c f) slot).1 - aStart (c f))) ≤ aScale (c f) * aFunded (c f) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h3 : aScale (c f) * (ps.map fun p => adapter.owed (c f) (c p) slot).sum ≤
      claims (aScale (c f)) (sched (c f) slot).2.1 (ps.map fun q => tri (c q)) := by
    rw [mul_sum, claims_map]
    refine sum_map_le fun q _ => ?_
    rw [owed_def, Nat.mul_add]
    exact Nat.add_le_add_left (earnedSpec_le _ _ _) _
  have h4 : aScale (c f) * (aPaid (c f) + (ps.map fun p => adapter.owed (c f) (c p) slot).sum) ≤
      aScale (c f) * aFunded (c f) := by
    rw [Nat.mul_add] at A ⊢
    omega
  exact Nat.le_of_mul_le_mul_left h4 I.scale

/-! ## P3 -/

theorem sum_map_add {α : Type} (g k : α → Nat) : ∀ l : List α,
    (l.map fun x => g x + k x).sum = (l.map g).sum + (l.map k).sum
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_map_add g k l]; omega

theorem sum_map_ite {α : Type} (P : α → Prop) [DecidablePred P] (g : α → Nat) : ∀ l : List α,
    (l.map fun x => if P x then g x else 0).sum = ((l.filter fun x => decide (P x)).map g).sum
  | [] => rfl
  | a :: l => by
    by_cases h : P a <;> simp [h, sum_map_ite P g l]

/-- Positions whose farms keep their rewards in `v`: what they are owed is within what those farms have left of
their budgets. -/
theorem group_owed {pid : Key} {c : Chain} (hi : Inv pid c) (v : Key) (slot : UInt64) : ∀ (n : Nat) (R : List Key),
    R.length ≤ n → R.Nodup → (∀ p ∈ R, PosAcc pid (c p) ∧ (c ((c p).key 8)).key 48 = v) →
    ∃ fs : List Key, fs.Nodup ∧ (∀ g ∈ fs, (IsFarm adapter pid c g ∧ (c g).key 48 = v) ∧ ∃ p ∈ R, (c p).key 8 = g) ∧
      (R.map fun p => adapter.owed (c ((c p).key 8)) (c p) slot).sum ≤ (fs.map fun g => aFunded (c g) - aPaid (c g)).sum
  | 0, R, hlen, _, _ => by
    have : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, Nat.le_refl _⟩
  | n + 1, [], _, _, _ => ⟨[], List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, Nat.le_refl _⟩
  | n + 1, p :: R', hlen, hn, hR => by
    let g := (c p).key 8
    let P : Key → Bool := fun q => decide ((c q).key 8 = g)
    have hp := hR p (List.mem_cons_self ..)
    have hg : FarmAcc pid (c g) := hi.posFarm p hp.1
    have Ig := hi.farm g hg
    -- those of the farm `g`
    have hRg : ∀ q ∈ (p :: R').filter P, PosOf pid c g q := fun q hq => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hq
      exact ⟨(hR q h1).1, by simpa [P] using h2⟩
    have bg := owed_sum_le Ig slot (hn.sublist List.filter_sublist) hRg
    have eg : (((p :: R').filter P).map fun q => adapter.owed (c ((c q).key 8)) (c q) slot).sum =
        (((p :: R').filter P).map fun q => adapter.owed (c g) (c q) slot).sum :=
      sum_map_congr fun q hq => by rw [(hRg q hq).2]
    -- the others
    have hfo : (p :: R').filter (fun q => !P q) = R'.filter (fun q => !P q) := by
      rw [List.filter_cons_of_neg (by simp [P, g])]
    have hlo : (R'.filter fun q => !P q).length ≤ n := by
      have := List.length_filter_le (fun q => !P q) R'
      simp only [List.length_cons] at hlen
      omega
    have hno : (R'.filter fun q => !P q).Nodup := (List.nodup_cons.mp hn).2.sublist List.filter_sublist
    obtain ⟨fs', hfn, hfs, hsum⟩ := group_owed hi v slot n (R'.filter fun q => !P q) hlo hno
      (fun q hq => hR q (List.mem_cons_of_mem _ (List.mem_filter.mp hq).1))
    have hgn : g ∉ fs' := fun hin => by
      obtain ⟨-, q, hq, hqg⟩ := hfs g hin
      have := (List.mem_filter.mp hq).2
      simp [P, hqg] at this
    refine ⟨g :: fs', List.nodup_cons.mpr ⟨hgn, hfn⟩, fun g' hg' => ?_, ?_⟩
    · rcases List.mem_cons.mp hg' with rfl | hin
      · exact ⟨⟨hg, hp.2⟩, p, List.mem_cons_self .., rfl⟩
      · obtain ⟨a, q, hq, hqg⟩ := hfs g' hin
        exact ⟨a, q, List.mem_cons_of_mem _ (List.mem_filter.mp hq).1, hqg⟩
    · rw [sum_filter_add P _ (p :: R'), eg, hfo]
      simp only [List.map_cons, List.sum_cons]
      have := Ig.paid_le
      omega

/-- **P3, solvency.** -/
theorem p3 : P3 (ofSource entrypoint) adapter := by
  intro pid c hr v slot ps hn hps
  have hi := inv_reach hr
  have hps' : ∀ p ∈ ps, PosAcc pid (c p) ∧ FarmAcc pid (c ((c p).key 8)) := fun p hp => isPos_iff.mp (hps p hp)
  -- the two parts of a claim
  have e : (ps.map (claimOn adapter c slot v)).sum =
      (ps.map fun p => if (c ((c p).key 8)).key 16 = v then qAmt (c p) else 0).sum +
      (ps.map fun p => if (c ((c p).key 8)).key 48 = v then adapter.owed (c ((c p).key 8)) (c p) slot else 0).sum :=
    sum_map_add _ _ ps
  rw [e, sum_map_ite, sum_map_ite]
  have hS : ∀ p ∈ ps.filter (fun p => decide ((c ((c p).key 8)).key 16 = v)),
      IsPosRec pid c p ∧ (c ((c p).key 8)).key 16 = v := fun p hp => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
    exact ⟨(hps' p h1).1, by simpa using h2⟩
  have hR : ∀ p ∈ ps.filter (fun p => decide ((c ((c p).key 8)).key 48 = v)),
      PosAcc pid (c p) ∧ (c ((c p).key 8)).key 48 = v := fun p hp => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
    exact ⟨(hps' p h1).1, by simpa using h2⟩
  obtain ⟨fs, hfn, hfs, hsum⟩ := group_owed hi v slot _ _ (Nat.le_refl _) (hn.sublist List.filter_sublist) hR
  have := hi.vault v _ fs (hn.sublist List.filter_sublist) hfn hS (fun g hg => (hfs g hg).1)
  omega

/-! ## What each kind of step touches -/

section
variable {pid : Key} {sg : Key → Prop} {slot : UInt64} {c c' : Chain}

theorem exit_touch {f p u t v A : Key} (hi : Inv pid c) (h : ExitStep pid sg c c' f p u t v A) :
    Touch pid c c' f p t v ∧ Sealed pid (c v) := by
  have hv : Sealed pid (c v) := by rw [h.vault]; exact (hi.farm f h.farm).svHeld
  exact ⟨touch_of h.farm.2.1 h.farm' h.pos.2.1 (h.pos'.2.1.trans h.pos.2.1) h.tokLen hv.1.le (Or.inr h.move) h.rest, hv⟩

theorem claim_touch {f p u t v A : Key} (hi : Inv pid c) (h : ClaimStep pid sg slot c c' f p u t v A) :
    Touch pid c c' f p t v ∧ Sealed pid (c v) := by
  have hv : Sealed pid (c v) := by rw [h.vault]; exact (hi.farm f h.farm).rvHeld
  exact ⟨touch_of h.farm.2.1 h.farm' h.pos.2.1 (h.pos'.2.1.trans h.pos.2.1) h.tokLen hv.1.le (Or.inr h.move) h.rest, hv⟩

theorem stake_touch {f p u t v : Key} {amt : Nat} (hi : Inv pid c) (h : StakeStep pid sg slot c c' f p u t v amt) :
    Touch pid c c' f p t v ∧ Sealed pid (c v) ∧ ¬ Held pid (c t) := by
  have hv : Sealed pid (c v) := by rw [h.vault]; exact (hi.farm f h.farm).svHeld
  exact ⟨touch_of h.farm.2.1 h.farm' h.posAcc.2 h.pos'.1.2.1 h.tokLen hv.1.le (Or.inl h.move) h.rest, hv,
    fun hh => h.userKey ((h.move.owner (le72 h.tokLen)) ▸ hh.2)⟩

theorem open_touch {f u t v sv A : Key} (h : OpenStep pid sg slot c c' f u t v sv A) :
    Touch pid c c' f f t v ∧ Sealed pid (c v) ∧ ¬ Held pid (c t) := by
  have hv : Sealed pid (c v) := held_of_vault h.rewardVault ⟨_, h.pda⟩
  exact ⟨touch_open h.wasNew.2.1 h.farm'.1.2.1 h.tokLen hv.1.le h.move h.rest, hv,
    fun hh => h.funder.2 ((h.move.owner (le72 h.tokLen)) ▸ hh.2)⟩

/-- A token account the program holds stays one, in every step; and one without delegate and close authority
stays without. -/
theorem step_held (hi : Inv pid c) (h : FarmStep pid sg slot c c') {k : Key} (hk : Held pid (c k)) :
    Held pid (c' k) ∧ tokenMint (c' k) = tokenMint (c k) ∧ (Sealed pid (c k) → Sealed pid (c' k)) := by
  cases h with
  | openFarm h => exact ⟨((open_touch h).1.heldW k hk).1, ((open_touch h).1.heldW k hk).2,
      fun hs => ((open_touch h).1.held k hs).1⟩
  | stake h => exact ⟨((stake_touch hi h).1.heldW k hk).1, ((stake_touch hi h).1.heldW k hk).2,
      fun hs => ((stake_touch hi h).1.held k hs).1⟩
  | claim h => exact ⟨((claim_touch hi h).1.heldW k hk).1, ((claim_touch hi h).1.heldW k hk).2,
      fun hs => ((claim_touch hi h).1.held k hs).1⟩
  | exit h => exact ⟨((exit_touch hi h).1.heldW k hk).1, ((exit_touch hi h).1.heldW k hk).2,
      fun hs => ((exit_touch hi h).1.held k hs).1⟩

/-- A token account the program holds loses tokens only as the vault of an Exit or of a Claim. -/
theorem held_decrease (hi : Inv pid c) (h : FarmStep pid sg slot c c') {v0 : Key} (hh : Held pid (c v0))
    (hlt : tokenAmount (c' v0) < tokenAmount (c v0)) :
    (∃ f p u t A, ExitStep pid sg c c' f p u t v0 A) ∨ (∃ f p u t A, ClaimStep pid sg slot c c' f p u t v0 A) := by
  have l165 : 165 ≤ (c v0).len := hh.1.le
  cases h with
  | @openFarm f u t v sv A h =>
    obtain ⟨T, -, nt⟩ := open_touch h
    by_cases e1 : v0 = t
    · exact absurd (e1 ▸ hh) nt
    by_cases e2 : v0 = v
    · have := h.move.gave (le72 (e2 ▸ l165)); rw [← e2] at this; omega
    · have := T.amount v0 e1 e2 l165; omega
  | @stake f p u t v amt h =>
    obtain ⟨T, -, nt⟩ := stake_touch hi h
    by_cases e1 : v0 = t
    · exact absurd (e1 ▸ hh) nt
    by_cases e2 : v0 = v
    · have := h.move.gave (le72 (e2 ▸ l165)); rw [← e2] at this; omega
    · have := T.amount v0 e1 e2 l165; omega
  | @claim f p u t v A h =>
    obtain ⟨T, -⟩ := claim_touch hi h
    by_cases e2 : v0 = v
    · exact Or.inr ⟨f, p, u, t, A, e2 ▸ h⟩
    by_cases e1 : v0 = t
    · have := h.move.gave (le72 (e1 ▸ l165)); rw [← e1] at this; omega
    · have := T.amount v0 e1 e2 l165; omega
  | @exit f p u t v A h =>
    obtain ⟨T, -⟩ := exit_touch hi h
    by_cases e2 : v0 = v
    · exact Or.inl ⟨f, p, u, t, A, e2 ▸ h⟩
    by_cases e1 : v0 = t
    · have := h.move.gave (le72 (e1 ▸ l165)); rw [← e1] at this; omega
    · have := T.amount v0 e1 e2 l165; omega

/-- Any other token account loses tokens only as the source of a Stake or of an Open. -/
theorem other_decrease (hi : Inv pid c) (h : FarmStep pid sg slot c c') {t0 : Key} (ht : IsToken (c t0))
    (hn : ¬ Held pid (c t0)) (hlt : tokenAmount (c' t0) < tokenAmount (c t0)) :
    (∃ f p u v amt, StakeStep pid sg slot c c' f p u t0 v amt) ∨ (∃ f u v sv A, OpenStep pid sg slot c c' f u t0 v sv A) := by
  have l165 : 165 ≤ (c t0).len := ht.le
  cases h with
  | @openFarm f u t v sv A h =>
    obtain ⟨T, hv, -⟩ := open_touch h
    by_cases e1 : t0 = t
    · exact Or.inr ⟨f, u, v, sv, A, e1 ▸ h⟩
    by_cases e2 : t0 = v
    · exact absurd (e2 ▸ hv.held) hn
    · have := T.amount t0 e1 e2 l165; omega
  | @stake f p u t v amt h =>
    obtain ⟨T, hv, -⟩ := stake_touch hi h
    by_cases e1 : t0 = t
    · exact Or.inl ⟨f, p, u, v, amt, e1 ▸ h⟩
    by_cases e2 : t0 = v
    · exact absurd (e2 ▸ hv.held) hn
    · have := T.amount t0 e1 e2 l165; omega
  | @claim f p u t v A h =>
    obtain ⟨T, hv⟩ := claim_touch hi h
    by_cases e2 : t0 = v
    · exact absurd (e2 ▸ hv.held) hn
    by_cases e1 : t0 = t
    · have := h.move.gave (le72 (e1 ▸ l165)); rw [← e1] at this; omega
    · have := T.amount t0 e1 e2 l165; omega
  | @exit f p u t v A h =>
    obtain ⟨T, hv⟩ := exit_touch hi h
    by_cases e2 : t0 = v
    · exact absurd (e2 ▸ hv.held) hn
    by_cases e1 : t0 = t
    · have := h.move.gave (le72 (e1 ▸ l165)); rw [← e1] at this; omega
    · have := T.amount t0 e1 e2 l165; omega

end

/-! ## The schedule after a step -/

/-- A farm just brought up to `slot` is not moved by bringing it up to `slot` again. -/
theorem sched_idem {a b : Account} (slot : UInt64) (he : aEnd b = aEnd a) (hl : aLast b = (sched a slot).1)
    (hacc : aAcc b = (sched a slot).2.1) : (sched b slot).2.1 = (sched a slot).2.1 := by
  have e : (sched a slot).1 = max (aLast a) (min slot.toNat (aEnd a)) := accrueSpec_last ..
  show (accrueSpec (aRate b) (aEnd b) (aScale b) (aLast b) (aAcc b) (aCarry b) (aTotal b) slot.toNat).2.1 = _
  rw [accrueSpec_past (by rw [hl, he, e]; omega)]
  exact hacc

theorem sched_congr {a b : Account} (E : FarmEq a b) (slot : UInt64) : sched a slot = sched b slot := by
  show accrueSpec (aRate a) (aEnd a) (aScale a) (aLast a) (aAcc a) (aCarry a) (aTotal a) slot.toNat =
    accrueSpec (aRate b) (aEnd b) (aScale b) (aLast b) (aAcc b) (aCarry b) (aTotal b) slot.toNat
  rw [E.rate, E.end_, E.scale, E.last, E.acc, E.carry, E.total]

theorem earnedSpec_mono (a m S : Nat) {acc acc' : Nat} (h : acc ≤ acc') : earnedSpec a m acc S ≤ earnedSpec a m acc' S :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _))

theorem earnedSpec_self (a m S : Nat) : earnedSpec a m m S = 0 := by
  unfold earnedSpec; rw [Nat.sub_self, Nat.mul_zero, Nat.zero_div]

/-! ## P2 -/

/-- **P2, custody.** -/
theorem p2 : P2 (ofSource entrypoint) adapter := by
  intro pid c c' sg slot hr hs
  have hi := inv_reach hr
  have hstep := lift hs
  refine ⟨fun v hv => step_held hi hstep hv, fun v hv hlt => ?_, fun t0 ht hn hlt => ?_⟩
  · rcases held_decrease hi hstep hv hlt with ⟨f, p, u, t, A, h⟩ | ⟨f, p, u, t, A, h⟩
    · -- an Exit: the position's stake leaves its stake vault
      have If := hi.farm f h.farm
      have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
      have lp' : (c' p).len = 104 := h.pos'.2.1.trans h.pos.2.1
      have c1 : (c ((c p).key 8)).key 16 = v := by rw [h.posFarm]; exact h.vault.symm
      have c2 : ¬ (c ((c p).key 8)).key 48 = v := by rw [h.posFarm, h.vault]; exact fun e => If.vaultsNe e.symm
      have k8 : (c' p).key 8 = (c p).key 8 := h.pos'.fkey lp' 8
      have d1 : (c' ((c' p).key 8)).key 16 = v := by rw [k8, h.posFarm, h.farm'.fkey lf' 16]; exact h.vault.symm
      have d2 : ¬ (c' ((c' p).key 8)).key 48 = v := by
        rw [k8, h.posFarm, h.farm'.fkey lf' 48, h.vault]; exact fun e => If.vaultsNe e.symm
      have z : ((c' p).u64 72).toNat = 0 := by rw [h.amount']; rfl
      obtain ⟨-, bal'⟩ := h.move.took (le72 hv.1.le)
      refine ⟨p, isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩, by
        show sg ((c p).key 40); rw [h.posOwner]; exact h.signed, ?_⟩
      show _ + ((if (c' ((c' p).key 8)).key 16 = v then ((c' p).u64 72).toNat else 0) +
          (if (c' ((c' p).key 8)).key 48 = v then adapter.owed (c' ((c' p).key 8)) (c' p) slot else 0)) ≤
        (if (c ((c p).key 8)).key 16 = v then ((c p).u64 72).toNat else 0) +
          (if (c ((c p).key 8)).key 48 = v then adapter.owed (c ((c p).key 8)) (c p) slot else 0)
      simp only [c1, c2, d1, d2, ↓reduceIte, z, bal']
      omega
    · -- a Claim: what the position is owed leaves its reward vault
      have If := hi.farm f h.farm
      have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
      have lp' : (c' p).len = 104 := h.pos'.2.1.trans h.pos.2.1
      have c1 : ¬ (c ((c p).key 8)).key 16 = v := by rw [h.posFarm, h.vault]; exact If.vaultsNe
      have c2 : (c ((c p).key 8)).key 48 = v := by rw [h.posFarm]; exact h.vault.symm
      have k8 : (c' p).key 8 = (c p).key 8 := h.pos'.fkey lp' 8
      have d1 : ¬ (c' ((c' p).key 8)).key 16 = v := by
        rw [k8, h.posFarm, h.farm'.fkey lf' 16, h.vault]; exact If.vaultsNe
      have d2 : (c' ((c' p).key 8)).key 48 = v := by rw [k8, h.posFarm, h.farm'.fkey lf' 48]; exact h.vault.symm
      have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
      have o' : adapter.owed (c' ((c' p).key 8)) (c' p) slot = 0 := by
        rw [k8, h.posFarm, owed_def, sched_idem slot eEnd h.last' h.acc']
        have e1 : qRew (c' p) = 0 := by unfold qRew; rw [h.rewards']; rfl
        have e2 : qMark (c' p) = (sched (c f) slot).2.1 := h.mark'
        rw [e1, e2, earnedSpec_self]
      obtain ⟨hle, bal'⟩ := h.move.took (le72 hv.1.le)
      refine ⟨p, isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩, by
        show sg ((c p).key 40); rw [h.posOwner]; exact h.signed, ?_⟩
      show _ + ((if (c' ((c' p).key 8)).key 16 = v then ((c' p).u64 72).toNat else 0) +
          (if (c' ((c' p).key 8)).key 48 = v then adapter.owed (c' ((c' p).key 8)) (c' p) slot else 0)) ≤
        (if (c ((c p).key 8)).key 16 = v then ((c p).u64 72).toNat else 0) +
          (if (c ((c p).key 8)).key 48 = v then adapter.owed (c ((c p).key 8)) (c p) slot else 0)
      simp only [c1, c2, d1, d2, ↓reduceIte, o', bal']
      rw [h.posFarm]
      omega
  · rcases other_decrease hi hstep ht hn hlt with ⟨f, p, u, v, amt, h⟩ | ⟨f, u, v, sv, A, h⟩
    · -- a Stake: what leaves the user's account arrives in the stake vault and is added to the position
      obtain ⟨T, hv, -⟩ := stake_touch hi h
      have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
      obtain ⟨hle, bal'⟩ := h.move.took (le72 h.tokLen)
      have gave := h.move.gave (le72 hv.1.le)
      have hF' : FarmAcc pid (c' f) := (farmAcc_iff h.farm').mpr h.farm
      refine ⟨v, (T.held v hv).1, by rw [gave, bal']; omega, Or.inl ⟨p, isPos_iff.mpr ⟨h.pos'.1, by
        rw [h.pos'.2.1]; exact hF'⟩, by show sg ((c' p).key 40); rw [h.pos'.2.2]; exact h.signed, by
        show (c' ((c' p).key 8)).key 16 = v
        rw [h.pos'.2.1, h.farm'.fkey lf' 16]; exact h.vault.symm, fun hpos => ?_, fun hnpos => ?_⟩⟩
      · have hne : (c p).u64 0 ≠ 0 := (isPos_iff.mp hpos).1.2.2 ▸ posMagic_ne
        have e : (priorOf (c p)).1 = ((c p).u64 72).toNat := by unfold priorOf; simp [hne]
        show ((c' p).u64 72).toNat = ((c p).u64 72).toNat + _
        rw [h.amount', e, bal']; omega
      · have e : (priorOf (c p)).1 = 0 := by
          rcases h.posCase with h0 | ⟨hm, hfk, -⟩
          · unfold priorOf; simp [h0]
          · exact absurd (isPos_iff.mpr ⟨⟨h.posAcc.1, h.posAcc.2, hm⟩, by rw [hfk]; exact h.farm⟩) hnpos
        show ((c' p).u64 72).toNat = _
        rw [h.amount', e, bal']; omega
    · -- an Open: what leaves the funder's account is the new farm's budget, in its reward vault
      obtain ⟨T, hv, -⟩ := open_touch h
      obtain ⟨hle, bal'⟩ := h.move.took (le72 h.tokLen)
      have gave := h.move.gave (le72 hv.1.le)
      have notF : ¬ FarmAcc pid (c f) := fun hf => farmMagic_ne (hf.2.2.symm.trans h.wasNew.2.2)
      exact ⟨v, (T.held v hv).1, by rw [gave, bal']; omega,
        Or.inr ⟨f, notF, h.farm'.1, h.farm'.2.2, by rw [bal']; omega⟩⟩

/-! ## P5 -/

section
variable {pid : Key} {sg : Key → Prop} {slot : UInt64} {c c' : Chain}

/-- What a step leaves of every farm: the same account but for bytes from 112 on (its state). -/
theorem step_farm (hi : Inv pid c) (h : FarmStep pid sg slot c c') {g : Key} (hg : FarmAcc pid (c g)) :
    ∃ rs, SameExcept (c' g) (c g) rs ∧ ∀ r ∈ rs, 112 ≤ r.1 := by
  have same : ∀ {f p t v : Key}, Touch pid c c' f p t v → g ≠ f → ∃ rs, SameExcept (c' g) (c g) rs ∧ ∀ r ∈ rs, 112 ≤ r.1 :=
    fun T hne => ⟨[], SameExcept.of_same (T.farmSame g hg hne) [], fun _ hr => (List.not_mem_nil hr).elim⟩
  cases h with
  | @openFarm f u t v sv A h =>
    exact same (open_touch h).1 (fun e => farmMagic_ne ((e ▸ hg).2.2.symm.trans h.wasNew.2.2))
  | @stake f p u t v amt h =>
    by_cases e : g = f
    · rw [e]; exact ⟨_, h.farm', by decide⟩
    · exact same (stake_touch hi h).1 e
  | @claim f p u t v A h =>
    by_cases e : g = f
    · rw [e]; exact ⟨_, h.farm', by decide⟩
    · exact same (claim_touch hi h).1 e
  | @exit f p u t v A h =>
    by_cases e : g = f
    · rw [e]; exact ⟨_, h.farm', by decide⟩
    · exact same (exit_touch hi h).1 e

/-- So a farm stays a farm with the same vaults, budget and parameters. -/
theorem farm_frozen {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs) (hrs : ∀ r ∈ rs, 112 ≤ r.1)
    (hb : FarmAcc pid b) :
    FarmAcc pid a ∧ a.key 16 = b.key 16 ∧ a.key 48 = b.key 48 ∧ adapter.funded a = adapter.funded b ∧
    (∀ r ∈ adapter.params, ∀ i : UInt64, i < r.2 → a.data (r.1 + i) = b.data (r.1 + i)) ∧
    a.u8 8 = b.u8 8 ∧ aScale a = aScale b ∧ aRate a = aRate b ∧ aEnd a = aEnd b := by
  have la : a.len = 152 := h.2.1.trans hb.2.1
  have r : ∀ (o : UInt64) (n : Nat), o.toNat + n ≤ 112 → ∀ r ∈ rs, o.toNat + n ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat :=
    fun o n ho r' hr => Or.inl (Nat.le_trans ho (hrs r' hr))
  have e80 := h.f64 la 80 (by decide) (r _ _ (by decide))
  have e88 := h.f64 la 88 (by decide) (r _ _ (by decide))
  have e96 := h.f64 la 96 (by decide) (r _ _ (by decide))
  have e104 := h.f64 la 104 (by decide) (r _ _ (by decide))
  refine ⟨(farmAcc_iff h (r _ _ (by decide))).mpr hb, h.fkey la 16 (by decide) (r _ _ (by decide)),
    h.fkey la 48 (by decide) (r _ _ (by decide)), ?_, fun r' hr' i hi => ?_, h.f8 la 8 (by decide) (r _ _ (by decide)),
    ?_, ?_, ?_⟩
  · show (a.u64 80).toNat * ((a.u64 96).toNat - (a.u64 88).toNat) = (b.u64 80).toNat * ((b.u64 96).toNat - (b.u64 88).toNat)
    rw [e80, e88, e96]
  · have e : r' = (8, 104) := List.mem_singleton.mp hr'
    subst e
    show a.data (8 + i) = b.data (8 + i)
    have hi' : i.toNat < 104 := UInt64.lt_iff_toNat_lt.mp hi
    have e8 : ((8 : UInt64) + i).toNat = 8 + i.toNat := by rw [UInt64.toNat_add]; simp; omega
    exact h.2.2 _ (UInt64.lt_iff_toNat_lt.mpr (by rw [la, e8]; simp; omega)) fun r'' hr'' => by
      have := hrs r'' hr''; omega
  · rfl
  · unfold aRate; rw [e80]
  · unfold aEnd; rw [e96]

end

/-- **P5, rewards bounded by what was funded.** -/
theorem p5 : P5 (ofSource entrypoint) adapter := by
  intro pid
  refine ⟨fun c hr f slot ps hf hn hps => ?_, fun c c' sg slot hr hs => ?_⟩
  · have I := (inv_reach hr).farm f hf
    have hL : ∀ p ∈ ps, PosOf pid c f p := fun p hp => ⟨(isPos_iff.mp (hps p hp).1).1, (hps p hp).2⟩
    have e : (ps.map (owedTo adapter c slot)).sum = (ps.map fun p => adapter.owed (c f) (c p) slot).sum :=
      sum_map_congr fun p hp => by
        show adapter.owed (c ((c p).key 8)) (c p) slot = _
        rw [(hL p hp).2]
    rw [e]
    exact owed_sum_le I slot hn hL
  · have hi := inv_reach hr
    have hstep := lift hs
    refine ⟨fun f0 hn0 hf0 => ?_, fun f0 hf0 => ?_, fun v hv hlt => ?_⟩
    · -- only an Open makes a farm
      have old : ∀ {f p t v : Key}, Touch pid c c' f p t v → FarmAcc pid (c' f) → FarmAcc pid (c f) → False :=
        @fun f _ _ _ T h1 h2 => by
          by_cases e : f0 = f
          · exact hn0 (e ▸ h2)
          · exact hn0 ((T.farmAcc f0 e).mp hf0)
      cases hstep with
      | @openFarm f u t v sv A h =>
        obtain ⟨T, hv, -⟩ := open_touch h
        by_cases e : f0 = f
        · rw [e]
          have z : adapter.paid (c' f) = 0 := by show ((c' f).u64 144).toNat = 0; rw [h.zero'.2.2.2]; rfl
          have rv : rewardVault adapter c' f = v := h.farm'.2.2
          rw [rv]
          exact ⟨z, (T.held v hv).1, h.move.gave (le72 hv.1.le)⟩
        · exact absurd ((T.farmAcc f0 e).mp hf0) hn0
      | @stake f p u t v amt h => exact (old (stake_touch hi h).1 ((farmAcc_iff h.farm').mpr h.farm) h.farm).elim
      | @claim f p u t v A h => exact (old (claim_touch hi h).1 ((farmAcc_iff h.farm').mpr h.farm) h.farm).elim
      | @exit f p u t v A h => exact (old (exit_touch hi h).1 ((farmAcc_iff h.farm').mpr h.farm) h.farm).elim
    · -- `paid` never goes down
      show aPaid (c f0) ≤ aPaid (c' f0)
      have same : ∀ {f p t v : Key}, Touch pid c c' f p t v → f0 ≠ f → aPaid (c f0) ≤ aPaid (c' f0) :=
        fun T hne => Nat.le_of_eq (T.farmEq f0 hf0 hne).paid.symm
      cases hstep with
      | @openFarm f u t v sv A h =>
        exact same (open_touch h).1 (fun e => farmMagic_ne ((e ▸ hf0).2.2.symm.trans h.wasNew.2.2))
      | @stake f p u t v amt h =>
        by_cases e : f0 = f
        · rw [e]; unfold aPaid; rw [h.farm'.f64 (h.farm'.2.1.trans h.farm.2.1) 144]; exact Nat.le_refl _
        · exact same (stake_touch hi h).1 e
      | @claim f p u t v A h =>
        by_cases e : f0 = f
        · rw [e]; have : aPaid (c' f) = aPaid (c f) + adapter.owed (c f) (c p) slot := h.paid'; omega
        · exact same (claim_touch hi h).1 e
      | @exit f p u t v A h =>
        by_cases e : f0 = f
        · rw [e]; unfold aPaid; rw [h.farm'.f64 (h.farm'.2.1.trans h.farm.2.1) 144]; exact Nat.le_refl _
        · exact same (exit_touch hi h).1 e
    · rcases held_decrease hi hstep hv hlt with ⟨f, p, u, t, A, h⟩ | ⟨f, p, u, t, A, h⟩
      · obtain ⟨hle, bal'⟩ := h.move.took (le72 hv.1.le)
        have z : ((c' p).u64 72).toNat = 0 := by rw [h.amount']; rfl
        refine ⟨p, isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩, Or.inl ⟨?_, ?_⟩⟩
        · show (c ((c p).key 8)).key 16 = v
          rw [h.posFarm]; exact h.vault.symm
        · show ((c p).u64 72).toNat = ((c' p).u64 72).toNat + _
          rw [z, bal']; omega
      · obtain ⟨hle, bal'⟩ := h.move.took (le72 hv.1.le)
        refine ⟨p, isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩, Or.inr ⟨?_, ?_⟩⟩
        · show (c ((c p).key 8)).key 48 = v
          rw [h.posFarm]; exact h.vault.symm
        · show ((c' ((c p).key 8)).u64 144).toNat = ((c ((c p).key 8)).u64 144).toNat + _
          rw [h.posFarm, h.paid', bal']; omega

/-! ## P1 -/

section
variable {pid : Key} {sg : Key → Prop} {slot : UInt64} {c c' : Chain}

/-- A position whose owner did not sign is the same account after the step. -/
theorem step_pos (hi : Inv pid c) (h : FarmStep pid sg slot c c') {q : Key} (hq : PosAcc pid (c q))
    (hns : ¬ sg ((c q).key 40)) : (c' q).Same (c q) := by
  cases h with
  | @openFarm f u t v sv A h =>
    exact (open_touch h).1.posSame q hq (fun e => by
      have := hq.2.1; rw [e, h.wasNew.2.1] at this; exact absurd this (by decide))
  | @stake f p u t v amt h =>
    refine (stake_touch hi h).1.posSame q hq (fun e => ?_)
    rcases h.posCase with h0 | ⟨-, -, ho⟩
    · exact posMagic_ne ((e ▸ hq).2.2.symm.trans h0)
    · exact hns (by rw [e, ho]; exact h.signed)
  | @claim f p u t v A h =>
    exact (claim_touch hi h).1.posSame q hq (fun e => hns (by rw [e, h.posOwner]; exact h.signed))
  | @exit f p u t v A h =>
    exact (exit_touch hi h).1.posSame q hq (fun e => hns (by rw [e, h.posOwner]; exact h.signed))

/-- For a position whose owner did not sign, its farm's `acc` at the step's slot is no lower after the step (or
the position has no stake). -/
theorem step_acc (hi : Inv pid c) (h : FarmStep pid sg slot c c') {g q : Key} (hg : FarmAcc pid (c g))
    (hq : PosOf pid c g q) (hns : ¬ sg ((c q).key 40)) :
    qAmt (c q) = 0 ∨ (sched (c g) slot).2.1 ≤ (sched (c' g) slot).2.1 := by
  have same : ∀ {f p t v : Key}, Touch pid c c' f p t v → g ≠ f →
      qAmt (c q) = 0 ∨ (sched (c g) slot).2.1 ≤ (sched (c' g) slot).2.1 :=
    fun T hne => Or.inr (Nat.le_of_eq (by rw [sched_congr (T.farmEq g hg hne) slot]))
  cases h with
  | @openFarm f u t v sv A h =>
    exact same (open_touch h).1 (fun e => farmMagic_ne ((e ▸ hg).2.2.symm.trans h.wasNew.2.2))
  | @stake f p u t v amt h =>
    by_cases e : g = f
    · rw [e]
      have eEnd : aEnd (c' f) = aEnd (c f) := by
        unfold aEnd; rw [h.farm'.f64 (h.farm'.2.1.trans h.farm.2.1) 96]
      exact Or.inr (Nat.le_of_eq (sched_idem slot eEnd h.last' h.acc').symm)
    · exact same (stake_touch hi h).1 e
  | @claim f p u t v A h =>
    by_cases e : g = f
    · rw [e]
      have eEnd : aEnd (c' f) = aEnd (c f) := by
        unfold aEnd; rw [h.farm'.f64 (h.farm'.2.1.trans h.farm.2.1) 96]
      exact Or.inr (Nat.le_of_eq (sched_idem slot eEnd h.last' h.acc').symm)
    · exact same (claim_touch hi h).1 e
  | @exit f p u t v A h =>
    by_cases e : g = f
    · rw [e] at hq ⊢
      have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
      have If := hi.farm f h.farm
      have hqp : q ≠ p := fun e => hns (by rw [e, h.posOwner]; exact h.signed)
      have eTot : aTotal (c' f) = aTotal (c f) - qAmt (c p) := h.total'
      have hle : qAmt (c p) ≤ aTotal (c f) := h.le
      by_cases h0 : 0 < aTotal (c' f)
      · refine Or.inr ?_
        show (accrueSpec (aRate (c f)) (aEnd (c f)) (aScale (c f)) (aLast (c f)) (aAcc (c f)) (aCarry (c f))
            (aTotal (c f)) slot.toNat).2.1 ≤
          (accrueSpec (aRate (c' f)) (aEnd (c' f)) (aScale (c' f)) (aLast (c' f)) (aAcc (c' f)) (aCarry (c' f))
            (aTotal (c' f)) slot.toNat).2.1
        have e1 : aRate (c' f) = aRate (c f) := by unfold aRate; rw [h.farm'.f64 lf' 80]
        have e2 : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
        have e3 : aScale (c' f) = aScale (c f) := rfl
        have e4 : aLast (c' f) = aLast (c f) := by unfold aLast; rw [h.farm'.f64 lf' 112]
        have e5 : aAcc (c' f) = aAcc (c f) := by unfold aAcc accN; rw [h.farm'.f64 lf' 120, h.farm'.f64 lf' 128]
        have e6 : aCarry (c' f) = aCarry (c f) := rfl
        rw [e1, e2, e3, e4, e5, e6]
        exact accrueSpec_acc_mono h0 (by omega)
      · refine Or.inl ?_
        have := If.staked [q, p] (List.nodup_cons.mpr ⟨by simpa using hqp, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)
          (fun k hk => by
            rcases List.mem_cons.mp hk with rfl | hk'
            · exact hq
            · rw [List.mem_singleton.mp hk']; exact ⟨h.pos, h.posFarm⟩)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
        omega
    · exact same (exit_touch hi h).1 e

end

/-- **P1, no admin path.** -/
theorem p1 : P1 (ofSource entrypoint) adapter := by
  intro pid c c' sg slot hr hs
  have hi := inv_reach hr
  have hstep := lift hs
  refine ⟨fun f0 hf0 => ?_, fun q hq hns => ?_⟩
  · obtain ⟨rs, hse, hrs⟩ := step_farm hi hstep hf0
    obtain ⟨a, b, d, e, g, -⟩ := farm_frozen hse hrs hf0
    exact ⟨a, b, d, e, g⟩
  · obtain ⟨hqP, hqF⟩ := isPos_iff.mp hq
    have hS := step_pos hi hstep hqP hns
    have E := posEq_of_same hS (hS.2.1.trans hqP.2.1)
    obtain ⟨rs, hse, hrs⟩ := step_farm hi hstep hqF
    obtain ⟨hF', -, -, -, -, -, eScale, -, -⟩ := farm_frozen hse hrs hqF
    have hP' : PosAcc pid (c' q) := (posAcc_iff (SameExcept.of_same hS [])).mpr hqP
    refine ⟨isPos_iff.mpr ⟨hP', by rw [E.farm]; exact hF'⟩, E.farm, E.owner, E.amt, ?_⟩
    show adapter.owed (c ((c q).key 8)) (c q) slot ≤ adapter.owed (c' ((c' q).key 8)) (c' q) slot
    rw [E.farm, owed_def, owed_def, E.rew, E.amt, E.mark, eScale]
    refine Nat.add_le_add_left ?_ _
    rcases step_acc hi hstep hqF ⟨hqP, rfl⟩ hns with h0 | hle
    · rw [h0]; unfold earnedSpec; simp
    · exact earnedSpec_mono _ _ _ hle

/-! ## P6 -/

/-- A written range lies in the data of an account in full, or in the room the runtime leaves after it. -/
def InData (s : SvmState) (w : UInt64 × Nat) : Prop :=
  ∃ j off, Full s j ∧ w.1 = entry s j + off ∧ 88 ≤ off.toNat ∧ off.toNat + w.2 ≤ 10336

/-- A run that wrote only into accounts' data left every account's lamports, owner and data length as they were. -/
theorem header_same {s s' : SvmState} {sp : UInt64} {ws : List (UInt64 × Nat)} (hl : Spec.InputLaidOut s)
    (hsp : sp.toNat ≤ 0x400000000) (hf : Frame s s' sp ws) (hw : ∀ w ∈ ws, InData s w) {i : Nat} (hi : Full s i) :
    s'.readU64 (entry s i + 72) = s.readU64 (entry s i + 72) ∧
    bytesAt s'.mem (entry s i + 40) 32 = bytesAt s.mem (entry s i + 40) 32 ∧
    s'.readU64 (entry s i + 80) = s.readU64 (entry s i + 80) := by
  obtain ⟨r1, r2⟩ := entry_region hl (Nat.le_of_lt hi.1)
  have out : ∀ (p : UInt64) (n : Nat), (entry s i).toNat + 40 ≤ p.toNat → p.toNat + n ≤ (entry s i).toNat + 88 →
      ∀ w ∈ ws, p.toNat + n ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ p.toNat := fun p n h1 h2 w hin => by
    obtain ⟨j, off, hj, hw1, ho1, ho2⟩ := hw w hin
    obtain ⟨q1, q2⟩ := entry_region hl (Nat.le_of_lt hj.1)
    have e : w.1.toNat = (entry s j).toNat + off.toNat := by rw [hw1, UInt64.toNat_add]; omega
    rcases Nat.lt_trichotomy i j with h | h | h
    · have := entry_apart hl h (Nat.le_of_lt hj.1) hi; omega
    · subst h; omega
    · have := entry_apart hl h (Nat.le_of_lt hi.1) hj; omega
  have e40 : (entry s i + 40).toNat = (entry s i).toNat + 40 := by addr
  have e72 : (entry s i + 72).toNat = (entry s i).toNat + 72 := by addr
  have e80 : (entry s i + 80).toNat = (entry s i).toNat + 80 := by addr
  exact ⟨hf.read64 (by omega) (by omega) (out _ _ (by omega) (by omega)),
    hf.bytesAt (by omega) (by omega) (out _ _ (by omega) (by omega)),
    hf.read64 (by omega) (by omega) (out _ _ (by omega) (by omega))⟩

theorem inData_mk {s : SvmState} {j : Nat} (hj : Full s j) (off : UInt64) (n : Nat) (h1 : 88 ≤ off.toNat)
    (h2 : off.toNat + n ≤ 10336) : InData s (entry s j + off, n) := ⟨j, off, hj, rfl, h1, h2⟩

set_option hygiene false in
/-- Every written range of an instruction is in an account's data (`hF`: the first eight accounts are in full). -/
macro "indata" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' apply And.intro
  all_goals exact inData_mk (hF _ (by decide)) _ _ (by decide) (by decide)))

/-- **P6, nothing else is moved.** No step of the farm changes any account's lamports, owner or data length. -/
theorem p6 : P6 (ofSource entrypoint) adapter := by
  intro pid c c' sg slot _ hs k
  obtain ⟨s, s', hm, -, -, hload, -, hrun, hstore, hlam⟩ := hs
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ix, progId, hparse, hout⟩ := entrypoint_ok hm.token hm.token2022 hrun
  obtain ⟨hF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -, rfl⟩ := parse8_entries hparse
  have hl := hm.laid
  have hsp : s.stackSp.toNat ≤ 0x400000000 := by rw [hm.stack]; decide
  have fr : ∃ ws, Frame s s' s.stackSp ws ∧ ∀ w ∈ ws, InData s w := by
    rcases hout (layout_of_machine hm hF) with ⟨-, -, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩
    · exact ⟨_, hd.frame, by indata⟩
    · exact ⟨_, hd.frame, by indata⟩
    · exact ⟨_, hd.frame, by indata⟩
    · exact ⟨_, hd.frame, by indata⟩
  obtain ⟨ws, hf, hw⟩ := fr
  by_cases hk : ∃ i, Full s i ∧ keyAt s (entry s i) = k
  · obtain ⟨i, hi, rfl⟩ := hk
    obtain ⟨h72, h40, h80⟩ := header_same hl hsp hf hw hi
    exact ⟨by rw [(hlam i hi).2, (hlam i hi).1, h72], by rw [st_owner hstore hi, ld_owner hload hi, h40],
      by rw [st_len hstore hi, ld_len hload hi, h80]⟩
  · rw [hstore.2 k (fun i hi e => hk ⟨i, hi, e⟩)]; exact ⟨rfl, rfl, rfl⟩

/-! ## P7 -/

/-- **P7, rewards per staked unit.** What a position is owed is its settled rewards plus its stake times the rise
of the farm's `acc` since its mark, over the scale, rounded down; no step rewrites a position's record in its
favour; a new position is owed nothing. -/
theorem p7 : P7 (ofSource entrypoint) adapter := by
  refine ⟨fun _ _ _ => rfl, fun pid c c' sg slot hr hs => ?_⟩
  have hi := inv_reach hr
  have hstep := lift hs
  -- a position other than the one a step is about keeps its record
  have same : ∀ {f pp t v : Key}, Touch pid c c' f pp t v → ∀ p, PosAcc pid (c p) → p ≠ pp →
      (c' p).key 8 = (c p).key 8 ∧ qAmt (c' p) = qAmt (c p) ∧ qMark (c' p) = qMark (c p) ∧ qRew (c' p) = qRew (c p) :=
    fun T p hp hne => ⟨(T.posEq p hp hne).farm, (T.posEq p hp hne).amt, (T.posEq p hp hne).mark, (T.posEq p hp hne).rew⟩
  -- a step that is about no new position makes no position
  have old : ∀ {f pp t v : Key}, Touch pid c c' f pp t v → ∀ p, p ≠ pp → IsPos adapter pid c' p → IsPos adapter pid c p :=
    fun T p hne hp' => by
      obtain ⟨h1, h2⟩ := isPos_iff.mp hp'
      have h1' := (T.posAcc p hne).mp h1
      exact isPos_iff.mpr ⟨h1', hi.posFarm p h1'⟩
  refine ⟨fun p hp hp' => ?_, fun p hnp hp' => ?_⟩
  · obtain ⟨hP, hFa⟩ := isPos_iff.mp hp
    cases hstep with
    | @openFarm f u t v sv A h =>
      exact Or.inl (same (open_touch h).1 p hP (fun e => by
        have := hP.2.1; rw [e, h.wasNew.2.1] at this; exact absurd this (by decide)))
    | @stake f pp u t v amt h =>
      by_cases e : p = pp
      · refine Or.inr ?_
        rw [e] at hP ⊢
        have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
        have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
        have eScale : aScale (c' f) = aScale (c f) := rfl
        have hne : (c pp).u64 0 ≠ 0 := hP.2.2 ▸ posMagic_ne
        have hfk : (c pp).key 8 = f := by
          rcases h.posCase with h0 | ⟨-, hfk, -⟩
          · exact absurd h0 hne
          · exact hfk
        have pr : priorOf (c pp) = tri (c pp) := by unfold priorOf; simp [hne]; rfl
        show adapter.owed (c' ((c' pp).key 8)) (c' pp) slot ≤ adapter.owed (c ((c pp).key 8)) (c pp) slot
        rw [h.pos'.2.1, hfk, owed_def, owed_def, sched_idem slot eEnd h.last' h.acc']
        have e1 : qMark (c' pp) = (sched (c f) slot).2.1 := h.mark'
        have e2 : qRew (c' pp) = (priorOf (c pp)).2.2 +
            earnedSpec (priorOf (c pp)).1 (priorOf (c pp)).2.1 (sched (c f) slot).2.1 (aScale (c f)) := h.rewards'
        rw [e1, earnedSpec_self, e2, pr]
        exact Nat.le_refl _
      · exact Or.inl (same (stake_touch hi h).1 p hP e)
    | @claim f pp u t v A h =>
      by_cases e : p = pp
      · refine Or.inr ?_
        rw [e]
        have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
        have lp' : (c' pp).len = 104 := h.pos'.2.1.trans h.pos.2.1
        have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
        have k8 : (c' pp).key 8 = (c pp).key 8 := h.pos'.fkey lp' 8
        show adapter.owed (c' ((c' pp).key 8)) (c' pp) slot ≤ _
        rw [k8, h.posFarm, owed_def, sched_idem slot eEnd h.last' h.acc']
        have e1 : qRew (c' pp) = 0 := by unfold qRew; rw [h.rewards']; rfl
        have e2 : qMark (c' pp) = (sched (c f) slot).2.1 := h.mark'
        rw [e1, e2, earnedSpec_self]
        exact Nat.zero_le _
      · exact Or.inl (same (claim_touch hi h).1 p hP e)
    | @exit f pp u t v A h =>
      by_cases e : p = pp
      · refine Or.inr ?_
        rw [e]
        have lp' : (c' pp).len = 104 := h.pos'.2.1.trans h.pos.2.1
        have k8 : (c' pp).key 8 = (c pp).key 8 := h.pos'.fkey lp' 8
        have e1 : qRew (c' pp) = qRew (c pp) := by unfold qRew; rw [h.pos'.f64 lp' 96]
        have e0 : qAmt (c' pp) = 0 := by unfold qAmt; rw [h.amount']; rfl
        show adapter.owed (c' ((c' pp).key 8)) (c' pp) slot ≤ adapter.owed (c ((c pp).key 8)) (c pp) slot
        rw [k8, owed_def, owed_def, e1, e0]
        have z : ∀ m a S, earnedSpec 0 m a S = 0 := fun m a S => by unfold earnedSpec; simp
        rw [z]
        exact Nat.le_add_right _ _
      · exact Or.inl (same (exit_touch hi h).1 p hP e)
  · cases hstep with
    | @openFarm f u t v sv A h =>
      exact absurd (old (open_touch h).1 p (fun e => by
        have := (isPos_iff.mp hp').1.2.1; rw [e, h.farm'.1.2.1] at this; exact absurd this (by decide)) hp') hnp
    | @stake f pp u t v amt h =>
      by_cases e : p = pp
      · rw [e] at hnp ⊢
        have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
        have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
        have pr : priorOf (c pp) = (0, 0, 0) := by
          rcases h.posCase with h0 | ⟨hm, hfk, -⟩
          · unfold priorOf; simp [h0]
          · exact absurd (isPos_iff.mpr ⟨⟨h.posAcc.1, h.posAcc.2, hm⟩, by rw [hfk]; exact h.farm⟩) hnp
        show adapter.owed (c' ((c' pp).key 8)) (c' pp) slot = 0
        rw [h.pos'.2.1, owed_def, sched_idem slot eEnd h.last' h.acc']
        have e1 : qMark (c' pp) = (sched (c f) slot).2.1 := h.mark'
        have e2 : qRew (c' pp) = (priorOf (c pp)).2.2 +
            earnedSpec (priorOf (c pp)).1 (priorOf (c pp)).2.1 (sched (c f) slot).2.1 (aScale (c f)) := h.rewards'
        rw [e1, earnedSpec_self, e2, pr]
        unfold earnedSpec; simp
      · exact absurd (old (stake_touch hi h).1 p e hp') hnp
    | @claim f pp u t v A h =>
      by_cases e : p = pp
      · exact absurd (e ▸ isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩) hnp
      · exact absurd (old (claim_touch hi h).1 p e hp') hnp
    | @exit f pp u t v A h =>
      by_cases e : p = pp
      · exact absurd (e ▸ isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩) hnp
      · exact absurd (old (exit_touch hi h).1 p e hp') hnp

/-! ## The pace of rewards (a property of this farm, not a slot of the standard)

The standard's P7 fixes how rewards are shared, not when the farm's per-unit figure rises. For this farm the figure
is a function of the record and the clock alone, exact to `1 / (2^64 - 1)` of a reward unit a staked unit, so there
is no moment to time a stake around: between any two slots of the schedule, on an unchanged record, what a
position is owed rises by at least its share by stake of what the schedule released in between, less one unit.
Steps of others do not lower what a position is owed at their slot (P1), so the bound holds from update to update:
at most one base unit a position an update. -/

/-- The per-unit figure at a slot of the schedule not before `last`: `acc + ⌊rate * (slot - last) * S / total⌋`. -/
theorem perUnit_eq (f : Account) (s : UInt64) (hT : 0 < aTotal f) (h1 : aLast f ≤ s.toNat) (h2 : s.toNat ≤ aEnd f) :
    (sched f s).2.1 = aAcc f + aRate f * (s.toNat - aLast f) * accS / aTotal f := by
  unfold aTotal at hT; unfold aLast at h1; unfold aEnd at h2
  unfold sched accrueSpec aAcc aRate aLast aTotal
  rw [Nat.min_eq_left h2]
  split
  · rename_i hle
    have : s.toNat - (f.u64 112).toNat = 0 := by omega
    rw [this, Nat.mul_zero, Nat.zero_mul, Nat.zero_div, Nat.add_zero]
  · split
    · rename_i h0; omega
    · simp only [Nat.zero_add]

/-- **Pace.** On a farm with somebody staked, for a position whose mark is not above `acc`, and two slots
`s1 ≤ s2` of the schedule not before `last`: what the position is owed at `s2` is at least what it is owed at `s1`
plus its share by stake of what the schedule releases from `s1` to `s2`, `⌊amount * rate * (s2 - s1) / total⌋`,
less one unit. -/
theorem pace (f p : Account) (s1 s2 : UInt64) (hT : 0 < aTotal f) (hmark : qMark p ≤ aAcc f)
    (hl : aLast f ≤ s1.toNat) (h12 : s1.toNat ≤ s2.toNat) (he : s2.toNat ≤ aEnd f) :
    qAmt p * (aRate f * (s2.toNat - s1.toNat)) / aTotal f ≤ adapter.owed f p s2 - adapter.owed f p s1 + 1 := by
  rw [owed_def, owed_def, perUnit_eq f s1 hT hl (Nat.le_trans h12 he), perUnit_eq f s2 hT (Nat.le_trans hl h12) he]
  unfold earnedSpec aScale
  have ha : qAmt p ≤ accS := by
    unfold qAmt; rw [accS_eq]; have := ((p.u64 72)).toNat_lt; omega
  generalize qAmt p = a at ha ⊢
  generalize aTotal f = T at hT ⊢
  generalize aRate f = rate
  obtain ⟨D, hD⟩ : ∃ D, aAcc f = qMark p + D := ⟨aAcc f - qMark p, by omega⟩
  rw [hD]
  generalize qMark p = m
  generalize aLast f = l at hl
  generalize qRew p = q0
  -- what the schedule releases up to each slot, and in between
  have hr : rate * (s2.toNat - l) = rate * (s1.toNat - l) + rate * (s2.toNat - s1.toNat) := by
    rw [← Nat.mul_add]; congr 1; omega
  generalize rate * (s1.toNat - l) = r1 at hr ⊢
  generalize rate * (s2.toNat - s1.toNat) = r at hr ⊢
  rw [hr]
  have hsup : r1 * accS / T + r * accS / T ≤ (r1 + r) * accS / T := by
    rw [Nat.le_div_iff_mul_le hT, Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  generalize r1 * accS / T = I1 at hsup ⊢
  generalize (r1 + r) * accS / T = I2 at hsup ⊢
  have e1 : m + D + I1 - m = D + I1 := by omega
  have e2 : m + D + I2 - m = D + I2 := by omega
  rw [e1, e2]
  have hlow := earned_pace_lower (a := a) (r := r) (total := T) (S := accS) (D := D + I1) accS_pos hT ha
  have hmono : a * (D + I1 + r * accS / T) / accS ≤ a * (D + I2) / accS :=
    Nat.div_le_div_right (Nat.mul_le_mul_left a (by omega))
  omega

end LeanFarms
