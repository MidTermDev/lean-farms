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
    Touch pid c c' f p t v ∧ Held pid (c v) := by
  have hv : Held pid (c v) := by rw [h.vault]; exact (hi.farm f h.farm).svHeld
  exact ⟨touch_of h.farm.2.1 h.farm' h.pos.2.1 (h.pos'.2.1.trans h.pos.2.1) h.tokLen hv.1.2.1 (Or.inr h.move) h.rest, hv⟩

theorem claim_touch {f p u t v A : Key} (hi : Inv pid c) (h : ClaimStep pid sg slot c c' f p u t v A) :
    Touch pid c c' f p t v ∧ Held pid (c v) := by
  have hv : Held pid (c v) := by rw [h.vault]; exact (hi.farm f h.farm).rvHeld
  exact ⟨touch_of h.farm.2.1 h.farm' h.pos.2.1 (h.pos'.2.1.trans h.pos.2.1) h.tokLen hv.1.2.1 (Or.inr h.move) h.rest, hv⟩

theorem stake_touch {f p u t v : Key} {amt : Nat} (hi : Inv pid c) (h : StakeStep pid sg slot c c' f p u t v amt) :
    Touch pid c c' f p t v ∧ Held pid (c v) ∧ ¬ Held pid (c t) := by
  have hv : Held pid (c v) := by rw [h.vault]; exact (hi.farm f h.farm).svHeld
  exact ⟨touch_of h.farm.2.1 h.farm' h.posAcc.2 h.pos'.1.2.1 h.tokLen hv.1.2.1 (Or.inl h.move) h.rest, hv,
    fun hh => h.userKey ((h.move.owner (by rw [h.tokLen]; decide)) ▸ hh.2.1)⟩

theorem open_touch {f u t v sv A : Key} (h : OpenStep pid sg slot c c' f u t v sv A) :
    Touch pid c c' f f t v ∧ Held pid (c v) ∧ ¬ Held pid (c t) := by
  have hv : Held pid (c v) := held_of_vault h.rewardVault ⟨_, h.pda⟩
  exact ⟨touch_open h.wasNew.2.1 h.farm'.1.2.1 h.tokLen hv.1.2.1 h.move h.rest, hv,
    fun hh => h.funder.2 ((h.move.owner (by rw [h.tokLen]; decide)) ▸ hh.2.1)⟩

/-- A token account the program holds stays one, in every step. -/
theorem step_held (hi : Inv pid c) (h : FarmStep pid sg slot c c') {k : Key} (hk : Held pid (c k)) :
    Held pid (c' k) ∧ tokenMint (c' k) = tokenMint (c k) := by
  cases h with
  | openFarm h => exact ⟨((open_touch h).1.held k hk).1, ((open_touch h).1.held k hk).2.2⟩
  | stake h => exact ⟨((stake_touch hi h).1.held k hk).1, ((stake_touch hi h).1.held k hk).2.2⟩
  | claim h => exact ⟨((claim_touch hi h).1.held k hk).1, ((claim_touch hi h).1.held k hk).2.2⟩
  | exit h => exact ⟨((exit_touch hi h).1.held k hk).1, ((exit_touch hi h).1.held k hk).2.2⟩

/-- A token account the program holds loses tokens only as the vault of an Exit or of a Claim. -/
theorem held_decrease (hi : Inv pid c) (h : FarmStep pid sg slot c c') {v0 : Key} (hh : Held pid (c v0))
    (hlt : tokenAmount (c' v0) < tokenAmount (c v0)) :
    (∃ f p u t A, ExitStep pid sg c c' f p u t v0 A) ∨ (∃ f p u t A, ClaimStep pid sg slot c c' f p u t v0 A) := by
  have l165 : (c v0).len = 165 := hh.1.2.1
  cases h with
  | @openFarm f u t v sv A h =>
    obtain ⟨T, -, nt⟩ := open_touch h
    by_cases e1 : v0 = t
    · exact absurd (e1 ▸ hh) nt
    by_cases e2 : v0 = v
    · have := h.move.gave (by rw [← e2, l165]; decide); rw [← e2] at this; omega
    · have := T.amount v0 e1 e2 l165; omega
  | @stake f p u t v amt h =>
    obtain ⟨T, -, nt⟩ := stake_touch hi h
    by_cases e1 : v0 = t
    · exact absurd (e1 ▸ hh) nt
    by_cases e2 : v0 = v
    · have := h.move.gave (by rw [← e2, l165]; decide); rw [← e2] at this; omega
    · have := T.amount v0 e1 e2 l165; omega
  | @claim f p u t v A h =>
    obtain ⟨T, -⟩ := claim_touch hi h
    by_cases e2 : v0 = v
    · exact Or.inr ⟨f, p, u, t, A, e2 ▸ h⟩
    by_cases e1 : v0 = t
    · have := h.move.gave (by rw [← e1, l165]; decide); rw [← e1] at this; omega
    · have := T.amount v0 e1 e2 l165; omega
  | @exit f p u t v A h =>
    obtain ⟨T, -⟩ := exit_touch hi h
    by_cases e2 : v0 = v
    · exact Or.inl ⟨f, p, u, t, A, e2 ▸ h⟩
    by_cases e1 : v0 = t
    · have := h.move.gave (by rw [← e1, l165]; decide); rw [← e1] at this; omega
    · have := T.amount v0 e1 e2 l165; omega

/-- Any other token account loses tokens only as the source of a Stake or of an Open. -/
theorem other_decrease (hi : Inv pid c) (h : FarmStep pid sg slot c c') {t0 : Key} (ht : IsToken (c t0))
    (hn : ¬ Held pid (c t0)) (hlt : tokenAmount (c' t0) < tokenAmount (c t0)) :
    (∃ f p u v amt, StakeStep pid sg slot c c' f p u t0 v amt) ∨ (∃ f u v sv A, OpenStep pid sg slot c c' f u t0 v sv A) := by
  have l165 : (c t0).len = 165 := ht.2.1
  cases h with
  | @openFarm f u t v sv A h =>
    obtain ⟨T, hv, -⟩ := open_touch h
    by_cases e1 : t0 = t
    · exact Or.inr ⟨f, u, v, sv, A, e1 ▸ h⟩
    by_cases e2 : t0 = v
    · exact absurd (e2 ▸ hv) hn
    · have := T.amount t0 e1 e2 l165; omega
  | @stake f p u t v amt h =>
    obtain ⟨T, hv, -⟩ := stake_touch hi h
    by_cases e1 : t0 = t
    · exact Or.inl ⟨f, p, u, v, amt, e1 ▸ h⟩
    by_cases e2 : t0 = v
    · exact absurd (e2 ▸ hv) hn
    · have := T.amount t0 e1 e2 l165; omega
  | @claim f p u t v A h =>
    obtain ⟨T, hv⟩ := claim_touch hi h
    by_cases e2 : t0 = v
    · exact absurd (e2 ▸ hv) hn
    by_cases e1 : t0 = t
    · have := h.move.gave (by rw [← e1, l165]; decide); rw [← e1] at this; omega
    · have := T.amount t0 e1 e2 l165; omega
  | @exit f p u t v A h =>
    obtain ⟨T, hv⟩ := exit_touch hi h
    by_cases e2 : t0 = v
    · exact absurd (e2 ▸ hv) hn
    by_cases e1 : t0 = t
    · have := h.move.gave (by rw [← e1, l165]; decide); rw [← e1] at this; omega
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
      have lp' : (c' p).len = 96 := h.pos'.2.1.trans h.pos.2.1
      have c1 : (c ((c p).key 8)).key 16 = v := by rw [h.posFarm]; exact h.vault.symm
      have c2 : ¬ (c ((c p).key 8)).key 48 = v := by rw [h.posFarm, h.vault]; exact fun e => If.vaultsNe e.symm
      have k8 : (c' p).key 8 = (c p).key 8 := h.pos'.fkey lp' 8
      have d1 : (c' ((c' p).key 8)).key 16 = v := by rw [k8, h.posFarm, h.farm'.fkey lf' 16]; exact h.vault.symm
      have d2 : ¬ (c' ((c' p).key 8)).key 48 = v := by
        rw [k8, h.posFarm, h.farm'.fkey lf' 48, h.vault]; exact fun e => If.vaultsNe e.symm
      have z : ((c' p).u64 72).toNat = 0 := by rw [h.amount']; rfl
      obtain ⟨-, bal'⟩ := h.move.took (by rw [hv.1.2.1]; decide)
      refine ⟨p, isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩, by
        show sg ((c p).key 40); rw [h.posOwner]; exact h.signed, ?_⟩
      show _ + ((if (c' ((c' p).key 8)).key 16 = v then ((c' p).u64 72).toNat else 0) +
          (if (c' ((c' p).key 8)).key 48 = v then adapter.owed (c' ((c' p).key 8)) (c' p) slot else 0)) ≤
        (if (c ((c p).key 8)).key 16 = v then ((c p).u64 72).toNat else 0) +
          (if (c ((c p).key 8)).key 48 = v then adapter.owed (c ((c p).key 8)) (c p) slot else 0)
      rw [if_pos c1, if_neg c2, if_pos d1, if_neg d2, z, bal']
      omega
    · -- a Claim: what the position is owed leaves its reward vault
      have If := hi.farm f h.farm
      have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
      have lp' : (c' p).len = 96 := h.pos'.2.1.trans h.pos.2.1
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
      obtain ⟨-, bal'⟩ := h.move.took (by rw [hv.1.2.1]; decide)
      refine ⟨p, isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩, by
        show sg ((c p).key 40); rw [h.posOwner]; exact h.signed, ?_⟩
      show _ + ((if (c' ((c' p).key 8)).key 16 = v then ((c' p).u64 72).toNat else 0) +
          (if (c' ((c' p).key 8)).key 48 = v then adapter.owed (c' ((c' p).key 8)) (c' p) slot else 0)) ≤
        (if (c ((c p).key 8)).key 16 = v then ((c p).u64 72).toNat else 0) +
          (if (c ((c p).key 8)).key 48 = v then adapter.owed (c ((c p).key 8)) (c p) slot else 0)
      rw [if_neg c1, if_pos c2, if_neg d1, if_pos d2, o', bal', h.posFarm]
      omega
  · rcases other_decrease hi hstep ht hn hlt with ⟨f, p, u, v, amt, h⟩ | ⟨f, u, v, sv, A, h⟩
    · -- a Stake: what leaves the user's account arrives in the stake vault and is added to the position
      obtain ⟨T, hv, -⟩ := stake_touch hi h
      have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
      obtain ⟨hle, bal'⟩ := h.move.took (by rw [h.tokLen]; decide)
      have gave := h.move.gave (by rw [hv.1.2.1]; decide)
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
      obtain ⟨hle, bal'⟩ := h.move.took (by rw [h.tokLen]; decide)
      have gave := h.move.gave (by rw [hv.1.2.1]; decide)
      have notF : ¬ FarmAcc pid (c f) := fun hf => farmMagic_ne (hf.2.2.symm.trans h.wasNew.2.2)
      exact ⟨v, (T.held v hv).1, by rw [gave, bal']; omega,
        Or.inr ⟨f, notF, h.farm'.1, h.farm'.2.2, by rw [bal']; omega⟩⟩

end LeanFarms
