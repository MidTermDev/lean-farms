import LeanFarms.Invariant

/-!
# Every step keeps the invariant
-/

namespace LeanFarms

open LeanSVM Kit FarmSafety

section
variable {pid : Key} {c : Chain}

/-- A token account that positions or farms name as their vault is one the program holds. -/
theorem vault_held (hi : Inv pid c) {v : Key} {ps fs : List Key}
    (h1 : ∀ p ∈ ps, IsPosRec pid c p ∧ (c ((c p).key 8)).key 16 = v)
    (h2 : ∀ f ∈ fs, IsFarm adapter pid c f ∧ (c f).key 48 = v) : (ps = [] ∧ fs = []) ∨ Sealed pid (c v) := by
  rcases ps with _ | ⟨p, ps'⟩
  · rcases fs with _ | ⟨f, fs'⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨a, b⟩ := h2 f (List.mem_cons_self ..)
      exact Or.inr (b ▸ (hi.farm f a).rvHeld)
  · obtain ⟨a, b⟩ := h1 p (List.mem_cons_self ..)
    exact Or.inr (b ▸ (hi.farm _ (hi.posFarm p a)).svHeld)

end

/-! ## Exit -/

theorem inv_exit {pid : Key} {sg : Key → Prop} {c c' : Chain} {f p u t v A : Key} (hi : Inv pid c)
    (h : ExitStep pid sg c c' f p u t v A) : Inv pid c' := by
  have hF : FarmAcc pid (c f) := h.farm
  have hP : PosAcc pid (c p) := h.pos
  have If := hi.farm f hF
  have hv165 : 165 ≤ (c v).len := by rw [h.vault]; exact If.svHeld.1.le
  have T : Touch pid c c' f p t v :=
    touch_of hF.2.1 h.farm' hP.2.1 (h.pos'.2.1.trans hP.2.1) h.tokLen hv165 (Or.inr h.move) h.rest
  have farmAcc : ∀ k, FarmAcc pid (c' k) ↔ FarmAcc pid (c k) := fun k => by
    by_cases e : k = f
    · rw [e]; exact farmAcc_iff h.farm'
    · exact T.farmAcc k e
  have lf' : (c' f).len = 152 := h.farm'.2.1.trans hF.2.1
  have lp' : (c' p).len = 96 := h.pos'.2.1.trans hP.2.1
  -- the farm's fields
  have eBump : (c' f).u8 8 = (c f).u8 8 := h.farm'.f8 lf' 8
  have eSv : (c' f).key 16 = (c f).key 16 := h.farm'.fkey lf' 16
  have eRv : (c' f).key 48 = (c f).key 48 := h.farm'.fkey lf' 48
  have eRate : aRate (c' f) = aRate (c f) := by unfold aRate; rw [h.farm'.f64 lf' 80]
  have eStart : aStart (c' f) = aStart (c f) := by unfold aStart; rw [h.farm'.f64 lf' 88]
  have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
  have eScale : aScale (c' f) = aScale (c f) := by unfold aScale; rw [h.farm'.f64 lf' 104]
  have eLast : aLast (c' f) = aLast (c f) := by unfold aLast; rw [h.farm'.f64 lf' 112]
  have eAcc : aAcc (c' f) = aAcc (c f) := by unfold aAcc; rw [h.farm'.f64 lf' 120]
  have eCarry : aCarry (c' f) = aCarry (c f) := by unfold aCarry; rw [h.farm'.f64 lf' 128]
  have ePaid : aPaid (c' f) = aPaid (c f) := by unfold aPaid; rw [h.farm'.f64 lf' 144]
  have eTot : aTotal (c' f) = aTotal (c f) - qAmt (c p) := h.total'
  have hle : qAmt (c p) ≤ aTotal (c f) := h.le
  have eFund : aFunded (c' f) = aFunded (c f) := by unfold aFunded; rw [eRate, eEnd, eStart]
  -- the position's fields
  have pFarm : (c' p).key 8 = (c p).key 8 := h.pos'.fkey lp' 8
  have pMark : qMark (c' p) = qMark (c p) := by unfold qMark; rw [h.pos'.f64 lp' 80]
  have pRew : qRew (c' p) = qRew (c p) := by unfold qRew; rw [h.pos'.f64 lp' 88]
  have pAmt : qAmt (c' p) = 0 := by unfold qAmt; rw [h.amount']; rfl
  have hpf : (c' p).key 8 = f := pFarm.trans h.posFarm
  have posAcc : ∀ k, PosAcc pid (c' k) ↔ PosAcc pid (c k) := fun k => by
    by_cases e : k = p
    · rw [e]; exact posAcc_iff h.pos'
    · exact T.posAcc k e
  have key8 : ∀ q, PosAcc pid (c q) → (c' q).key 8 = (c q).key 8 := fun q hq => by
    by_cases e : q = p
    · rw [e]; exact pFarm
    · exact (T.posEq q hq e).farm
  have sv' : ∀ g, FarmAcc pid (c g) → (c' g).key 16 = (c g).key 16 := fun g hg => by
    by_cases e : g = f
    · rw [e]; exact eSv
    · exact (T.farmEq g hg e).sv
  have fp' : ∀ g, FarmAcc pid (c g) → (c' g).key 48 = (c g).key 48 ∧ aFunded (c' g) = aFunded (c g) ∧
      aPaid (c' g) = aPaid (c g) := fun g hg => by
    by_cases e : g = f
    · rw [e]; exact ⟨eRv, eFund, ePaid⟩
    · exact ⟨(T.farmEq g hg e).rv, (T.farmEq g hg e).funded, (T.farmEq g hg e).paid⟩
  have posOf : ∀ q, PosOf pid c' f q → PosOf pid c f q := fun q ⟨h1, h2⟩ =>
    ⟨(posAcc q).mp h1, (key8 q ((posAcc q).mp h1)) ▸ h2⟩
  have pOf : PosOf pid c f p := ⟨hP, h.posFarm⟩
  refine ⟨fun q hq => ?_, fun g hg => ?_, fun vv ps fs hps hfs h1 h2 => ?_⟩
  · have hq' := (posAcc q).mp hq
    rw [key8 q hq']
    exact (farmAcc _).mpr (hi.posFarm q hq')
  · have hg' := (farmAcc g).mp hg
    by_cases e : g = f
    · rw [e]
      obtain ⟨A', hA, o1, o2⟩ := If.auth
      obtain ⟨hs1, hs2, -⟩ := T.held _ If.svHeld
      obtain ⟨hr1, hr2, -⟩ := T.held _ If.rvHeld
      refine ⟨by rw [eSv, eRv]; exact If.vaultsNe, by rw [eSv]; exact hs1, by rw [eRv]; exact hr1,
        ⟨A', by rw [eBump]; exact hA, by rw [eSv, hs2]; exact o1, by rw [eRv, hr2]; exact o2⟩,
        by rw [eScale]; exact If.scale, by rw [eStart, eLast]; exact If.start_le,
        by rw [eLast, eEnd]; exact If.le_end, fun ps hn hps => ?_, fun ps hn hps => ?_,
        by rw [eRv]; exact T.allowed _ If.rvHeld If.rvMint,
        If.svMint.elim (fun z => Or.inl (by rw [eTot, z]; exact Nat.zero_sub _))
          (fun m => Or.inr (by rw [eSv]; exact T.allowed _ If.svHeld m))⟩
      · have hps' := fun q hq => posOf q (hps q hq)
        rw [eTot]
        by_cases hin : p ∈ ps
        · have : (ps.map fun q => qAmt (c' q)).sum + qAmt (c p) = (ps.map fun q => qAmt (c q)).sum + qAmt (c' p) :=
            sum_map_update (g := fun q => qAmt (c q)) (g' := fun q => qAmt (c' q)) hn hin (fun q hq hne => (T.posEq q (hps' q hq).1 hne).amt)
          have I1 := If.staked ps hn hps'
          omega
        · have e : (ps.map fun q => qAmt (c' q)).sum = (ps.map fun q => qAmt (c q)).sum :=
            sum_map_congr fun q hq => (T.posEq q (hps' q hq).1 (fun e => hin (e ▸ hq))).amt
          have I1 := If.staked (p :: ps) (List.nodup_cons.mpr ⟨hin, hn⟩) (fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact pOf
            · exact hps' q hq')
          simp only [List.map_cons, List.sum_cons] at I1
          omega
      · have hps' := fun q hq => posOf q (hps q hq)
        rw [eScale, eAcc, ePaid, eCarry, eRate, eLast, eStart]
        refine Nat.le_trans (Nat.add_le_add_right (claims_map_le (g := fun q => tri (c q)) fun q hq => ?_) _)
          (If.rewards ps hn hps')
        by_cases e : q = p
        · rw [e]
          show aScale (c f) * qRew (c' p) + qAmt (c' p) * _ ≤ aScale (c f) * qRew (c p) + qAmt (c p) * _
          rw [pRew, pAmt, Nat.zero_mul]; exact Nat.le_add_right _ _
        · rw [(T.posEq q (hps' q hq).1 e).tri]; exact Nat.le_refl _
    · exact farmInv_other T (fun g' hg'f hpo => hg'f (hpo.2.symm.trans hpf)) hg' e (hi.farm g hg')
  · have h1' : ∀ q ∈ ps, IsPosRec pid c q ∧ (c ((c q).key 8)).key 16 = vv := fun q hq => by
      obtain ⟨a, b⟩ := h1 q hq
      have a' := (posAcc q).mp a
      rw [key8 q a', sv' _ (hi.posFarm q a')] at b
      exact ⟨a', b⟩
    have h2' : ∀ g ∈ fs, IsFarm adapter pid c g ∧ (c g).key 48 = vv := fun g hg => by
      obtain ⟨a, b⟩ := h2 g hg
      have a' := (farmAcc g).mp a
      rw [(fp' g a').1] at b
      exact ⟨a', b⟩
    have eF : (fs.map fun g => aFunded (c' g) - aPaid (c' g)).sum = (fs.map fun g => aFunded (c g) - aPaid (c g)).sum :=
      sum_map_congr fun g hg => by rw [(fp' g (h2' g hg).1).2.1, (fp' g (h2' g hg).1).2.2]
    rw [eF]
    have pv : (c ((c p).key 8)).key 16 = v := by rw [h.posFarm, h.vault]
    by_cases ev : vv = v
    · subst ev
      have bal' : tokenAmount (c' vv) = tokenAmount (c vv) - qAmt (c p) := (h.move.took (le72 hv165)).2
      rw [bal']
      by_cases hin : p ∈ ps
      · have : (ps.map fun q => qAmt (c' q)).sum + qAmt (c p) = (ps.map fun q => qAmt (c q)).sum + qAmt (c' p) :=
          sum_map_update (g := fun q => qAmt (c q)) (g' := fun q => qAmt (c' q)) hps hin (fun q hq hne => (T.posEq q (h1' q hq).1 hne).amt)
        have I1 := hi.vault vv ps fs hps hfs h1' h2'
        omega
      · have e : (ps.map fun q => qAmt (c' q)).sum = (ps.map fun q => qAmt (c q)).sum :=
          sum_map_congr fun q hq => (T.posEq q (h1' q hq).1 (fun e => hin (e ▸ hq))).amt
        have I1 := hi.vault vv (p :: ps) fs (List.nodup_cons.mpr ⟨hin, hps⟩) hfs (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨hP, pv⟩
          · exact h1' q hq') h2'
        simp only [List.map_cons, List.sum_cons] at I1
        omega
    · have hin : p ∉ ps := fun hin => ev ((h1' p hin).2.symm.trans pv)
      have e : (ps.map fun q => qAmt (c' q)).sum = (ps.map fun q => qAmt (c q)).sum :=
        sum_map_congr fun q hq => (T.posEq q (h1' q hq).1 (fun e => hin (e ▸ hq))).amt
      rw [e]
      have I1 := hi.vault vv ps fs hps hfs h1' h2'
      rcases vault_held hi h1' h2' with ⟨rfl, rfl⟩ | hh
      · exact Nat.zero_le _
      · by_cases et : vv = t
        · subst et
          have : tokenAmount (c' vv) = tokenAmount (c vv) + qAmt (c p) := h.move.gave (le72 h.tokLen)
          omega
        · rw [T.amount vv et ev hh.1.le]; exact I1

/-! ## Claim -/

theorem inv_claim {pid : Key} {sg : Key → Prop} {slot : UInt64} {c c' : Chain} {f p u t v A : Key} (hi : Inv pid c)
    (h : ClaimStep pid sg slot c c' f p u t v A) : Inv pid c' := by
  have hF : FarmAcc pid (c f) := h.farm
  have hP : PosAcc pid (c p) := h.pos
  have If := hi.farm f hF
  have hv165 : 165 ≤ (c v).len := by rw [h.vault]; exact If.rvHeld.1.le
  have T : Touch pid c c' f p t v :=
    touch_of hF.2.1 h.farm' hP.2.1 (h.pos'.2.1.trans hP.2.1) h.tokLen hv165 (Or.inr h.move) h.rest
  have farmAcc : ∀ k, FarmAcc pid (c' k) ↔ FarmAcc pid (c k) := fun k => by
    by_cases e : k = f
    · rw [e]; exact farmAcc_iff h.farm'
    · exact T.farmAcc k e
  have lf' : (c' f).len = 152 := h.farm'.2.1.trans hF.2.1
  have lp' : (c' p).len = 96 := h.pos'.2.1.trans hP.2.1
  -- the farm's fields
  have eBump : (c' f).u8 8 = (c f).u8 8 := h.farm'.f8 lf' 8
  have eSv : (c' f).key 16 = (c f).key 16 := h.farm'.fkey lf' 16
  have eRv : (c' f).key 48 = (c f).key 48 := h.farm'.fkey lf' 48
  have eRate : aRate (c' f) = aRate (c f) := by unfold aRate; rw [h.farm'.f64 lf' 80]
  have eStart : aStart (c' f) = aStart (c f) := by unfold aStart; rw [h.farm'.f64 lf' 88]
  have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
  have eScale : aScale (c' f) = aScale (c f) := by unfold aScale; rw [h.farm'.f64 lf' 104]
  have eTot : aTotal (c' f) = aTotal (c f) := by unfold aTotal; rw [h.farm'.f64 lf' 136]
  have eLast : aLast (c' f) = (sched (c f) slot).1 := h.last'
  have eAcc : aAcc (c' f) = (sched (c f) slot).2.1 := h.acc'
  have eCarry : aCarry (c' f) = (sched (c f) slot).2.2 := h.carry'
  have eFund : aFunded (c' f) = aFunded (c f) := by unfold aFunded; rw [eRate, eEnd, eStart]
  -- what is paid
  have hD : adapter.owed (c f) (c p) slot =
      qRew (c p) + earnedSpec (qAmt (c p)) (qMark (c p)) (sched (c f) slot).2.1 (aScale (c f)) := rfl
  have ePaid : aPaid (c' f) = aPaid (c f) + adapter.owed (c f) (c p) slot := h.paid'
  -- the position's fields
  have pFarm : (c' p).key 8 = (c p).key 8 := h.pos'.fkey lp' 8
  have pAmt : qAmt (c' p) = qAmt (c p) := by unfold qAmt; rw [h.pos'.f64 lp' 72]
  have pMark : qMark (c' p) = (sched (c f) slot).2.1 := h.mark'
  have pRew : qRew (c' p) = 0 := by unfold qRew; rw [h.rewards']; rfl
  have hpf : (c' p).key 8 = f := pFarm.trans h.posFarm
  have posAcc : ∀ k, PosAcc pid (c' k) ↔ PosAcc pid (c k) := fun k => by
    by_cases e : k = p
    · rw [e]; exact posAcc_iff h.pos'
    · exact T.posAcc k e
  have key8 : ∀ q, PosAcc pid (c q) → (c' q).key 8 = (c q).key 8 := fun q hq => by
    by_cases e : q = p
    · rw [e]; exact pFarm
    · exact (T.posEq q hq e).farm
  have amt' : ∀ q, PosAcc pid (c q) → qAmt (c' q) = qAmt (c q) := fun q hq => by
    by_cases e : q = p
    · rw [e]; exact pAmt
    · exact (T.posEq q hq e).amt
  have sv' : ∀ g, FarmAcc pid (c g) → (c' g).key 16 = (c g).key 16 := fun g hg => by
    by_cases e : g = f
    · rw [e]; exact eSv
    · exact (T.farmEq g hg e).sv
  have rv' : ∀ g, FarmAcc pid (c g) → (c' g).key 48 = (c g).key 48 := fun g hg => by
    by_cases e : g = f
    · rw [e]; exact eRv
    · exact (T.farmEq g hg e).rv
  have posOf : ∀ q, PosOf pid c' f q → PosOf pid c f q := fun q ⟨h1, h2⟩ =>
    ⟨(posAcc q).mp h1, (key8 q ((posAcc q).mp h1)) ▸ h2⟩
  have pOf : PosOf pid c f p := ⟨hP, h.posFarm⟩
  -- the amount due, against the position's exact claim
  have hterm : aScale (c f) * adapter.owed (c f) (c p) slot ≤
      aScale (c f) * qRew (c p) + qAmt (c p) * ((sched (c f) slot).2.1 - qMark (c p)) := by
    rw [hD, Nat.mul_add]
    exact Nat.add_le_add_left (earnedSpec_le _ _ _) _
  -- the farm's invariant after
  have If' : FarmInv pid c' f := by
    obtain ⟨A', hA, o1, o2⟩ := If.auth
    obtain ⟨hs1, hs2, -⟩ := T.held _ If.svHeld
    obtain ⟨hr1, hr2, -⟩ := T.held _ If.rvHeld
    obtain ⟨hsl1, hsl2⟩ := If.sched_le slot
    refine ⟨by rw [eSv, eRv]; exact If.vaultsNe, by rw [eSv]; exact hs1, by rw [eRv]; exact hr1,
      ⟨A', by rw [eBump]; exact hA, by rw [eSv, hs2]; exact o1, by rw [eRv, hr2]; exact o2⟩,
      by rw [eScale]; exact If.scale, by rw [eStart, eLast]; exact hsl1,
      by rw [eLast, eEnd]; exact hsl2, fun ps hn hps => ?_, fun ps hn hps => ?_,
      by rw [eRv]; exact T.allowed _ If.rvHeld If.rvMint,
      If.svMint.elim (fun z => Or.inl (by rw [eTot]; exact z))
        (fun m => Or.inr (by rw [eSv]; exact T.allowed _ If.svHeld m))⟩
    · have hps' := fun q hq => posOf q (hps q hq)
      rw [eTot, sum_map_congr (g := fun q => qAmt (c q)) fun q hq => amt' q (hps' q hq).1]
      exact If.staked ps hn hps'
    · have hps' := fun q hq => posOf q (hps q hq)
      rw [eScale, eAcc, ePaid, eCarry, eRate, eLast, eStart, claims_map]
      have e3 : aScale (c f) * (aPaid (c f) + adapter.owed (c f) (c p) slot + (sched (c f) slot).2.2) =
          aScale (c f) * (aPaid (c f) + (sched (c f) slot).2.2) + aScale (c f) * adapter.owed (c f) (c p) slot := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [e3]
      have tq : ∀ q ∈ ps, q ≠ p →
          aScale (c f) * (tri (c' q)).2.2 + (tri (c' q)).1 * ((sched (c f) slot).2.1 - (tri (c' q)).2.1) =
          aScale (c f) * (tri (c q)).2.2 + (tri (c q)).1 * ((sched (c f) slot).2.1 - (tri (c q)).2.1) :=
        fun q hq hne => by rw [(T.posEq q (hps' q hq).1 hne).tri]
      have tp : aScale (c f) * (tri (c' p)).2.2 + (tri (c' p)).1 * ((sched (c f) slot).2.1 - (tri (c' p)).2.1) = 0 := by
        show aScale (c f) * qRew (c' p) + qAmt (c' p) * ((sched (c f) slot).2.1 - qMark (c' p)) = 0
        rw [pRew, pMark]; simp
      by_cases hin : p ∈ ps
      · have I1 := If.accrued slot hn hps'
        rw [claims_map] at I1
        have := sum_map_update
          (g := fun q => aScale (c f) * (tri (c q)).2.2 + (tri (c q)).1 * ((sched (c f) slot).2.1 - (tri (c q)).2.1))
          (g' := fun q => aScale (c f) * (tri (c' q)).2.2 + (tri (c' q)).1 * ((sched (c f) slot).2.1 - (tri (c' q)).2.1))
          hn hin tq
        simp only [tp] at this
        have hterm' : aScale (c f) * adapter.owed (c f) (c p) slot ≤
            aScale (c f) * (tri (c p)).2.2 + (tri (c p)).1 * ((sched (c f) slot).2.1 - (tri (c p)).2.1) := hterm
        omega
      · have I1 := If.accrued slot (L := p :: ps) (List.nodup_cons.mpr ⟨hin, hn⟩) (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact pOf
          · exact hps' q hq')
        rw [claims_map] at I1
        simp only [List.map_cons, List.sum_cons] at I1
        have e : (ps.map fun q => aScale (c f) * (tri (c' q)).2.2 +
              (tri (c' q)).1 * ((sched (c f) slot).2.1 - (tri (c' q)).2.1)).sum =
            (ps.map fun q => aScale (c f) * (tri (c q)).2.2 +
              (tri (c q)).1 * ((sched (c f) slot).2.1 - (tri (c q)).2.1)).sum :=
          sum_map_congr fun q hq => tq q hq (fun e => hin (e ▸ hq))
        rw [e]
        have hterm' : aScale (c f) * adapter.owed (c f) (c p) slot ≤
            aScale (c f) * (tri (c p)).2.2 + (tri (c p)).1 * ((sched (c f) slot).2.1 - (tri (c p)).2.1) := hterm
        omega
  have hpaid' : aPaid (c f) + adapter.owed (c f) (c p) slot ≤ aFunded (c f) := by
    have := If'.paid_le; rw [ePaid, eFund] at this; exact this
  refine ⟨fun q hq => ?_, fun g hg => ?_, fun vv ps fs hps hfs h1 h2 => ?_⟩
  · have hq' := (posAcc q).mp hq
    rw [key8 q hq']
    exact (farmAcc _).mpr (hi.posFarm q hq')
  · have hg' := (farmAcc g).mp hg
    by_cases e : g = f
    · rw [e]; exact If'
    · exact farmInv_other T (fun g' hg'f hpo => hg'f (hpo.2.symm.trans hpf)) hg' e (hi.farm g hg')
  · have h1' : ∀ q ∈ ps, IsPosRec pid c q ∧ (c ((c q).key 8)).key 16 = vv := fun q hq => by
      obtain ⟨a, b⟩ := h1 q hq
      have a' := (posAcc q).mp a
      rw [key8 q a', sv' _ (hi.posFarm q a')] at b
      exact ⟨a', b⟩
    have h2' : ∀ g ∈ fs, IsFarm adapter pid c g ∧ (c g).key 48 = vv := fun g hg => by
      obtain ⟨a, b⟩ := h2 g hg
      have a' := (farmAcc g).mp a
      rw [rv' g a'] at b
      exact ⟨a', b⟩
    have eP : (ps.map fun q => qAmt (c' q)).sum = (ps.map fun q => qAmt (c q)).sum :=
      sum_map_congr fun q hq => amt' q (h1' q hq).1
    rw [eP]
    have fo : ∀ g ∈ fs, g ≠ f → aFunded (c' g) - aPaid (c' g) = aFunded (c g) - aPaid (c g) := fun g hg hne => by
      rw [(T.farmEq g (h2' g hg).1 hne).funded, (T.farmEq g (h2' g hg).1 hne).paid]
    have ff : aFunded (c' f) - aPaid (c' f) + adapter.owed (c f) (c p) slot = aFunded (c f) - aPaid (c f) := by
      rw [eFund, ePaid]; omega
    have fv : (c f).key 48 = v := h.vault.symm
    by_cases ev : vv = v
    · rw [ev] at h1' h2' ⊢
      have bal' : tokenAmount (c' v) = tokenAmount (c v) - adapter.owed (c f) (c p) slot :=
        (h.move.took (le72 hv165)).2
      rw [bal']
      by_cases hin : f ∈ fs
      · have := sum_map_update (g := fun g => aFunded (c g) - aPaid (c g))
          (g' := fun g => aFunded (c' g) - aPaid (c' g)) hfs hin fo
        have I1 := hi.vault v ps fs hps hfs h1' h2'
        omega
      · have e : (fs.map fun g => aFunded (c' g) - aPaid (c' g)).sum = (fs.map fun g => aFunded (c g) - aPaid (c g)).sum :=
          sum_map_congr fun g hg => fo g hg (fun e => hin (e ▸ hg))
        have I1 := hi.vault v ps (f :: fs) hps (List.nodup_cons.mpr ⟨hin, hfs⟩) h1' (fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact ⟨hF, fv⟩
          · exact h2' g hg')
        simp only [List.map_cons, List.sum_cons] at I1
        omega
    · have hin : f ∉ fs := fun hin => ev ((h2' f hin).2.symm.trans fv)
      have e : (fs.map fun g => aFunded (c' g) - aPaid (c' g)).sum = (fs.map fun g => aFunded (c g) - aPaid (c g)).sum :=
        sum_map_congr fun g hg => fo g hg (fun e => hin (e ▸ hg))
      rw [e]
      have I1 := hi.vault vv ps fs hps hfs h1' h2'
      rcases vault_held hi h1' h2' with ⟨rfl, rfl⟩ | hh
      · exact Nat.zero_le _
      · by_cases et : vv = t
        · rw [et] at I1 ⊢
          have : tokenAmount (c' t) = tokenAmount (c t) + adapter.owed (c f) (c p) slot :=
            h.move.gave (le72 h.tokLen)
          omega
        · rw [T.amount vv et ev hh.1.le]; exact I1

/-! ## Stake -/

theorem inv_stake {pid : Key} {sg : Key → Prop} {slot : UInt64} {c c' : Chain} {f p u t v : Key} {amt : Nat}
    (hi : Inv pid c) (h : StakeStep pid sg slot c c' f p u t v amt) : Inv pid c' := by
  have hF : FarmAcc pid (c f) := h.farm
  have If := hi.farm f hF
  have hv165 : 165 ≤ (c v).len := by rw [h.vault]; exact If.svHeld.1.le
  have T : Touch pid c c' f p t v :=
    touch_of hF.2.1 h.farm' h.posAcc.2 h.pos'.1.2.1 h.tokLen hv165 (Or.inl h.move) h.rest
  have farmAcc : ∀ k, FarmAcc pid (c' k) ↔ FarmAcc pid (c k) := fun k => by
    by_cases e : k = f
    · rw [e]; exact farmAcc_iff h.farm'
    · exact T.farmAcc k e
  have lf' : (c' f).len = 152 := h.farm'.2.1.trans hF.2.1
  have eBump : (c' f).u8 8 = (c f).u8 8 := h.farm'.f8 lf' 8
  have eSv : (c' f).key 16 = (c f).key 16 := h.farm'.fkey lf' 16
  have eRv : (c' f).key 48 = (c f).key 48 := h.farm'.fkey lf' 48
  have eRate : aRate (c' f) = aRate (c f) := by unfold aRate; rw [h.farm'.f64 lf' 80]
  have eStart : aStart (c' f) = aStart (c f) := by unfold aStart; rw [h.farm'.f64 lf' 88]
  have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
  have eScale : aScale (c' f) = aScale (c f) := by unfold aScale; rw [h.farm'.f64 lf' 104]
  have ePaid : aPaid (c' f) = aPaid (c f) := by unfold aPaid; rw [h.farm'.f64 lf' 144]
  have eTot : aTotal (c' f) = aTotal (c f) + amt := h.total'
  have eLast : aLast (c' f) = (sched (c f) slot).1 := h.last'
  have eAcc : aAcc (c' f) = (sched (c f) slot).2.1 := h.acc'
  have eCarry : aCarry (c' f) = (sched (c f) slot).2.2 := h.carry'
  have eFund : aFunded (c' f) = aFunded (c f) := by unfold aFunded; rw [eRate, eEnd, eStart]
  -- the position after
  have hP' : PosAcc pid (c' p) := h.pos'.1
  have hpf : (c' p).key 8 = f := h.pos'.2.1
  have pAmt : qAmt (c' p) = (priorOf (c p)).1 + amt := h.amount'
  have pMark : qMark (c' p) = (sched (c f) slot).2.1 := h.mark'
  have pRew : qRew (c' p) = (priorOf (c p)).2.2 +
      earnedSpec (priorOf (c p)).1 (priorOf (c p)).2.1 (sched (c f) slot).2.1 (aScale (c f)) := h.rewards'
  have key8 : ∀ q, PosAcc pid (c q) → q ≠ p → (c' q).key 8 = (c q).key 8 := fun q hq e => (T.posEq q hq e).farm
  have sv' : ∀ g, FarmAcc pid (c g) → (c' g).key 16 = (c g).key 16 := fun g hg => by
    by_cases e : g = f
    · rw [e]; exact eSv
    · exact (T.farmEq g hg e).sv
  have fp' : ∀ g, FarmAcc pid (c g) → (c' g).key 48 = (c g).key 48 ∧ aFunded (c' g) = aFunded (c g) ∧
      aPaid (c' g) = aPaid (c g) := fun g hg => by
    by_cases e : g = f
    · rw [e]; exact ⟨eRv, eFund, ePaid⟩
    · exact ⟨(T.farmEq g hg e).rv, (T.farmEq g hg e).funded, (T.farmEq g hg e).paid⟩
  have posOf : ∀ q, q ≠ p → PosOf pid c' f q → PosOf pid c f q := fun q hq ⟨h1, h2⟩ =>
    ⟨(T.posAcc q hq).mp h1, (key8 q ((T.posAcc q hq).mp h1) hq) ▸ h2⟩
  have pv : (c f).key 16 = v := h.vault.symm
  have tNotHeld : ¬ Sealed pid (c t) := fun hh =>
    h.userKey ((h.move.owner (le72 h.tokLen)) ▸ hh.2.1)
  -- the position before: nothing, or a position of this farm
  have prior : (priorOf (c p) = (0, 0, 0) ∧ ¬ PosAcc pid (c p)) ∨ (priorOf (c p) = tri (c p) ∧ PosOf pid c f p) := by
    rcases h.posCase with h0 | ⟨hm, hfk, -⟩
    · refine Or.inl ⟨by unfold priorOf; simp [h0], fun hp => posMagic_ne (hp.2.2.symm.trans h0)⟩
    · have hne : (c p).u64 0 ≠ 0 := hm ▸ posMagic_ne
      exact Or.inr ⟨by unfold priorOf; simp [hne]; rfl, ⟨h.posAcc.1, h.posAcc.2, hm⟩, hfk⟩
  have stk0 : ∀ L : List Key, L.Nodup → p ∉ L → (∀ q ∈ L, PosOf pid c f q) →
      (priorOf (c p)).1 + (L.map fun q => qAmt (c q)).sum ≤ aTotal (c f) := fun L hn hp hL => by
    rcases prior with ⟨e, -⟩ | ⟨e, hpo⟩
    · rw [e]; have := If.staked L hn hL; simp only; omega
    · rw [e]
      have := If.staked (p :: L) (List.nodup_cons.mpr ⟨hp, hn⟩) (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hpo
        · exact hL q hq')
      simp only [List.map_cons, List.sum_cons] at this
      exact this
  have rew0 : ∀ L : List Key, L.Nodup → p ∉ L → (∀ q ∈ L, PosOf pid c f q) →
      (aScale (c f) * (priorOf (c p)).2.2 + (priorOf (c p)).1 * ((sched (c f) slot).2.1 - (priorOf (c p)).2.1)) +
        claims (aScale (c f)) (sched (c f) slot).2.1 (L.map fun q => tri (c q)) +
        aScale (c f) * (aPaid (c f) + (sched (c f) slot).2.2) ≤
      aScale (c f) * (aRate (c f) * ((sched (c f) slot).1 - aStart (c f))) := fun L hn hp hL => by
    rcases prior with ⟨e, -⟩ | ⟨e, hpo⟩
    · rw [e]; have := If.accrued slot hn hL; simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]; exact this
    · rw [e]
      have := If.accrued slot (L := p :: L) (List.nodup_cons.mpr ⟨hp, hn⟩) (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hpo
        · exact hL q hq')
      rw [claims_map] at this ⊢
      simp only [List.map_cons, List.sum_cons] at this
      omega
  have vault0 : ∀ (L fs : List Key), L.Nodup → fs.Nodup → p ∉ L →
      (∀ q ∈ L, IsPosRec pid c q ∧ (c ((c q).key 8)).key 16 = v) →
      (∀ g ∈ fs, IsFarm adapter pid c g ∧ (c g).key 48 = v) →
      (priorOf (c p)).1 + (L.map fun q => qAmt (c q)).sum + (fs.map fun g => aFunded (c g) - aPaid (c g)).sum ≤
        tokenAmount (c v) := fun L fs hn hfs hp hL hfs' => by
    rcases prior with ⟨e, -⟩ | ⟨e, hpo⟩
    · rw [e]; have := hi.vault v L fs hn hfs hL hfs'; simp only; omega
    · rw [e]
      have := hi.vault v (p :: L) fs (List.nodup_cons.mpr ⟨hp, hn⟩) hfs (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hpo.1, by rw [hpo.2]; exact pv⟩
        · exact hL q hq') hfs'
      simp only [List.map_cons, List.sum_cons] at this
      exact this
  -- the new position's exact claim is within the old one's
  have termp : aScale (c f) * qRew (c' p) + qAmt (c' p) * ((sched (c f) slot).2.1 - qMark (c' p)) ≤
      aScale (c f) * (priorOf (c p)).2.2 + (priorOf (c p)).1 * ((sched (c f) slot).2.1 - (priorOf (c p)).2.1) := by
    rw [pRew, pMark, Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.mul_add]
    exact Nat.add_le_add_left (earnedSpec_le _ _ _) _
  have If' : FarmInv pid c' f := by
    obtain ⟨A', hA, o1, o2⟩ := If.auth
    obtain ⟨hs1, hs2, -⟩ := T.held _ If.svHeld
    obtain ⟨hr1, hr2, -⟩ := T.held _ If.rvHeld
    obtain ⟨hsl1, hsl2⟩ := If.sched_le slot
    refine ⟨by rw [eSv, eRv]; exact If.vaultsNe, by rw [eSv]; exact hs1, by rw [eRv]; exact hr1,
      ⟨A', by rw [eBump]; exact hA, by rw [eSv, hs2]; exact o1, by rw [eRv, hr2]; exact o2⟩,
      by rw [eScale]; exact If.scale, by rw [eStart, eLast]; exact hsl1,
      by rw [eLast, eEnd]; exact hsl2, fun ps hn hps => ?_, fun ps hn hps => ?_,
      by rw [eRv]; exact T.allowed _ If.rvHeld If.rvMint,
      Or.inr (by rw [eSv, ← h.vault]; exact T.allowed _ (h.vault ▸ If.svHeld) (h.mintOk (le72 hv165)))⟩
    · rw [eTot]
      by_cases hin : p ∈ ps
      · have hne : ∀ q ∈ others p ps, q ≠ p := fun q hq => (mem_others.mp hq).2
        have hL : ∀ q ∈ others p ps, PosOf pid c f q := fun q hq =>
          posOf q (hne q hq) (hps q (mem_others.mp hq).1)
        have e : ((others p ps).map fun q => qAmt (c' q)).sum = ((others p ps).map fun q => qAmt (c q)).sum :=
          sum_map_congr fun q hq => (T.posEq q (hL q hq).1 (hne q hq)).amt
        rw [sum_map_others (g := fun q => qAmt (c' q)) hn hin, e, pAmt]
        have := stk0 (others p ps) (nodup_others p hn) (fun hh => hne p hh rfl) hL
        omega
      · have hne : ∀ q ∈ ps, q ≠ p := fun q hq e => hin (e ▸ hq)
        have hL : ∀ q ∈ ps, PosOf pid c f q := fun q hq => posOf q (hne q hq) (hps q hq)
        rw [sum_map_congr (g := fun q => qAmt (c q)) fun q hq => (T.posEq q (hL q hq).1 (hne q hq)).amt]
        have := If.staked ps hn hL
        omega
    · rw [eScale, eAcc, ePaid, eCarry, eRate, eLast, eStart]
      by_cases hin : p ∈ ps
      · have hne : ∀ q ∈ others p ps, q ≠ p := fun q hq => (mem_others.mp hq).2
        have hL : ∀ q ∈ others p ps, PosOf pid c f q := fun q hq =>
          posOf q (hne q hq) (hps q (mem_others.mp hq).1)
        have I1 := rew0 (others p ps) (nodup_others p hn) (fun hh => hne p hh rfl) hL
        rw [claims_map] at I1 ⊢
        have e : ((others p ps).map fun q => aScale (c f) * (tri (c' q)).2.2 +
              (tri (c' q)).1 * ((sched (c f) slot).2.1 - (tri (c' q)).2.1)).sum =
            ((others p ps).map fun q => aScale (c f) * (tri (c q)).2.2 +
              (tri (c q)).1 * ((sched (c f) slot).2.1 - (tri (c q)).2.1)).sum :=
          sum_map_congr fun q hq => by rw [(T.posEq q (hL q hq).1 (hne q hq)).tri]
        rw [sum_map_others (g := fun q => aScale (c f) * (tri (c' q)).2.2 +
              (tri (c' q)).1 * ((sched (c f) slot).2.1 - (tri (c' q)).2.1)) hn hin, e]
        have termp' : aScale (c f) * (tri (c' p)).2.2 + (tri (c' p)).1 * ((sched (c f) slot).2.1 - (tri (c' p)).2.1) ≤
            aScale (c f) * (priorOf (c p)).2.2 +
              (priorOf (c p)).1 * ((sched (c f) slot).2.1 - (priorOf (c p)).2.1) := termp
        omega
      · have hne : ∀ q ∈ ps, q ≠ p := fun q hq e => hin (e ▸ hq)
        have hL : ∀ q ∈ ps, PosOf pid c f q := fun q hq => posOf q (hne q hq) (hps q hq)
        rw [List.map_congr_left (g := fun q => tri (c q)) fun q hq => (T.posEq q (hL q hq).1 (hne q hq)).tri]
        exact If.accrued slot hn hL
  refine ⟨fun q hq => ?_, fun g hg => ?_, fun vv ps fs hps hfs h1 h2 => ?_⟩
  · by_cases e : q = p
    · rw [e, hpf]; exact (farmAcc f).mpr hF
    · have hq' := (T.posAcc q e).mp hq
      rw [key8 q hq' e]
      exact (farmAcc _).mpr (hi.posFarm q hq')
  · have hg' := (farmAcc g).mp hg
    by_cases e : g = f
    · rw [e]; exact If'
    · exact farmInv_other T (fun g' hg'f hpo => hg'f (hpo.2.symm.trans hpf)) hg' e (hi.farm g hg')
  · have h1' : ∀ q ∈ ps, q ≠ p → IsPosRec pid c q ∧ (c ((c q).key 8)).key 16 = vv := fun q hq hne => by
      obtain ⟨a, b⟩ := h1 q hq
      have a' := (T.posAcc q hne).mp a
      rw [key8 q a' hne, sv' _ (hi.posFarm q a')] at b
      exact ⟨a', b⟩
    have h2' : ∀ g ∈ fs, IsFarm adapter pid c g ∧ (c g).key 48 = vv := fun g hg => by
      obtain ⟨a, b⟩ := h2 g hg
      have a' := (farmAcc g).mp a
      rw [(fp' g a').1] at b
      exact ⟨a', b⟩
    have eF : (fs.map fun g => aFunded (c' g) - aPaid (c' g)).sum = (fs.map fun g => aFunded (c g) - aPaid (c g)).sum :=
      sum_map_congr fun g hg => by rw [(fp' g (h2' g hg).1).2.1, (fp' g (h2' g hg).1).2.2]
    rw [eF]
    by_cases ev : vv = v
    · rw [ev] at h1 h1' h2' ⊢
      have bal' : tokenAmount (c' v) = tokenAmount (c v) + amt := h.move.gave (le72 hv165)
      rw [bal']
      by_cases hin : p ∈ ps
      · have hne : ∀ q ∈ others p ps, q ≠ p := fun q hq => (mem_others.mp hq).2
        have hL : ∀ q ∈ others p ps, IsPosRec pid c q ∧ (c ((c q).key 8)).key 16 = v := fun q hq =>
          h1' q (mem_others.mp hq).1 (hne q hq)
        have e : ((others p ps).map fun q => qAmt (c' q)).sum = ((others p ps).map fun q => qAmt (c q)).sum :=
          sum_map_congr fun q hq => (T.posEq q (hL q hq).1 (hne q hq)).amt
        rw [sum_map_others (g := fun q => qAmt (c' q)) hps hin, e, pAmt]
        have := vault0 (others p ps) fs (nodup_others p hps) hfs (fun hh => hne p hh rfl) hL h2'
        omega
      · have hne : ∀ q ∈ ps, q ≠ p := fun q hq e => hin (e ▸ hq)
        have hL : ∀ q ∈ ps, IsPosRec pid c q ∧ (c ((c q).key 8)).key 16 = v := fun q hq => h1' q hq (hne q hq)
        rw [sum_map_congr (g := fun q => qAmt (c q)) fun q hq => (T.posEq q (hL q hq).1 (hne q hq)).amt]
        have := hi.vault v ps fs hps hfs hL h2'
        omega
    · have hin : p ∉ ps := fun hin => ev (by
        have := (h1 p hin).2
        rw [hpf, eSv, pv] at this
        exact this.symm)
      have hne : ∀ q ∈ ps, q ≠ p := fun q hq e => hin (e ▸ hq)
      have hL : ∀ q ∈ ps, IsPosRec pid c q ∧ (c ((c q).key 8)).key 16 = vv := fun q hq => h1' q hq (hne q hq)
      rw [sum_map_congr (g := fun q => qAmt (c q)) fun q hq => (T.posEq q (hL q hq).1 (hne q hq)).amt]
      have I1 := hi.vault vv ps fs hps hfs hL h2'
      rcases vault_held hi hL h2' with ⟨rfl, rfl⟩ | hh
      · exact Nat.zero_le _
      · have et : vv ≠ t := fun e => tNotHeld (e ▸ hh)
        rw [T.amount vv et ev hh.1.le]; exact I1

/-! ## Open -/

/-- A vault under an address the program derives is a token account the program holds. -/
theorem held_of_vault {pid : Key} {a : Account} {A : Key} (h : IsVault a A) (hA : IsPda pid A) : Sealed pid a := by
  have ht := h.token
  obtain ⟨-, -, hk, hd, -, -, hc⟩ := h
  exact ⟨ht, hk ▸ hA, hd, hc⟩

theorem touch_open {pid : Key} {c c' : Chain} {f t v A : Key} {amt : Nat} (hf : (c f).len = 152)
    (hf' : (c' f).len = 152) (ht : 165 ≤ (c t).len) (hv : 165 ≤ (c v).len) (mv : TokMove c c' t v A amt)
    (rest : ∀ k, k ≠ f → k ≠ t → k ≠ v → (c' k).Same (c k)) : Touch pid c c' f f t v := by
  have st := mv.src
  have sv := mv.dst
  have nf : ∀ {a : Account} {L : UInt64}, a.len = L → L ≠ 152 → ¬ FarmAcc pid a := fun h1 h2 h => h2 (h1 ▸ h.2.1)
  have np : ∀ {a : Account} {L : UInt64}, a.len = L → L ≠ 96 → ¬ PosAcc pid a := fun h1 h2 h => h2 (h1 ▸ h.2.1)
  have nfT : ∀ {a : Account}, 165 ≤ a.len → ¬ FarmAcc pid a := fun h1 h => by
    rw [h.2.1] at h1; exact absurd h1 (by decide)
  have npT : ∀ {a : Account}, 165 ≤ a.len → ¬ PosAcc pid a := fun h1 h => by
    rw [h.2.1] at h1; exact absurd h1 (by decide)
  have nh : ∀ {a : Account} {L : UInt64}, a.len = L → L < 165 → ¬ Sealed pid a := fun h1 h2 h =>
    absurd (h1 ▸ h.1.le) (UInt64.not_le.mpr h2)
  have fS : ∀ g, FarmAcc pid (c g) → g ≠ f → (c' g).Same (c g) := fun g hg hgf =>
    rest g hgf (fun e => nfT ht (e ▸ hg)) (fun e => nfT hv (e ▸ hg))
  have pS : ∀ q, PosAcc pid (c q) → q ≠ f → (c' q).Same (c q) := fun q hq hqp =>
    rest q hqp (fun e => npT ht (e ▸ hq)) (fun e => npT hv (e ▸ hq))
  have hW : ∀ k, Held pid (c k) → Held pid (c' k) ∧ tokenMint (c' k) = tokenMint (c k) := fun k hk => by
    have l : 165 ≤ (c k).len := hk.1.le
    by_cases e3 : k = t
    · subst e3; exact heldW_of_same st (by simp) hk
    by_cases e4 : k = v
    · subst e4; exact heldW_of_same sv (by simp) hk
    have e1 : k ≠ f := fun e => by rw [e, hf] at l; exact absurd l (by decide)
    exact heldW_of_same (SameExcept.of_same (rest k e1 e3 e4) []) (by simp) hk
  have hH : ∀ k, Sealed pid (c k) → Sealed pid (c' k) ∧ tokenOwner (c' k) = tokenOwner (c k) ∧
      tokenMint (c' k) = tokenMint (c k) := fun k hk => by
    by_cases e3 : k = t
    · subst e3; exact held_of_same st (by simp) hk
    by_cases e4 : k = v
    · subst e4; exact held_of_same sv (by simp) hk
    have e1 : k ≠ f := fun e => nh hf (by decide) (e ▸ hk)
    exact held_of_same (SameExcept.of_same (rest k e1 e3 e4) []) (by simp) hk
  have mOk : ∀ M, Mint2022Ok (c M).data (c M).len → Mint2022Ok (c' M).data (c' M).len := fun M h => by
    by_cases e1 : M = f
    · subst e1; exact Mint2022Ok.short (by rw [hf']; decide)
    by_cases e3 : M = t
    · subst e3; exact allowed_of_same st (by simp) h
    by_cases e4 : M = v
    · subst e4; exact allowed_of_same sv (by simp) h
    exact allowed_of_same (SameExcept.of_same (rest M e1 e3 e4) []) (by simp) h
  refine ⟨fun k e1 => ?_, fun k e1 => ?_, fun g hg hgf => ?_, fun q hq hqp => ?_, fS, pS, hH, hW,
    fun k h1 h2 hl => ?_, fun k hk hm => by
      unfold MintAllowed at hm ⊢
      have e : (c' k).key 0 = (c k).key 0 := (hH k hk).2.2
      rw [e]; exact mOk _ hm⟩
  · by_cases e3 : k = t
    · subst e3; exact ⟨fun h => absurd h (nfT (st.2.1.symm ▸ ht)), fun h => absurd h (nfT ht)⟩
    by_cases e4 : k = v
    · subst e4; exact ⟨fun h => absurd h (nfT (sv.2.1.symm ▸ hv)), fun h => absurd h (nfT hv)⟩
    exact farmAcc_iff (SameExcept.of_same (rest k e1 e3 e4) [])
  · by_cases e3 : k = t
    · subst e3; exact ⟨fun h => absurd h (npT (st.2.1.symm ▸ ht)), fun h => absurd h (npT ht)⟩
    by_cases e4 : k = v
    · subst e4; exact ⟨fun h => absurd h (npT (sv.2.1.symm ▸ hv)), fun h => absurd h (npT hv)⟩
    exact posAcc_iff (SameExcept.of_same (rest k e1 e3 e4) [])
  · have e3 : g ≠ t := fun e => nfT ht (e ▸ hg)
    have e4 : g ≠ v := fun e => nfT hv (e ▸ hg)
    exact farmEq_of_same (rest g hgf e3 e4) ((rest g hgf e3 e4).2.1.trans hg.2.1)
  · have e3 : q ≠ t := fun e => npT ht (e ▸ hq)
    have e4 : q ≠ v := fun e => npT hv (e ▸ hq)
    exact posEq_of_same (rest q hqp e3 e4) ((rest q hqp e3 e4).2.1.trans hq.2.1)
  · have e1 : k ≠ f := fun e => by rw [e, hf] at hl; exact absurd hl (by decide)
    exact amount_of_same (rest k e1 h1 h2) hl

theorem inv_open {pid : Key} {sg : Key → Prop} {slot : UInt64} {c c' : Chain} {f u t v sv A : Key} (hi : Inv pid c)
    (h : OpenStep pid sg slot c c' f u t v sv A) : Inv pid c' := by
  have hF' : FarmAcc pid (c' f) := h.farm'.1
  have notF : ¬ FarmAcc pid (c f) := fun hf => farmMagic_ne (hf.2.2.symm.trans h.wasNew.2.2)
  have hv165 : 165 ≤ (c v).len := h.rewardVault.le
  have T : Touch pid c c' f f t v := touch_open h.wasNew.2.1 hF'.2.1 h.tokLen hv165 h.move h.rest
  have hpda : IsPda pid A := ⟨_, h.pda⟩
  have np : ∀ {a : Account}, a.len = 152 → ¬ PosAcc pid a := fun h1 hp => by
    have := hp.2.1; rw [h1] at this; exact absurd this (by decide)
  have posAcc : ∀ k, PosAcc pid (c' k) ↔ PosAcc pid (c k) := fun k => by
    by_cases e : k = f
    · rw [e]; exact ⟨fun hp => absurd hp (np hF'.2.1), fun hp => absurd hp (np h.wasNew.2.1)⟩
    · exact T.posAcc k e
  have pne : ∀ q, PosAcc pid (c q) → q ≠ f := fun q hq e => np h.wasNew.2.1 (e ▸ hq)
  have gne : ∀ g, FarmAcc pid (c g) → g ≠ f := fun g hg e => notF (e ▸ hg)
  have tNotHeld : ¬ Sealed pid (c t) := fun hh =>
    h.funder.2 ((h.move.owner (le72 h.tokLen)) ▸ hh.2.1)
  -- positions and their farms are as before
  have posC : ∀ q, PosAcc pid (c' q) → PosAcc pid (c q) ∧ (c' q).key 8 = (c q).key 8 ∧ qAmt (c' q) = qAmt (c q) ∧
      (c ((c q).key 8)).key 16 = (c' ((c' q).key 8)).key 16 := fun q hq => by
    have hq' := (posAcc q).mp hq
    have e := T.posEq q hq' (pne q hq')
    have hg := hi.posFarm q hq'
    refine ⟨hq', e.farm, e.amt, ?_⟩
    rw [e.farm, (T.farmEq _ hg (gne _ hg)).sv]
  -- the new farm
  have svSame : (c' sv).Same (c sv) := h.rest sv (fun e => h.keys.2.2.2.1 e.symm) h.keys.2.2.2.2 h.keys.1
  have svHeld : Sealed pid (c sv) := held_of_vault h.stakeVault hpda
  have rvHeld : Sealed pid (c v) := held_of_vault h.rewardVault hpda
  have fund := h.budget
  have eFund : aFunded (c' f) = adapter.funded (c' f) := rfl
  have If' : FarmInv pid c' f := by
    obtain ⟨hs1, hs2, -⟩ := held_of_same (SameExcept.of_same svSame []) (by simp) svHeld
    obtain ⟨hr1, hr2, -⟩ := T.held v rvHeld
    have noPos : ∀ ps : List Key, (∀ q ∈ ps, PosOf pid c' f q) → ps = [] := fun ps hps => by
      cases ps with
      | nil => rfl
      | cons q l =>
        obtain ⟨hq, hk⟩ := hps q (List.mem_cons_self ..)
        obtain ⟨hq', e, -, -⟩ := posC q hq
        exact absurd (hi.posFarm q hq') (by rw [← e, hk]; exact notF)
    have z120 : aAcc (c' f) = 0 := by unfold aAcc; rw [h.zero'.1]; rfl
    have z128 : aCarry (c' f) = 0 := by unfold aCarry; rw [h.zero'.2.1]; rfl
    have z136 : aTotal (c' f) = 0 := by unfold aTotal; rw [h.zero'.2.2.1]; rfl
    have z144 : aPaid (c' f) = 0 := by unfold aPaid; rw [h.zero'.2.2.2]; rfl
    have eLast : aLast (c' f) = aStart (c' f) := by unfold aLast aStart; rw [h.last']
    refine ⟨by rw [h.farm'.2.1, h.farm'.2.2]; exact h.keys.1, by rw [h.farm'.2.1]; exact hs1,
      by rw [h.farm'.2.2]; exact hr1,
      ⟨A, h.pda, by rw [h.farm'.2.1, hs2]; exact h.stakeVault.2.2.1, by rw [h.farm'.2.2, hr2]; exact h.rewardVault.2.2.1⟩,
      ?_, by rw [eLast]; exact Nat.le_refl _, by rw [eLast]; exact Nat.le_of_lt h.schedule.2,
      fun ps hn hps => ?_, fun ps hn hps => ?_,
      by rw [h.farm'.2.2]; exact T.allowed v rvHeld (h.mintOk (le72 hv165)), Or.inl z136⟩
    · show 0 < ((c' f).u64 104).toNat
      rw [h.scale']
      exact Nat.div_pos (by omega) fund.1
    · rw [noPos ps hps]; exact Nat.zero_le _
    · rw [noPos ps hps, z144, z128]
      show 0 + _ ≤ _
      simp
  refine ⟨fun q hq => ?_, fun g hg => ?_, fun vv ps fs hps hfs h1 h2 => ?_⟩
  · obtain ⟨hq', e, -, -⟩ := posC q hq
    rw [e]
    have hg := hi.posFarm q hq'
    exact (T.farmAcc _ (gne _ hg)).mpr hg
  · by_cases e : g = f
    · rw [e]; exact If'
    · have hg' := (T.farmAcc g e).mp hg
      exact farmInv_other T (fun g' _ hpo => np hF'.2.1 hpo.1) hg' e (hi.farm g hg')
  · have h1' : ∀ q ∈ ps, IsPosRec pid c q ∧ (c ((c q).key 8)).key 16 = vv := fun q hq => by
      obtain ⟨a, b⟩ := h1 q hq
      obtain ⟨hq', -, -, e⟩ := posC q a
      exact ⟨hq', e.trans b⟩
    have eP : (ps.map fun q => qAmt (c' q)).sum = (ps.map fun q => qAmt (c q)).sum :=
      sum_map_congr fun q hq => (posC q (h1 q hq).1).2.2.1
    rw [eP]
    have h2' : ∀ g ∈ fs, g ≠ f → IsFarm adapter pid c g ∧ (c g).key 48 = vv := fun g hg hne => by
      obtain ⟨a, b⟩ := h2 g hg
      have a' := (T.farmAcc g hne).mp a
      rw [(T.farmEq g a' hne).rv] at b
      exact ⟨a', b⟩
    have fo : ∀ g ∈ fs, g ≠ f → aFunded (c' g) - aPaid (c' g) = aFunded (c g) - aPaid (c g) := fun g hg hne => by
      rw [(T.farmEq g (h2' g hg hne).1 hne).funded, (T.farmEq g (h2' g hg hne).1 hne).paid]
    have z144 : aPaid (c' f) = 0 := by unfold aPaid; rw [h.zero'.2.2.2]; rfl
    by_cases ev : vv = v
    · rw [ev] at h1' h2' ⊢
      have bal' : tokenAmount (c' v) = tokenAmount (c v) + aFunded (c' f) := h.move.gave (le72 hv165)
      rw [bal']
      by_cases hin : f ∈ fs
      · have hne : ∀ g ∈ others f fs, g ≠ f := fun g hg => (mem_others.mp hg).2
        have hL : ∀ g ∈ others f fs, IsFarm adapter pid c g ∧ (c g).key 48 = v := fun g hg =>
          h2' g (mem_others.mp hg).1 (hne g hg)
        have e : ((others f fs).map fun g => aFunded (c' g) - aPaid (c' g)).sum =
            ((others f fs).map fun g => aFunded (c g) - aPaid (c g)).sum :=
          sum_map_congr fun g hg => fo g (mem_others.mp hg).1 (hne g hg)
        rw [sum_map_others (g := fun g => aFunded (c' g) - aPaid (c' g)) hfs hin, e, z144]
        have := hi.vault v ps (others f fs) hps (nodup_others f hfs) h1' hL
        omega
      · have hne : ∀ g ∈ fs, g ≠ f := fun g hg e => hin (e ▸ hg)
        rw [sum_map_congr (g := fun g => aFunded (c g) - aPaid (c g)) fun g hg => fo g hg (hne g hg)]
        have := hi.vault v ps fs hps hfs h1' (fun g hg => h2' g hg (hne g hg))
        omega
    · have hin : f ∉ fs := fun hin => ev ((h2 f hin).2.symm.trans h.farm'.2.2)
      have hne : ∀ g ∈ fs, g ≠ f := fun g hg e => hin (e ▸ hg)
      have hL : ∀ g ∈ fs, IsFarm adapter pid c g ∧ (c g).key 48 = vv := fun g hg => h2' g hg (hne g hg)
      rw [sum_map_congr (g := fun g => aFunded (c g) - aPaid (c g)) fun g hg => fo g hg (hne g hg)]
      have I1 := hi.vault vv ps fs hps hfs h1' hL
      rcases vault_held hi h1' hL with ⟨rfl, rfl⟩ | hh
      · exact Nat.zero_le _
      · have et : vv ≠ t := fun e => tNotHeld (e ▸ hh)
        rw [T.amount vv et ev hh.1.le]; exact I1

/-! ## Every chain that can come about -/

theorem inv_step {pid : Key} {sg : Key → Prop} {slot : UInt64} {c c' : Chain} (hi : Inv pid c)
    (h : FarmStep pid sg slot c c') : Inv pid c' := by
  cases h with
  | openFarm h => exact inv_open hi h
  | stake h => exact inv_stake hi h
  | claim h => exact inv_claim hi h
  | exit h => exact inv_exit hi h

theorem inv_reach {pid : Key} {c : Chain} (h : Reach (ofSource entrypoint) pid c) : Inv pid c := by
  induction h with
  | init c h0 => exact inv_init h0
  | step _ hs ih => exact inv_step ih (lift hs)
  | env _ he ih => exact inv_env ih he

end LeanFarms
