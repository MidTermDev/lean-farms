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
    (h2 : ∀ f ∈ fs, IsFarm adapter pid c f ∧ (c f).key 48 = v) : (ps = [] ∧ fs = []) ∨ Held pid (c v) := by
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
  have hv165 : (c v).len = 165 := by rw [h.vault]; exact If.svHeld.1.2.1
  have T : Touch pid c c' f p t v :=
    touch_of hF.2.1 h.farm' (by decide) hP.2.1 (h.pos'.2.1.trans hP.2.1) h.tokLen hv165 (Or.inr h.move) h.rest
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
    exact (T.farmAcc _).mpr (hi.posFarm q hq')
  · have hg' := (T.farmAcc g).mp hg
    by_cases e : g = f
    · rw [e]
      obtain ⟨A', hA, o1, o2⟩ := If.auth
      obtain ⟨hs1, hs2, -⟩ := T.held _ If.svHeld
      obtain ⟨hr1, hr2, -⟩ := T.held _ If.rvHeld
      refine ⟨by rw [eSv, eRv]; exact If.vaultsNe, by rw [eSv]; exact hs1, by rw [eRv]; exact hr1,
        ⟨A', by rw [eBump]; exact hA, by rw [eSv, hs2]; exact o1, by rw [eRv, hr2]; exact o2⟩,
        by rw [eScale]; exact If.scale, by rw [eStart, eLast]; exact If.start_le,
        by rw [eLast, eEnd]; exact If.le_end, fun ps hn hps => ?_, fun ps hn hps => ?_⟩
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
    · exact farmInv_other T hpf hg' e (hi.farm g hg')
  · have h1' : ∀ q ∈ ps, IsPosRec pid c q ∧ (c ((c q).key 8)).key 16 = vv := fun q hq => by
      obtain ⟨a, b⟩ := h1 q hq
      have a' := (posAcc q).mp a
      rw [key8 q a', sv' _ (hi.posFarm q a')] at b
      exact ⟨a', b⟩
    have h2' : ∀ g ∈ fs, IsFarm adapter pid c g ∧ (c g).key 48 = vv := fun g hg => by
      obtain ⟨a, b⟩ := h2 g hg
      have a' := (T.farmAcc g).mp a
      rw [(fp' g a').1] at b
      exact ⟨a', b⟩
    have eF : (fs.map fun g => aFunded (c' g) - aPaid (c' g)).sum = (fs.map fun g => aFunded (c g) - aPaid (c g)).sum :=
      sum_map_congr fun g hg => by rw [(fp' g (h2' g hg).1).2.1, (fp' g (h2' g hg).1).2.2]
    rw [eF]
    have pv : (c ((c p).key 8)).key 16 = v := by rw [h.posFarm, h.vault]
    by_cases ev : vv = v
    · subst ev
      have bal' : tokenAmount (c' vv) = tokenAmount (c vv) - qAmt (c p) := (h.move.took (by rw [hv165]; decide)).2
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
          have : tokenAmount (c' vv) = tokenAmount (c vv) + qAmt (c p) := h.move.gave (by rw [h.tokLen]; decide)
          omega
        · rw [T.amount vv et ev hh.1.2.1]; exact I1

end LeanFarms
