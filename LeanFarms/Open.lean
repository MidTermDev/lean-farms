import LeanFarms.Source

/-!
# What Open does
-/

namespace LeanFarms

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math FarmSafety

/-! ## Open -/

/-- The budget an Open's data asks for: `rate * (end - start)`. -/
def budgetOf (s : SvmState) (ixPtr : Ptr) : Nat :=
  (s.readU64 (ixPtr + 2)).toNat * ((s.readU64 (ixPtr + 18)).toNat - (s.readU64 (ixPtr + 10)).toNat)

/-- A successful Open. The farm account signed, is the program's, of a farm's size, and was not opened before; the
funder signed; the authority did not sign; the token program and the reward mint are ones `checkToken` accepts;
both vaults are plain token accounts owned by the authority, and they are two accounts; the schedule starts no earlier than the clock's slot and ends
later; the budget `rate * (end - start)` is not zero and fits in 64 bits. The record now holds the vaults, the
schedule and an empty state. Exactly the budget moved from the funder's token
account to the reward vault, by a transfer the funder signed. And the program signed a transfer (of nothing) for the
authority with the seeds `["farm", farm key, bump]`: under Agave's signer rule the authority is the address those
seeds derive. Nothing else changed. -/
structure OpenDone (farm funder funderTok rewardVault rewardMint auth tokProg stakeVault : AccountView)
    (progId ixPtr : Ptr) (s s' : SvmState) : Prop where
  farmSigned : s.readU8 (farm + 1) ≠ 0
  farmWritable : s.readU8 (farm + 2) ≠ 0
  farmOwner : key s (farm + 40) = key s progId
  farmLen : s.readU64 (farm + 80) = farmSize
  farmNew : s.readU64 (farm + 88) = 0
  funderSigned : s.readU8 (funder + 1) ≠ 0
  tokLen : 165 ≤ s.readU64 (funderTok + 80)
  tokOwner : key s (funder + 8) = key s (funderTok + 120)
  authUnsigned : s.readU8 (auth + 1) = 0
  tokenOk : TokOk s tokProg rewardMint
  stakeVaultOk : VaultOk s stakeVault auth
  rewardVaultOk : VaultOk s rewardVault auth
  distinct : key s (stakeVault + 8) ≠ key s (rewardVault + 8)
  schedule : s.slot.toNat ≤ (s.readU64 (ixPtr + 10)).toNat ∧
    (s.readU64 (ixPtr + 10)).toNat < (s.readU64 (ixPtr + 18)).toNat
  budget : 0 < budgetOf s ixPtr ∧ budgetOf s ixPtr < 2 ^ 64
  magic' : s'.readU64 (farm + 88) = farmMagic
  bump' : s'.readU64 (farm + 96) = (s.readU8 (ixPtr + 1)).toUInt64
  stakeVault' : key s' (farm + 104) = key s (stakeVault + 8)
  rewardVault' : key s' (farm + 136) = key s (rewardVault + 8)
  rate' : s'.readU64 (farm + 168) = s.readU64 (ixPtr + 2)
  start' : s'.readU64 (farm + 176) = s.readU64 (ixPtr + 10)
  end' : s'.readU64 (farm + 184) = s.readU64 (ixPtr + 18)
  spare' : s'.readU64 (farm + 192) = 0
  last' : s'.readU64 (farm + 200) = s.readU64 (ixPtr + 10)
  acc' : s'.readU64 (farm + 208) = 0
  carry' : s'.readU64 (farm + 216) = 0
  total' : s'.readU64 (farm + 224) = 0
  paid' : s'.readU64 (farm + 232) = 0
  funded : ∃ b : UInt64, b.toNat = budgetOf s ixPtr ∧ Moved s s' funderTok rewardMint rewardVault funder b
  pda : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (farm + 8) 32, ⟨#[s.readU8 (ixPtr + 1)]⟩] pid =
      some (bytesAt s.mem (auth + 8) 32)
  frame : Frame s s' s.stackSp [(farm + 96, 8), (farm + 88, 8), (farm + 136, 32), (farm + 104, 32), (farm + 200, 8),
    (farm + 192, 8), (farm + 184, 8), (farm + 176, 8), (farm + 168, 8), (farm + 232, 8), (farm + 224, 8),
    (farm + 216, 8), (farm + 208, 8), (funderTok + 152, 8), (rewardVault + 152, 8), (rewardVault + 152, 8),
    (funderTok + 152, 8)]

/-- The first five words Open stores after the two keys, read back. -/
theorem open_readbackA (t3 : SvmState) (farm v1 v2 v3 v4 v5 : UInt64) (hf : farm.toNat + 2 ^ 24 < 2 ^ 64)
    {t : SvmState}
    (ht : (((((t3.writeU64 (farm + 168) v1).writeU64 (farm + 176) v2).writeU64 (farm + 184) v3).writeU64
      (farm + 192) v4).writeU64 (farm + 200) v5) = t) :
    t.readU64 (farm + 168) = v1 ∧ t.readU64 (farm + 176) = v2 ∧ t.readU64 (farm + 184) = v3 ∧
    t.readU64 (farm + 192) = v4 ∧ t.readU64 (farm + 200) = v5 := by
  rw [← ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rdback

/-- The last four, and the first five seen through them. -/
theorem open_readbackB (tA : SvmState) (farm v6 v7 v8 v9 : UInt64) (hf : farm.toNat + 2 ^ 24 < 2 ^ 64)
    {t : SvmState}
    (ht : ((((tA.writeU64 (farm + 208) v6).writeU64 (farm + 216) v7).writeU64 (farm + 224) v8).writeU64
      (farm + 232) v9) = t) :
    t.readU64 (farm + 168) = tA.readU64 (farm + 168) ∧ t.readU64 (farm + 176) = tA.readU64 (farm + 176) ∧
    t.readU64 (farm + 184) = tA.readU64 (farm + 184) ∧ t.readU64 (farm + 192) = tA.readU64 (farm + 192) ∧
    t.readU64 (farm + 200) = tA.readU64 (farm + 200) ∧
    (t.readU64 (farm + 208) = v6 ∧ t.readU64 (farm + 216) = v7 ∧ t.readU64 (farm + 224) = v8 ∧
      t.readU64 (farm + 232) = v9) := by
  rw [← ht]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rdback

set_option maxHeartbeats 16000000 in
theorem open_ok {farm funder funderTok rewardVault rewardMint auth tokProg stakeVault : AccountView}
    {progId ixPtr : Ptr} {s s' : SvmState} {u : Unit} (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hT2 : TransferChecked2022Spec s.cpiHandler)
    (hl : Layout s farm funder funderTok rewardVault rewardMint auth tokProg stakeVault)
    (h : openFarm farm funder funderTok rewardVault rewardMint auth tokProg stakeVault progId ixPtr s = .ok u s') :
    OpenDone farm funder funderTok rewardVault rewardMint auth tokProg stakeVault progId ixPtr s s' := by
  obtain ⟨hsp, h0, h01, h12, h23, h34, h45, h56, h67, hi, len2, len3, len4, -⟩ := hl
  unfold openFarm loadU64 loadU8 storeU64 AccountView.readDataU8 AccountView.readDataU64 AccountView.dataLen
    AccountView.dataPtr AccountView.keyPtr at h
  simp only [ABI.accDataOffset, ABI.accKeyOffset, ABI.accDataLenOffset, fBump, fStakeVault, fRewardVault, fRate,
    fStart, fEnd, fSpare, fLast, fAcc, fAccW, fTotal, fPaid, UInt64.reduceAdd, UInt64.add_assoc, UInt64.add_zero]
    at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨c1, hs⟩ := requireSigner_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨c2, hs⟩ := requireWritable_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨c3, hs⟩ := requireOwner_ok h1; rw [hs] at h
  replace h := load64_ok h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨c4, hs⟩ := require_ok h1; rw [hs] at h
  replace h := load64_ok h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨c5, hs⟩ := require_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨c6, hs⟩ := requireSigner_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨htl, hs⟩ := checkTokenAccount_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hown, hs⟩ := requireKey_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb
  simp only [AccountView.isSigner, ABI.accIsSignerOffset, bind_apply, rawLoadU8_apply, pure_apply,
    SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨c7, hs⟩ := require_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨c8, hs⟩ := checkToken_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨c9, hs⟩ := checkVault_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨c10, hs⟩ := checkVault_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨c11, hs⟩ := requireDistinct_ok h1; rw [hs] at h
  replace h := load8_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load8_ok h
  have hb := bind_ok h; clear h; obtain ⟨now, s1, h1, h⟩ := hb; obtain ⟨rfl, sc⟩ := clockSlot_ok (by omega) (by omega) h1
  have hb := bind_ok h; clear h; obtain ⟨_, s2, h2, h⟩ := hb; obtain ⟨c12, hs⟩ := require_ok h2; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨b, s2, h2, h⟩ := hb; obtain ⟨hb, hb2, hs⟩ := checkedMul64_ok h2; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s2, h2, h⟩ := hb; obtain ⟨c13, hs⟩ := require_ok h2; rw [hs] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c12
  have hstart := UInt64.le_iff_toNat_le.mp c12.1
  have hend := UInt64.lt_iff_toNat_lt.mp c12.2
  have hsub : (s.readU64 (ixPtr + 18) - s.readU64 (ixPtr + 10)).toNat =
      (s.readU64 (ixPtr + 18)).toNat - (s.readU64 (ixPtr + 10)).toNat := sub_toNat (by omega)
  have hbud : b.toNat = budgetOf s ixPtr := by unfold budgetOf; rw [hb, hsub]
  have hb0 : b.toNat ≠ 0 := fun e => (bne_iff_ne.mp c13) (UInt64.toNat_inj.mp (by rw [e]; rfl))
  store; store
  generalize ht1 : (s1.writeU64 (farm + 88) farmMagic).writeU64 (farm + 96) (s.readU8 (ixPtr + 1)).toUInt64 = t1 at h
  have hf1 : Frame s t1 s.stackSp [(farm + 96, 8), (farm + 88, 8)] := by
    rw [← ht1]; exact ((Frame.of_scratch sc).write64 _ _ (by addr)).write64 _ _ (by addr)
  have hh1 : t1.cpiHandler = s.cpiHandler := by rw [← ht1]; exact sc.handler
  have hsp1 : t1.stackSp = s1.stackSp := by rw [← ht1]; rfl
  have hb := bind_ok h; clear h; obtain ⟨_, t2, hk1, h⟩ := hb
  have hb := bind_ok h; clear h; obtain ⟨_, t3, hk2, h⟩ := hb
  obtain ⟨kf, -, rest2⟩ := copyKey_ok (by addr) hk1
  obtain ⟨ko, -, rest3⟩ := copyKey_ok (by addr) hk2
  have hh3 : t3.cpiHandler = s.cpiHandler := ((handler_of_rest rest3).trans (handler_of_rest rest2)).trans hh1
  have hsp3 : t3.stackSp = s1.stackSp := ((stackSp_of_rest rest3).trans (stackSp_of_rest rest2)).trans hsp1
  store; store; store; store; store
  generalize htA : (((((t3.writeU64 (farm + 168) (s.readU64 (ixPtr + 2))).writeU64 (farm + 176)
    (s.readU64 (ixPtr + 10))).writeU64 (farm + 184) (s.readU64 (ixPtr + 18))).writeU64 (farm + 192)
    (0)).writeU64 (farm + 200) (s.readU64 (ixPtr + 10))) = tA at h
  store; store; store; store
  generalize ht : ((((tA.writeU64 (farm + 208) 0).writeU64 (farm + 216) 0).writeU64 (farm + 224) 0).writeU64
    (farm + 232) 0) = t at h
  have hf13 : Frame t1 t3 s.stackSp [(farm + 136, 32), (farm + 104, 32)] :=
    ((Frame.refl t1 _).copyKey (by addr) hk1).copyKey (by addr) hk2
  have hf23 : Frame t2 t3 s.stackSp [(farm + 136, 32)] := (Frame.refl t2 _).copyKey (by addr) hk2
  have hf3A : Frame t3 tA s.stackSp [(farm + 200, 8), (farm + 192, 8), (farm + 184, 8), (farm + 176, 8),
      (farm + 168, 8)] := by
    rw [← htA]
    exact (((((Frame.refl t3 _).write64 _ _ (by addr)).write64 _ _ (by addr)).write64 _ _ (by addr)).write64 _ _
      (by addr)).write64 _ _ (by addr)
  have hfAt : Frame tA t s.stackSp [(farm + 232, 8), (farm + 224, 8), (farm + 216, 8), (farm + 208, 8)] := by
    rw [← ht]
    exact ((((Frame.refl tA _).write64 _ _ (by addr)).write64 _ _ (by addr)).write64 _ _ (by addr)).write64 _ _
      (by addr)
  have hf3t : Frame t3 t s.stackSp [(farm + 200, 8), (farm + 192, 8), (farm + 184, 8), (farm + 176, 8),
      (farm + 168, 8), (farm + 232, 8), (farm + 224, 8), (farm + 216, 8), (farm + 208, 8)] := hf3A.trans hfAt
  have hf : Frame s t s.stackSp [(farm + 96, 8), (farm + 88, 8), (farm + 136, 32), (farm + 104, 32),
      (farm + 200, 8), (farm + 192, 8), (farm + 184, 8), (farm + 176, 8), (farm + 168, 8), (farm + 232, 8),
      (farm + 224, 8), (farm + 216, 8), (farm + 208, 8)] := (hf1.trans hf13).trans hf3t
  have hh : t.cpiHandler = s.cpiHandler := by rw [← ht, ← htA]; exact hh3
  have hts : t.stackSp = s1.stackSp := by rw [← ht, ← htA]; exact hsp3
  have spge := sc.sp_ge; have sple := sc.sp_le
  -- the funding transfer
  have hb := bind_ok h; clear h; obtain ⟨_, sA, hA, h⟩ := hb
  obtain ⟨hmvA, hfA, hspA, hhA⟩ := transfer_frame hT hT2 c8 hh (by rw [hts]; omega) (by rw [hts]; omega) hf
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by omega) ⟨len2, len3⟩
    (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges)
    (by unfold Clear; ranges) (UInt64.le_iff_toNat_le.mp len4) (by ranges) hA
  have hfsA := hf.trans hfA
  have hspA' : sA.stackSp.toNat ≤ s.stackSp.toNat := by rw [hts] at hspA; omega
  -- the signed transfer of nothing
  have e2 : (funderTok + 80).toNat = funderTok.toNat + 80 := by addr
  have e3 : (rewardVault + 80).toNat = rewardVault.toNat + 80 := by addr
  have e4 : (rewardMint + 80).toNat = rewardMint.toNat + 80 := by addr
  have c8A : TokOk sA tokProg rewardMint := TokOk.frame hfsA hspA' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by unfold Clear; ranges) (by unfold Clear; ranges) (UInt64.le_iff_toNat_le.mp len4) (by ranges) c8
  obtain ⟨hmvB, hfB, hpda, -, -⟩ := transferSigned_frame (s := sA) (t := sA) (ws := []) (hhA ▸ hT) (hhA ▸ hT2) c8A rfl
    (by rw [hts] at hspA; omega) (Nat.le_refl _) (Frame.refl sA _)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by addr, by addr⟩ (by omega)
    (by rw [hfsA.read64 (by omega) (by omega) (by ranges), hfsA.read64 (by omega) (by omega) (by ranges)]
        exact ⟨len3, len2⟩)
    (fun _ hw => nomatch hw) (fun _ hw => nomatch hw) (fun _ hw => nomatch hw) (fun _ hw => nomatch hw)
    (fun _ hw => nomatch hw) (fun _ hw => nomatch hw)
    (by rw [hfsA.read64 (by omega) (by omega) (by ranges)]; exact UInt64.le_iff_toNat_le.mp len4)
    (fun _ hw => nomatch hw) h
  have hfB' : Frame sA s' s.stackSp [(rewardVault + 152, 8), (funderTok + 152, 8)] :=
    hfB.weaken hspA' (fun _ hw => hw)
  -- the stored record, read back
  have rt : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → p.toNat + 8 < 2 ^ 64 →
      farm.toNat ≤ p.toNat → p.toNat + 8 ≤ farm.toNat + 10336 → s'.readU64 p = t.readU64 p := fun p h1 h2 h3 h4 =>
    (hfB'.read64 h1 (by omega) (by ranges)).trans (hfA.read64 h1 (by omega) (by ranges))
  have r3 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → p.toNat + 8 < 2 ^ 64 →
      (p.toNat + 8 ≤ farm.toNat + 168 ∨ farm.toNat + 240 ≤ p.toNat) → t.readU64 p = t3.readU64 p :=
    fun p h1 h2 h3 => hf3t.read64 h1 (by omega) (by ranges)
  have r1 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → p.toNat + 8 < 2 ^ 64 →
      (p.toNat + 8 ≤ farm.toNat + 104 ∨ farm.toNat + 168 ≤ p.toNat) → t3.readU64 p = t1.readU64 p :=
    fun p h1 h2 h3 => hf13.read64 h1 (by omega) (by ranges)
  have rb1 : t1.readU64 (farm + 88) = farmMagic ∧ t1.readU64 (farm + 96) = (s.readU8 (ixPtr + 1)).toUInt64 := by
    rw [← ht1]
    refine ⟨?_, ?_⟩ <;> rdback
  have rb : t.readU64 (farm + 168) = s.readU64 (ixPtr + 2) ∧ t.readU64 (farm + 176) = s.readU64 (ixPtr + 10) ∧
      t.readU64 (farm + 184) = s.readU64 (ixPtr + 18) ∧ t.readU64 (farm + 192) = 0 ∧
      t.readU64 (farm + 200) = s.readU64 (ixPtr + 10) ∧ t.readU64 (farm + 208) = 0 ∧ t.readU64 (farm + 216) = 0 ∧
      t.readU64 (farm + 224) = 0 ∧ t.readU64 (farm + 232) = 0 := by
    have hfi : farm.toNat + 2 ^ 24 < 2 ^ 64 := by omega
    have hA : tA.readU64 (farm + 168) = s.readU64 (ixPtr + 2) ∧ tA.readU64 (farm + 176) = s.readU64 (ixPtr + 10) ∧
        tA.readU64 (farm + 184) = s.readU64 (ixPtr + 18) ∧ tA.readU64 (farm + 192) = 0 ∧
        tA.readU64 (farm + 200) = s.readU64 (ixPtr + 10) := open_readbackA _ _ _ _ _ _ _ hfi htA
    have hB := open_readbackB _ _ _ _ _ _ hfi ht
    exact ⟨hB.1 ▸ hA.1, hB.2.1 ▸ hA.2.1, hB.2.2.1 ▸ hA.2.2.1, hB.2.2.2.1 ▸ hA.2.2.2.1, hB.2.2.2.2.1 ▸ hA.2.2.2.2,
      hB.2.2.2.2.2⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := rb
  have kt : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → farm.toNat + 104 ≤ p.toNat →
      p.toNat + 32 ≤ farm.toNat + 168 → key s' p = key t3 p := fun p h1 h2 h3 =>
    ((hfB'.key h1 (by omega) (by ranges)).trans (hfA.key h1 (by omega) (by ranges))).trans
      (hf3t.key h1 (by omega) (by ranges))
  refine ⟨c1, c2, c3, by simpa using c4, by simpa using c5, c6, htl, hown, by simpa using c7, c8, c9, c10, c11,
    ⟨hstart, hend⟩, ⟨by rw [← hbud]; omega, by rw [← hbud]; exact b.toNat_lt⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ⟨b, hbud, ?_⟩, fun cs pid hAg hns => ?_, hfsA.trans hfB'⟩
  · rw [rt _ (by addr) (by addr) (by addr) (by addr), r3 _ (by addr) (by addr) (by addr),
      r1 _ (by addr) (by addr) (by addr), rb1.1]
  · rw [rt _ (by addr) (by addr) (by addr) (by addr), r3 _ (by addr) (by addr) (by addr),
      r1 _ (by addr) (by addr) (by addr), rb1.2]
  · rw [kt _ (by addr) (by addr) (by addr), hf23.key (by addr) (by addr) (by ranges), kf,
      hf1.key (by addr) (by addr) (by ranges)]
  · rw [kt _ (by addr) (by addr) (by addr), ko,
      ((Frame.refl t1 s.stackSp).copyKey (by addr) hk1).key (by addr) (by addr) (by ranges),
      hf1.key (by addr) (by addr) (by ranges)]
  · rw [rt _ (by addr) (by addr) (by addr) (by addr), q1]
  · rw [rt _ (by addr) (by addr) (by addr) (by addr), q2]
  · rw [rt _ (by addr) (by addr) (by addr) (by addr), q3]
  · rw [rt _ (by addr) (by addr) (by addr) (by addr), q4]
  · rw [rt _ (by addr) (by addr) (by addr) (by addr), q5]
  · rw [rt _ (by addr) (by addr) (by addr) (by addr), q6]
  · rw [rt _ (by addr) (by addr) (by addr) (by addr), q7]
  · rw [rt _ (by addr) (by addr) (by addr) (by addr), q8]
  · rw [rt _ (by addr) (by addr) (by addr) (by addr), q9]
  · have z : (0 : UInt64).toNat = 0 := rfl
    have d1 := hmvB.dst'; have d2 := hmvB.src'
    rw [z, Nat.add_zero] at d1; rw [z, Nat.sub_zero] at d2
    exact ⟨hmvA.srcMint, hmvA.dstMint, hmvA.srcOwner, hmvA.le, d1.trans hmvA.src', d2.trans hmvA.dst'⟩
  · have ea : bytesAt sA.mem (auth + 8) 32 = bytesAt s.mem (auth + 8) 32 :=
      hfsA.bytesAt (by addr) (by addr) (by ranges)
    have ek : bytesAt sA.mem (farm + 8) 32 = bytesAt s.mem (farm + 8) 32 :=
      hfsA.bytesAt (by addr) (by addr) (by ranges)
    have := hpda cs pid (hhA ▸ hAg) (ea ▸ hns)
    rwa [ea, ek] at this

end LeanFarms
