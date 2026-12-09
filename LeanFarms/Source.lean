import LeanFarms.Calls

/-!
# What each instruction does

For each instruction, a theorem about every successful run of its source on the accounts parsed: what was checked
of the state `s` before, what the new records hold, what the token program moved, and that no other byte of
the accounts changed (`Frame`). Assumed: the token program's `TransferChecked` as Kit specifies it
(`TransferCheckedSpec`) and where the loader puts the stack and the accounts (`Layout`).
-/

namespace LeanFarms

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math FarmSafety

/-- Where the loader puts things: the stack (with 2,048 bytes of it) below the first account, each account at
least 10,336 bytes after the one before (an account's entry is that long before its data), the last well below
the end of memory, and the data of the accounts that may be token accounts within Solana's 10 MiB. -/
structure Layout (s : SvmState) (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) : Prop where
  sp : 2048 ≤ s.stackSp.toNat
  h0 : s.stackSp.toNat ≤ a0.toNat
  h01 : a0.toNat + 10336 ≤ a1.toNat
  h12 : a1.toNat + 10336 ≤ a2.toNat
  h23 : a2.toNat + 10336 ≤ a3.toNat
  h34 : a3.toNat + 10336 ≤ a4.toNat
  h45 : a4.toNat + 10336 ≤ a5.toNat
  h56 : a5.toNat + 10336 ≤ a6.toNat
  h67 : a6.toNat + 10336 ≤ a7.toNat
  hi : a7.toNat + 2 ^ 24 < 2 ^ 64
  len2 : s.readU64 (a2 + 80) ≤ 10485760
  len3 : s.readU64 (a3 + 80) ≤ 10485760
  len4 : s.readU64 (a4 + 80) ≤ 10485760
  len5 : s.readU64 (a5 + 80) ≤ 10485760

/-! ## The checks -/

/-- A writable, opened farm of the program whose id is at `progId`. -/
def FarmOk (s : SvmState) (farm : AccountView) (progId : Ptr) : Prop :=
  s.readU8 (farm + 2) ≠ 0 ∧ key s (farm + 40) = key s progId ∧ s.readU64 (farm + 80) = farmSize ∧
  s.readU64 (farm + 88) = farmMagic

/-- A writable account of the program, of a position's size. -/
def PosAccountOk (s : SvmState) (pos : AccountView) (progId : Ptr) : Prop :=
  s.readU8 (pos + 2) ≠ 0 ∧ key s (pos + 40) = key s progId ∧ s.readU64 (pos + 80) = posSize

/-- A position of this farm and this user, who signed. -/
def PosOk (s : SvmState) (pos farm user : AccountView) (progId : Ptr) : Prop :=
  PosAccountOk s pos progId ∧ s.readU64 (pos + 88) = posMagic ∧ key s (farm + 8) = key s (pos + 96) ∧
  key s (user + 8) = key s (pos + 128) ∧ s.readU8 (user + 1) ≠ 0

/-- A vault as Open accepts it: a token account of SPL Token or of Token-2022, of 165 bytes or of 170 with the
immutable-owner extension alone, owned by the authority, with no delegate, initialized and not frozen, not native,
with no close authority. -/
def VaultOk (s : SvmState) (vault auth : AccountView) : Prop :=
  (key s (vault + 40) = tokenProgramKey ∨ key s (vault + 40) = token2022Key) ∧
  (s.readU64 (vault + 80) = 165 ∨
    (s.readU64 (vault + 80) = 170 ∧ s.readU8 (vault + 253) = 2 ∧ s.readU32 (vault + 254) = 7)) ∧
  key s (auth + 8) = key s (vault + 120) ∧
  s.readU32 (vault + 160) = 0 ∧ s.readU8 (vault + 196) = 1 ∧ s.readU32 (vault + 197) = 0 ∧
  s.readU32 (vault + 217) = 0

theorem load32_ok {β : Type} {p : Ptr} {f : UInt32 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU32 p >>= f) s = .ok b s') : f (s.readU32 p) s = .ok b s' := h

theorem checkFarm_ok {farm : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkFarm farm progId s = .ok u s') : FarmOk s farm progId ∧ s' = s := by
  unfold checkFarm AccountView.dataLen AccountView.readDataU64 at h
  simp only [ABI.accDataLenOffset, ABI.accDataOffset, UInt64.reduceAdd] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hw, hs⟩ := requireWritable_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨ho, hs⟩ := requireOwner_ok h1; rw [hs] at h
  replace h := load64_ok h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hl, hs⟩ := require_ok h1; rw [hs] at h
  replace h := load64_ok h
  obtain ⟨hm, hs⟩ := require_ok h
  exact ⟨⟨hw, ho, by simpa using hl, by simpa using hm⟩, hs⟩

theorem checkPosAccount_ok {pos : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkPosAccount pos progId s = .ok u s') : PosAccountOk s pos progId ∧ s' = s := by
  unfold checkPosAccount AccountView.dataLen at h
  simp only [ABI.accDataLenOffset] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hw, hs⟩ := requireWritable_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨ho, hs⟩ := requireOwner_ok h1; rw [hs] at h
  replace h := load64_ok h
  obtain ⟨hl, hs⟩ := require_ok h
  exact ⟨⟨hw, ho, by simpa using hl⟩, hs⟩

theorem checkPos_ok {pos farm user : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkPos pos farm user progId s = .ok u s') : PosOk s pos farm user progId ∧ s' = s := by
  unfold checkPos AccountView.readDataU64 AccountView.dataPtr at h
  simp only [ABI.accDataOffset, UInt64.reduceAdd, UInt64.add_assoc] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hp, hs⟩ := checkPosAccount_ok h1; rw [hs] at h
  replace h := load64_ok h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hm, hs⟩ := require_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hf, hs⟩ := requireKey_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨ho, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨hsig, hs⟩ := requireSigner_ok h
  exact ⟨⟨hp, by simpa using hm, hf, ho, hsig⟩, hs⟩

theorem load16_ok {β : Type} {p : Ptr} {f : UInt16 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU16 p >>= f) s = .ok b s') : f (s.readU16 p) s = .ok b s' := h

/-- `tokenKind` changes nothing and answers 1 only for SPL Token's id, 2 only for Token-2022's. -/
theorem tokenKind_ok {p : Ptr} {k : UInt64} {s s' : SvmState} (h : tokenKind p s = .ok k s') :
    s' = s ∧ ((k = 1 ∧ key s p = tokenProgramKey) ∨ (k = 2 ∧ key s p = token2022Key) ∨ k = 0) := by
  unfold tokenKind loadU64 at h
  replace h := load64_ok h; replace h := load64_ok h; replace h := load64_ok h; replace h := load64_ok h
  simp only [UInt64.add_zero] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
    cases h
    exact ⟨rfl, Or.inl ⟨rfl, by unfold key tokenProgramKey; rw [h0, h1, h2, h3]⟩⟩
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
      cases h
      exact ⟨rfl, Or.inr (Or.inl ⟨rfl, by unfold key token2022Key; rw [h0, h1, h2, h3]⟩)⟩
    · cases h; exact ⟨rfl, Or.inr (Or.inr rfl)⟩

theorem mintExts_ok {d : Ptr} {len : UInt64} {s s' : SvmState} {u : Unit} :
    ∀ (n : Nat) (off fuel : UInt64), fuel.toNat = n → mintExts d len off fuel s = .ok u s' →
      s' = s ∧ extsAllowed (fun i => s.mem (d + i)) len n off = true := by
  intro n
  induction n with
  | zero =>
    intro off fuel hf h
    have e : fuel = 0 := UInt64.toNat_inj.mp hf
    rw [mintExts] at h
    simp only [e, dite_true] at h
    cases h
  | succ n ih =>
    intro off fuel hf h
    have hne : fuel ≠ 0 := fun e => by rw [e] at hf; cases hf
    rw [mintExts] at h
    simp only [hne, dite_false] at h
    unfold extsAllowed
    split at h
    · rename_i hlt
      cases h
      exact ⟨rfl, by simp only [hlt, ite_true]⟩
    · rename_i hlt
      unfold loadU16 at h
      replace h := load16_ok h
      simp only [hlt, ite_false, u16At_view]
      split at h
      · rename_i ht
        cases h
        exact ⟨rfl, by simp only [beq_iff_eq] at ht; simp only [ht, ite_true]⟩
      · rename_i ht
        have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hr, hs⟩ := require_ok h1; rw [hs] at h
        replace h := load16_ok h
        have hf' : (fuel - 1).toNat = n := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show (1 : UInt64).toNat ≤ _; simp; omega))]
          simp; omega
        obtain ⟨e, hrec⟩ := ih _ _ hf' h
        refine ⟨e, ?_⟩
        have ht' : ¬ s.readU16 (d + off) = 0 := by simpa using ht
        simp only [ht', ite_false]
        unfold extAllowed
        rw [hr, hrec]; rfl

/-- What `checkToken` establishes, changing nothing. -/
theorem checkToken_ok {tp mint : AccountView} {s s' : SvmState} {u : Unit} (h : checkToken tp mint s = .ok u s') :
    TokOk s tp mint ∧ s' = s := by
  unfold checkToken AccountView.keyPtr AccountView.dataLen AccountView.dataPtr at h
  simp only [ABI.accKeyOffset, ABI.accDataLenOffset, ABI.accDataOffset] at h
  have hb := bind_ok h; clear h; obtain ⟨k, s1, h1, h⟩ := hb; obtain ⟨hs, hk⟩ := tokenKind_ok h1; rw [hs] at h
  split at h
  · rename_i hk1
    cases h
    have : k = 1 := by simpa using hk1
    rcases hk with ⟨-, h1⟩ | ⟨e, -⟩ | e
    · exact ⟨Or.inl h1, rfl⟩
    · rw [e] at this; cases this
    · rw [e] at this; cases this
  · have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hr, hs⟩ := require_ok h1; rw [hs] at h
    replace h := load64_ok h
    have : k = 2 := by simpa using hr
    obtain ⟨e, hall⟩ := mintExts_ok 8 166 8 rfl h
    rcases hk with ⟨e1, -⟩ | ⟨-, h2⟩ | e0
    · rw [e1] at this; cases this
    · exact ⟨Or.inr ⟨h2, hall⟩, e⟩
    · rw [e0] at this; cases this

theorem checkVault_ok {vault auth : AccountView} {s s' : SvmState} {u : Unit}
    (h : checkVault vault auth s = .ok u s') : VaultOk s vault auth ∧ s' = s := by
  unfold checkVault AccountView.dataLen AccountView.readDataU32 AccountView.readDataU8 AccountView.dataPtr
    AccountView.ownerPtr at h
  simp only [ABI.accDataLenOffset, ABI.accDataOffset, ABI.accOwnerOffset, UInt64.reduceAdd, UInt64.add_assoc] at h
  have hb := bind_ok h; clear h; obtain ⟨k, s1, h1, h⟩ := hb; obtain ⟨hs, hk⟩ := tokenKind_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hk0, hs⟩ := require_ok h1; rw [hs] at h
  have ho : key s (vault + 40) = tokenProgramKey ∨ key s (vault + 40) = token2022Key := by
    rcases hk with ⟨-, e⟩ | ⟨-, e⟩ | e
    · exact Or.inl e
    · exact Or.inr e
    · rw [e] at hk0; cases hk0
  replace h := load64_ok h
  split at h
  · replace h := load64_ok h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hl, hs⟩ := require_ok h1; rw [hs] at h
    replace h := load8_ok h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨ht, hs⟩ := require_ok h1; rw [hs] at h
    replace h := load32_ok h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨he, hs⟩ := require_ok h1; rw [hs] at h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hkey, hs⟩ := requireKey_ok h1; rw [hs] at h
    replace h := load32_ok h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hd, hs⟩ := require_ok h1; rw [hs] at h
    replace h := load8_ok h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
    replace h := load32_ok h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hn, hs⟩ := require_ok h1; rw [hs] at h
    replace h := load32_ok h
    obtain ⟨hc, hs⟩ := require_ok h
    exact ⟨⟨ho, Or.inr ⟨by simpa using hl, by simpa using ht, by simpa using he⟩, hkey, by simpa using hd,
      by simpa using hst, by simpa using hn, by simpa using hc⟩, hs⟩
  · rename_i hl
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hkey, hs⟩ := requireKey_ok h1; rw [hs] at h
    replace h := load32_ok h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hd, hs⟩ := require_ok h1; rw [hs] at h
    replace h := load8_ok h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
    replace h := load32_ok h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hn, hs⟩ := require_ok h1; rw [hs] at h
    replace h := load32_ok h
    obtain ⟨hc, hs⟩ := require_ok h
    exact ⟨⟨ho, Or.inl (by simpa using hl), hkey, by simpa using hd, by simpa using hst, by simpa using hn,
      by simpa using hc⟩, hs⟩

theorem checkTokenAccount_ok {acc : AccountView} {s s' : SvmState} {u : Unit}
    (h : checkTokenAccount acc s = .ok u s') : 165 ≤ s.readU64 (acc + 80) ∧ s' = s := by
  unfold checkTokenAccount AccountView.dataLen at h
  simp only [ABI.accDataLenOffset] at h
  replace h := load64_ok h
  obtain ⟨hl, hs⟩ := require_ok h
  exact ⟨by simpa using hl, hs⟩

/-! ## The schedule -/

/-- `accrue` computes `accrueSpec`, taking at most 16 bytes of stack. -/
theorem accrue_ok {rate endSlot scale last acc carry total now : UInt64} {r : UInt64 × UInt64 × UInt64}
    {s s' : SvmState} (hsp : 16 ≤ s.stackSp.toNat)
    (h : accrue rate endSlot scale last acc carry total now s = .ok r s') :
    (r.1.toNat, r.2.1.toNat, r.2.2.toNat) =
      accrueSpec rate.toNat endSlot.toNat scale.toNat last.toNat acc.toNat carry.toNat total.toNat now.toNat ∧
    Scratch 16 s s' := by
  unfold accrue at h
  have ht : (if now < endSlot then now else endSlot).toNat = min now.toNat endSlot.toNat := by
    split <;> rename_i hc
    · have := UInt64.lt_iff_toNat_lt.mp hc; omega
    · have := mt UInt64.lt_iff_toNat_lt.mpr hc; omega
  generalize (if now < endSlot then now else endSlot) = t at h ht
  unfold accrueSpec
  rw [← ht]
  split at h
  · rename_i hle
    obtain ⟨rfl, hs⟩ := pure_ok h; rw [hs]
    have := UInt64.le_iff_toNat_le.mp hle
    exact ⟨by simp [this], (Scratch.refl s).mono (by omega)⟩
  · rename_i hle
    have hnle : ¬ t.toNat ≤ last.toNat := fun h' => hle (UInt64.le_iff_toNat_le.mpr h')
    split at h
    · rename_i h0
      obtain ⟨rfl, hs⟩ := pure_ok h; rw [hs]
      have : total.toNat = 0 := by rw [beq_iff_eq.mp h0]; rfl
      exact ⟨by simp [hnle, this], (Scratch.refl s).mono (by omega)⟩
    · rename_i h0
      have htot : total.toNat ≠ 0 := fun e => h0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [e]; rfl)))
      have hb := bind_ok h; clear h; obtain ⟨fresh, s1, h1, h⟩ := hb; obtain ⟨hf, -, hs⟩ := checkedMul64_ok h1; rw [hs] at h
      have hb := bind_ok h; clear h; obtain ⟨r0, s1, h1, h⟩ := hb; obtain ⟨hr, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
      have hb := bind_ok h; clear h; obtain ⟨inc, s1, h1, h⟩ := hb; obtain ⟨-, hinc, hsc1⟩ := mulDiv64_scratch (by omega) h1
      have hb := bind_ok h; clear h; obtain ⟨used, s2, h2, h⟩ := hb
      obtain ⟨-, hused, hsc2⟩ := mulDiv64Ceil_scratch (by have := hsc1.sp_ge; omega) h2
      have hb := bind_ok h; clear h; obtain ⟨acc', s3, h3, h⟩ := hb; obtain ⟨hacc, -, hs⟩ := checkedAdd64_ok h3; rw [hs] at h
      have hb := bind_ok h; clear h; obtain ⟨carry', s3, h3, h⟩ := hb; obtain ⟨hcar, -, hs⟩ := checkedSub64_ok h3; rw [hs] at h
      obtain ⟨rfl, hs⟩ := pure_ok h; rw [hs]
      refine ⟨?_, hsc1.trans hsc2⟩
      have hts : (t - last).toNat = t.toNat - last.toNat := sub_toNat (by omega)
      simp only [hnle, htot, ite_false, hacc, hcar, hused, hinc, hr, hf, hts]

/-- `settle` adds what the position earned since its mark, taking at most 8 bytes of stack. -/
theorem settle_ok {amount mark rewards acc scale r : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : settle amount mark rewards acc scale s = .ok r s') :
    r.toNat = rewards.toNat + earnedSpec amount.toNat mark.toNat acc.toNat scale.toNat ∧ Scratch 8 s s' := by
  unfold settle at h
  have hb := bind_ok h; clear h; obtain ⟨d, s1, h1, h⟩ := hb; obtain ⟨hd, -, hs⟩ := checkedSub64_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨e, s1, h1, h⟩ := hb; obtain ⟨-, he, hsc⟩ := mulDiv64_scratch hsp h1
  obtain ⟨hr, -, hs⟩ := checkedAdd64_ok h; rw [hs]
  exact ⟨by rw [hr, he, hd]; rfl, hsc⟩

/-! ## Exit -/

/-- A successful Exit: the farm and the vault are the farm's, the position is this farm's and the signing
user's; the position's whole amount left the farm's total and the stake vault for the user's token account, by a
transfer the program signed for the authority with the farm's seeds; the position's amount is now 0; nothing else
changed. No field of the reward state was read. -/
structure ExitDone (farm pos user userTok vault mint auth : AccountView) (progId : Ptr) (s s' : SvmState) :
    Prop where
  farmOk : FarmOk s farm progId
  vaultKey : key s (vault + 8) = key s (farm + 104)
  tokLen : 165 ≤ s.readU64 (userTok + 80)
  posOk : PosOk s pos farm user progId
  le : (s.readU64 (pos + 160)).toNat ≤ (s.readU64 (farm + 224)).toNat
  total' : (s'.readU64 (farm + 224)).toNat = (s.readU64 (farm + 224)).toNat - (s.readU64 (pos + 160)).toNat
  amount' : s'.readU64 (pos + 160) = 0
  moved : Moved s s' vault mint userTok auth (s.readU64 (pos + 160))
  pda : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (farm + 8) 32, ⟨#[s.readU8 (farm + 96)]⟩] pid =
      some (bytesAt s.mem (auth + 8) 32)
  frame : Frame s s' s.stackSp [(pos + 160, 8), (farm + 224, 8), (vault + 152, 8), (userTok + 152, 8)]

theorem exit_ok {farm pos user userTok vault mint auth tokProg : AccountView} {progId : Ptr} {s s' : SvmState}
    {u : Unit} (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hT2 : TransferChecked2022Spec s.cpiHandler)
    (hl : Layout s farm pos user userTok vault mint auth tokProg)
    (h : exit farm pos user userTok vault mint auth tokProg progId s = .ok u s') :
    ExitDone farm pos user userTok vault mint auth progId s s' := by
  obtain ⟨hsp, h0, h01, h12, h23, h34, h45, h56, h67, hi, -, len3, len4, len5⟩ := hl
  unfold exit loadU64 loadU8 storeU64 AccountView.readDataU8 AccountView.dataPtr AccountView.keyPtr at h
  simp only [ABI.accDataOffset, ABI.accKeyOffset, fStakeVault, fBump, fTotal, pAmount, UInt64.reduceAdd,
    UInt64.add_assoc] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hfarm, hs⟩ := checkFarm_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hv, hs⟩ := requireKey_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨htl, hs⟩ := checkTokenAccount_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨htok, hs⟩ := checkToken_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hpos, hs⟩ := checkPos_ok h1; rw [hs] at h
  replace h := load64_ok h
  replace h := load8_ok h
  replace h := load64_ok h
  replace h := load8_ok h
  have hb := bind_ok h; clear h; obtain ⟨tot', s1, h1, h⟩ := hb; obtain ⟨ht, hle, hs⟩ := checkedSub64_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; simp only [rawStoreU64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; simp only [rawStoreU64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  have hf : Frame s ((s.writeU64 (farm + 224) tot').writeU64 (pos + 160) 0) s.stackSp
      [(pos + 160, 8), (farm + 224, 8)] := ((Frame.refl s _).write64 _ _ (by addr)).write64 _ _ (by addr)
  have hh : ((s.writeU64 (farm + 224) tot').writeU64 (pos + 160) 0).cpiHandler = s.cpiHandler := rfl
  obtain ⟨hmv, hf2, hpda, -, -⟩ := transferSigned_frame hT hT2 htok hh (by simp only [stackSp_writeU64]; omega)
    (by simp only [stackSp_writeU64]; omega) hf ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by addr, by addr⟩ (by omega) ⟨len4, len3⟩
    (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges)
    (by unfold Clear; ranges) (by ranges) (UInt64.le_iff_toNat_le.mp len5) (by ranges) h
  refine ⟨hfarm, hv, htl, hpos, hle, ?_, ?_, hmv, hpda, hf.trans hf2⟩
  · rw [hf2.read64 (by addr) (by addr) (by ranges), rd_w64 _ _ _ _ (by addr) (by addr) (by addr),
      readU64_writeU64_same, ht]
  · rw [hf2.read64 (by addr) (by addr) (by ranges), readU64_writeU64_same]

/-! ## Claim -/

/-- The farm's schedule brought up to slot `now`, from its record in `s`: `(last, acc, carry)`. -/
def accrued (s : SvmState) (farm : AccountView) (now : Nat) : Nat × Nat × Nat :=
  accrueSpec (s.readU64 (farm + 168)).toNat (s.readU64 (farm + 184)).toNat (s.readU64 (farm + 192)).toNat
    (s.readU64 (farm + 200)).toNat (s.readU64 (farm + 208)).toNat (s.readU64 (farm + 216)).toNat
    (s.readU64 (farm + 224)).toNat now

/-- What a Claim at slot `now` pays the position: its settled rewards and what it earned since its mark. -/
def dueAt (s : SvmState) (farm pos : AccountView) (now : Nat) : Nat :=
  (s.readU64 (pos + 176)).toNat + earnedSpec (s.readU64 (pos + 160)).toNat (s.readU64 (pos + 168)).toNat
    (accrued s farm now).2.1 (s.readU64 (farm + 192)).toNat

set_option hygiene false in
/-- One store of the instruction `h` is about. -/
macro "store" : tactic => `(tactic| (have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb
                                     simp only [rawStoreU64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1))

/-- A word read back through the stores made after it. -/
macro "rdback" : tactic => `(tactic| repeat (first
  | rw [readU64_writeU64_same]
  | rw [rd_w64 _ _ _ _ (by addr) (by addr) (by addr)]))

/-- A successful Claim: the farm and the reward vault are the farm's, the position is this farm's and the signing
user's; the schedule was brought up to the clock's slot; the position was paid exactly `dueAt` from the reward
vault, by a transfer the program signed for the authority with the farm's seeds, and the same amount was added to
the farm's `paid`; the position's rewards are 0 and its mark the new `acc`; nothing else changed. -/
structure ClaimDone (farm pos user userTok vault mint auth : AccountView) (progId : Ptr) (s s' : SvmState) :
    Prop where
  farmOk : FarmOk s farm progId
  vaultKey : key s (vault + 8) = key s (farm + 136)
  tokLen : 165 ≤ s.readU64 (userTok + 80)
  posOk : PosOk s pos farm user progId
  last' : (s'.readU64 (farm + 200)).toNat = (accrued s farm s.slot.toNat).1
  acc' : (s'.readU64 (farm + 208)).toNat = (accrued s farm s.slot.toNat).2.1
  carry' : (s'.readU64 (farm + 216)).toNat = (accrued s farm s.slot.toNat).2.2
  paid' : (s'.readU64 (farm + 232)).toNat = (s.readU64 (farm + 232)).toNat + dueAt s farm pos s.slot.toNat
  mark' : (s'.readU64 (pos + 168)).toNat = (accrued s farm s.slot.toNat).2.1
  rewards' : s'.readU64 (pos + 176) = 0
  moved : ∃ due : UInt64, due.toNat = dueAt s farm pos s.slot.toNat ∧ Moved s s' vault mint userTok auth due
  pda : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (farm + 8) 32, ⟨#[s.readU8 (farm + 96)]⟩] pid =
      some (bytesAt s.mem (auth + 8) 32)
  frame : Frame s s' s.stackSp [(pos + 176, 8), (pos + 168, 8), (farm + 232, 8), (farm + 216, 8), (farm + 208, 8),
    (farm + 200, 8), (vault + 152, 8), (userTok + 152, 8)]

set_option maxHeartbeats 1000000 in
theorem claim_ok {farm pos user userTok vault mint auth tokProg : AccountView} {progId : Ptr} {s s' : SvmState}
    {u : Unit} (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hT2 : TransferChecked2022Spec s.cpiHandler)
    (hl : Layout s farm pos user userTok vault mint auth tokProg)
    (h : claim farm pos user userTok vault mint auth tokProg progId s = .ok u s') :
    ClaimDone farm pos user userTok vault mint auth progId s s' := by
  obtain ⟨hsp, h0, h01, h12, h23, h34, h45, h56, h67, hi, -, len3, len4, len5⟩ := hl
  unfold claim loadU64 loadU8 storeU64 AccountView.readDataU8 AccountView.dataPtr AccountView.keyPtr at h
  simp only [ABI.accDataOffset, ABI.accKeyOffset, fRewardVault, fBump, fRate, fEnd, fScale, fLast, fAcc, fCarry,
    fTotal, fPaid, pAmount, pMark, pRewards, UInt64.reduceAdd, UInt64.add_assoc] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hfarm, hs⟩ := checkFarm_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hv, hs⟩ := requireKey_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨htl, hs⟩ := checkTokenAccount_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨htok, hs⟩ := checkToken_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hpos, hs⟩ := checkPos_ok h1; rw [hs] at h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load8_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load8_ok h
  have hb := bind_ok h; clear h; obtain ⟨now, s1, h1, h⟩ := hb; obtain ⟨rfl, sc1⟩ := clockSlot_ok (by omega) (by omega) h1
  obtain ⟨⟨l', a', c'⟩, s2, h2, h⟩ := bind_ok h
  obtain ⟨hacc, sc2⟩ := accrue_ok (by have := sc1.sp_ge; omega) h2
  have sc12 := sc1.trans sc2
  have hb := bind_ok h; clear h; obtain ⟨due, s3, h3, h⟩ := hb
  obtain ⟨hdue, sc3⟩ := settle_ok (by have := sc12.sp_ge; omega) h3
  have sc := sc12.trans sc3
  have hb := bind_ok h; clear h; obtain ⟨paid', s4, h4, h⟩ := hb; obtain ⟨hpaid, -, hs⟩ := checkedAdd64_ok h4; rw [hs] at h
  store; store; store; store; store; store
  simp only at hacc
  obtain ⟨hl', ha', hc'⟩ : l'.toNat = (accrued s farm s.slot.toNat).1 ∧ a'.toNat = (accrued s farm s.slot.toNat).2.1 ∧
      c'.toNat = (accrued s farm s.slot.toNat).2.2 := by
    unfold accrued; rw [← hacc]; exact ⟨rfl, rfl, rfl⟩
  have hdue' : due.toNat = dueAt s farm pos s.slot.toNat := by unfold dueAt; rw [hdue, ha']
  have spge := sc.sp_ge; have sple := sc.sp_le
  generalize ht : ((((((s3.writeU64 (farm + 200) l').writeU64 (farm + 208) a').writeU64 (farm + 216) c').writeU64
    (farm + 232) paid').writeU64 (pos + 168) a').writeU64 (pos + 176) 0) = t at h
  have hf : Frame s t s.stackSp [(pos + 176, 8), (pos + 168, 8), (farm + 232, 8), (farm + 216, 8), (farm + 208, 8),
      (farm + 200, 8)] := by
    rw [← ht]
    exact (((((((Frame.of_scratch sc).write64 _ _ (by addr)).write64 _ _ (by addr)).write64 _ _ (by addr)).write64
      _ _ (by addr)).write64 _ _ (by addr)).write64 _ _ (by addr))
  have hh : t.cpiHandler = s.cpiHandler := by rw [← ht]; exact sc.handler
  have hts : t.stackSp = s3.stackSp := by rw [← ht]; rfl
  obtain ⟨hmv, hf2, hpda, -, -⟩ := transferSigned_frame hT hT2 htok hh (by rw [hts]; omega) (by rw [hts]; omega) hf
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by addr, by addr⟩ (by omega) ⟨len4, len3⟩
    (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges)
    (by unfold Clear; ranges) (by ranges) (UInt64.le_iff_toNat_le.mp len5) (by ranges) h
  have rb : t.readU64 (farm + 200) = l' ∧ t.readU64 (farm + 208) = a' ∧ t.readU64 (farm + 216) = c' ∧
      t.readU64 (farm + 232) = paid' ∧ t.readU64 (pos + 168) = a' ∧ t.readU64 (pos + 176) = 0 := by
    rw [← ht]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rdback
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rb
  refine ⟨hfarm, hv, htl, hpos, ?_, ?_, ?_, ?_, ?_, ?_, ⟨due, hdue', hmv⟩, hpda, hf.trans hf2⟩
  · rw [hf2.read64 (by addr) (by addr) (by ranges), r1, hl']
  · rw [hf2.read64 (by addr) (by addr) (by ranges), r2, ha']
  · rw [hf2.read64 (by addr) (by addr) (by ranges), r3, hc']
  · rw [hf2.read64 (by addr) (by addr) (by ranges), r4, hpaid, hdue']
  · rw [hf2.read64 (by addr) (by addr) (by ranges), r5, ha']
  · rw [hf2.read64 (by addr) (by addr) (by ranges), r6]

/-! ## Stake -/

theorem handler_of_rest {s t : SvmState} (h : { t with mem := s.mem } = s) : t.cpiHandler = s.cpiHandler := by
  have := congrArg SvmState.cpiHandler h; exact this

theorem stackSp_of_rest {s t : SvmState} (h : { t with mem := s.mem } = s) : t.stackSp = s.stackSp := by
  have := congrArg SvmState.stackSp h; exact this

/-- The position's amount, mark and rewards before a Stake: nothing for a new position (magic 0). -/
def prior (s : SvmState) (pos : AccountView) : UInt64 × UInt64 × UInt64 :=
  if s.readU64 (pos + 88) = 0 then (0, 0, 0)
  else (s.readU64 (pos + 160), s.readU64 (pos + 168), s.readU64 (pos + 176))

theorem stakePos_ok {pos farm user : AccountView} {progId : Ptr} {r : UInt64 × UInt64 × UInt64} {s s' : SvmState}
    (h : stakePos pos farm user progId s = .ok r s') :
    r = prior s pos ∧ s' = s ∧ PosAccountOk s pos progId ∧ s.readU8 (user + 1) ≠ 0 ∧
    ((s.readU64 (pos + 88) = 0 ∧ s.readU8 (pos + 1) ≠ 0) ∨ PosOk s pos farm user progId) := by
  unfold stakePos AccountView.readDataU64 at h
  simp only [ABI.accDataOffset, pAmount, pMark, pRewards, UInt64.reduceAdd] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hp, hs⟩ := checkPosAccount_ok h1; rw [hs] at h
  replace h := load64_ok h
  unfold prior
  split at h
  · rename_i h0
    have h0' : s.readU64 (pos + 88) = 0 := by simpa using h0
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hsp, hs⟩ := requireSigner_ok h1; rw [hs] at h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hsu, hs⟩ := requireSigner_ok h1; rw [hs] at h
    obtain ⟨rfl, hs⟩ := pure_ok h
    exact ⟨by simp [h0'], hs, hp, hsu, Or.inl ⟨h0', hsp⟩⟩
  · rename_i h0
    have h0' : ¬ s.readU64 (pos + 88) = 0 := by simpa using h0
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hpo, hs⟩ := checkPos_ok h1; rw [hs] at h
    replace h := load64_ok h
    replace h := load64_ok h
    replace h := load64_ok h
    obtain ⟨rfl, hs⟩ := pure_ok h
    exact ⟨by simp [h0'], hs, hp, hpo.2.2.2.2, Or.inr hpo⟩

/-- A successful Stake: the farm and the stake vault are the farm's; the user signed; the position is an account
of the program that is either new (and signed) or this farm's and the user's; the schedule was brought up to the
clock's slot and the position settled at the new `acc`; `amount` moved from the user's token account to the stake
vault, by a transfer the user signed, and was added to the position and to the farm's total; the position now
holds this farm's and this user's keys; nothing else changed. -/
structure StakeDone (farm pos user userTok vault mint : AccountView) (progId : Ptr) (amount : UInt64)
    (s s' : SvmState) : Prop where
  farmOk : FarmOk s farm progId
  vaultKey : key s (vault + 8) = key s (farm + 104)
  tokLen : 165 ≤ s.readU64 (userTok + 80)
  posAccount : PosAccountOk s pos progId
  userSigned : s.readU8 (user + 1) ≠ 0
  posCase : (s.readU64 (pos + 88) = 0 ∧ s.readU8 (pos + 1) ≠ 0) ∨ PosOk s pos farm user progId
  last' : (s'.readU64 (farm + 200)).toNat = (accrued s farm s.slot.toNat).1
  acc' : (s'.readU64 (farm + 208)).toNat = (accrued s farm s.slot.toNat).2.1
  carry' : (s'.readU64 (farm + 216)).toNat = (accrued s farm s.slot.toNat).2.2
  total' : (s'.readU64 (farm + 224)).toNat = (s.readU64 (farm + 224)).toNat + amount.toNat
  magic' : s'.readU64 (pos + 88) = posMagic
  farm' : key s' (pos + 96) = key s (farm + 8)
  owner' : key s' (pos + 128) = key s (user + 8)
  amount' : (s'.readU64 (pos + 160)).toNat = (prior s pos).1.toNat + amount.toNat
  mark' : (s'.readU64 (pos + 168)).toNat = (accrued s farm s.slot.toNat).2.1
  rewards' : (s'.readU64 (pos + 176)).toNat = (prior s pos).2.2.toNat +
    earnedSpec (prior s pos).1.toNat (prior s pos).2.1.toNat (accrued s farm s.slot.toNat).2.1
      (s.readU64 (farm + 192)).toNat
  moved : Moved s s' userTok mint vault user amount
  frame : Frame s s' s.stackSp [(pos + 88, 8), (farm + 224, 8), (farm + 216, 8), (farm + 208, 8), (farm + 200, 8),
    (pos + 128, 32), (pos + 96, 32), (pos + 176, 8), (pos + 168, 8), (pos + 160, 8), (userTok + 152, 8),
    (vault + 152, 8)]

set_option maxHeartbeats 2000000 in
theorem stake_ok {farm pos user userTok vault mint tokProg : AccountView} {progId : Ptr} {amount : UInt64}
    {s s' : SvmState} {u : Unit} {a6 : AccountView} (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hT2 : TransferChecked2022Spec s.cpiHandler)
    (hl : Layout s farm pos user userTok vault mint a6 tokProg)
    (h : stake farm pos user userTok vault mint tokProg progId amount s = .ok u s') :
    StakeDone farm pos user userTok vault mint progId amount s s' := by
  obtain ⟨hsp, h0, h01, h12, h23, h34, h45, h56, h67, hi, -, len3, len4, len5⟩ := hl
  unfold stake loadU64 storeU64 AccountView.readDataU8 AccountView.dataPtr AccountView.keyPtr at h
  simp only [ABI.accDataOffset, ABI.accKeyOffset, fStakeVault, fRate, fEnd, fScale, fLast, fAcc, fCarry,
    fTotal, pFarm, pOwner, pAmount, pMark, pRewards, UInt64.reduceAdd, UInt64.add_assoc, UInt64.add_zero] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hfarm, hs⟩ := checkFarm_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hv, hs⟩ := requireKey_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨htl, hs⟩ := checkTokenAccount_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨htok, hs⟩ := checkToken_ok h1; rw [hs] at h
  obtain ⟨⟨a, mark, rewards⟩, s1, h1, h⟩ := bind_ok h
  obtain ⟨hprior, hs, hpa, hsu, hcase⟩ := stakePos_ok h1; rw [hs] at h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load8_ok h
  have hb := bind_ok h; clear h; obtain ⟨now, s1, h1, h⟩ := hb; obtain ⟨rfl, sc1⟩ := clockSlot_ok (by omega) (by omega) h1
  obtain ⟨⟨l', a', c'⟩, s2, h2, h⟩ := bind_ok h
  obtain ⟨hacc, sc2⟩ := accrue_ok (by have := sc1.sp_ge; omega) h2
  have sc12 := sc1.trans sc2
  have hb := bind_ok h; clear h; obtain ⟨rew', s3, h3, h⟩ := hb
  obtain ⟨hrew, sc3⟩ := settle_ok (by have := sc12.sp_ge; omega) h3
  have sc := sc12.trans sc3
  have hb := bind_ok h; clear h; obtain ⟨am', s4, h4, h⟩ := hb; obtain ⟨ham, -, hs⟩ := checkedAdd64_ok h4; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨tot', s4, h4, h⟩ := hb; obtain ⟨htot, -, hs⟩ := checkedAdd64_ok h4; rw [hs] at h
  store; store; store; store; store
  simp only at hacc
  obtain ⟨hl', ha', hc'⟩ : l'.toNat = (accrued s farm s.slot.toNat).1 ∧ a'.toNat = (accrued s farm s.slot.toNat).2.1 ∧
      c'.toNat = (accrued s farm s.slot.toNat).2.2 := by
    unfold accrued; rw [← hacc]; exact ⟨rfl, rfl, rfl⟩
  have spge := sc.sp_ge; have sple := sc.sp_le
  generalize ht1 : (((((s3.writeU64 (farm + 200) l').writeU64 (farm + 208) a').writeU64 (farm + 216) c').writeU64
    (farm + 224) tot').writeU64 (pos + 88) posMagic) = t1 at h
  have hf1 : Frame s t1 s.stackSp [(pos + 88, 8), (farm + 224, 8), (farm + 216, 8), (farm + 208, 8),
      (farm + 200, 8)] := by
    rw [← ht1]
    exact ((((((Frame.of_scratch sc).write64 _ _ (by addr)).write64 _ _ (by addr)).write64 _ _ (by addr)).write64
      _ _ (by addr)).write64 _ _ (by addr))
  have hh1 : t1.cpiHandler = s.cpiHandler := by rw [← ht1]; exact sc.handler
  have hsp1 : t1.stackSp = s3.stackSp := by rw [← ht1]; rfl
  have hb := bind_ok h; clear h; obtain ⟨_, t2, hk1, h⟩ := hb
  have hb := bind_ok h; clear h; obtain ⟨_, t3, hk2, h⟩ := hb
  obtain ⟨kf, -, rest2⟩ := copyKey_ok (by addr) hk1
  obtain ⟨ko, -, rest3⟩ := copyKey_ok (by addr) hk2
  have hh3 : t3.cpiHandler = s.cpiHandler := ((handler_of_rest rest3).trans (handler_of_rest rest2)).trans hh1
  have hsp3 : t3.stackSp = s3.stackSp := ((stackSp_of_rest rest3).trans (stackSp_of_rest rest2)).trans hsp1
  store; store; store
  generalize ht : ((t3.writeU64 (pos + 160) am').writeU64 (pos + 168) a').writeU64 (pos + 176) rew' = t at h
  have hf13 : Frame t1 t3 s.stackSp [(pos + 128, 32), (pos + 96, 32)] :=
    ((Frame.refl t1 _).copyKey (by addr) hk1).copyKey (by addr) hk2
  have hf23 : Frame t2 t3 s.stackSp [(pos + 128, 32)] := (Frame.refl t2 _).copyKey (by addr) hk2
  have hf3t : Frame t3 t s.stackSp [(pos + 176, 8), (pos + 168, 8), (pos + 160, 8)] := by
    rw [← ht]
    exact (((Frame.refl t3 _).write64 _ _ (by addr)).write64 _ _ (by addr)).write64 _ _ (by addr)
  have hf : Frame s t s.stackSp [(pos + 88, 8), (farm + 224, 8), (farm + 216, 8), (farm + 208, 8), (farm + 200, 8),
      (pos + 128, 32), (pos + 96, 32), (pos + 176, 8), (pos + 168, 8), (pos + 160, 8)] :=
    (hf1.trans hf13).trans hf3t
  have hh : t.cpiHandler = s.cpiHandler := by rw [← ht]; exact hh3
  have hts : t.stackSp = s3.stackSp := by rw [← ht]; exact hsp3
  obtain ⟨hmv, hf2, -, -⟩ := transfer_frame hT hT2 htok hh (by rw [hts]; omega) (by rw [hts]; omega) hf
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by omega) ⟨len3, len4⟩
    (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges)
    (by unfold Clear; ranges) (UInt64.le_iff_toNat_le.mp len5) (by ranges) h
  -- the stored words, read back
  have r1 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → p.toNat + 8 < 2 ^ 64 →
      (p.toNat + 8 ≤ pos.toNat + 96 ∨ pos.toNat + 160 ≤ p.toNat) → t3.readU64 p = t1.readU64 p := fun p h1 h2 h3 =>
    hf13.read64 h1 (by omega) (by ranges)
  have rb1 : t1.readU64 (farm + 200) = l' ∧ t1.readU64 (farm + 208) = a' ∧ t1.readU64 (farm + 216) = c' ∧
      t1.readU64 (farm + 224) = tot' ∧ t1.readU64 (pos + 88) = posMagic := by
    rw [← ht1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rdback
  have rb : t.readU64 (pos + 160) = am' ∧ t.readU64 (pos + 168) = a' ∧ t.readU64 (pos + 176) = rew' := by
    rw [← ht]
    refine ⟨?_, ?_, ?_⟩ <;> rdback
  have e200 : (farm + 200).toNat = farm.toNat + 200 := by addr
  have e208 : (farm + 208).toNat = farm.toNat + 208 := by addr
  have e216 : (farm + 216).toNat = farm.toNat + 216 := by addr
  have e224 : (farm + 224).toNat = farm.toNat + 224 := by addr
  have e88 : (pos + 88).toNat = pos.toNat + 88 := by addr
  have hprior1 : a = (prior s pos).1 := by rw [← hprior]
  have hprior2 : mark = (prior s pos).2.1 := by rw [← hprior]
  have hprior3 : rewards = (prior s pos).2.2 := by rw [← hprior]
  refine ⟨hfarm, hv, htl, hpa, hsu, hcase, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmv, hf.trans hf2⟩
  · rw [hf2.read64 (by addr) (by addr) (by ranges), hf3t.read64 (by addr) (by addr) (by ranges),
      r1 _ (by omega) (by omega) (by omega), rb1.1, hl']
  · rw [hf2.read64 (by addr) (by addr) (by ranges), hf3t.read64 (by addr) (by addr) (by ranges),
      r1 _ (by omega) (by omega) (by omega), rb1.2.1, ha']
  · rw [hf2.read64 (by addr) (by addr) (by ranges), hf3t.read64 (by addr) (by addr) (by ranges),
      r1 _ (by omega) (by omega) (by omega), rb1.2.2.1, hc']
  · rw [hf2.read64 (by addr) (by addr) (by ranges), hf3t.read64 (by addr) (by addr) (by ranges),
      r1 _ (by omega) (by omega) (by omega), rb1.2.2.2.1, htot]
  · rw [hf2.read64 (by addr) (by addr) (by ranges), hf3t.read64 (by addr) (by addr) (by ranges),
      r1 _ (by omega) (by omega) (by omega), rb1.2.2.2.2]
  · rw [hf2.key (by addr) (by addr) (by ranges), hf3t.key (by addr) (by addr) (by ranges),
      hf23.key (by addr) (by addr) (by ranges), kf, hf1.key (by addr) (by addr) (by ranges)]
  · rw [hf2.key (by addr) (by addr) (by ranges), hf3t.key (by addr) (by addr) (by ranges), ko,
      ((Frame.refl t1 s.stackSp).copyKey (by addr) hk1).key (by addr) (by addr) (by ranges),
      hf1.key (by addr) (by addr) (by ranges)]
  · rw [hf2.read64 (by addr) (by addr) (by ranges), rb.1, ham, hprior1]
  · rw [hf2.read64 (by addr) (by addr) (by ranges), rb.2.1, ha']
  · rw [hf2.read64 (by addr) (by addr) (by ranges), rb.2.2, hrew, ha', hprior1, hprior2, hprior3]

end LeanFarms
