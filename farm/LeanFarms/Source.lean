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
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hk0, hs⟩ := require_ok h1; rw [hs] at h
  replace h := load64_ok h
  obtain ⟨e, hall⟩ := mintExts_ok 8 166 8 rfl h
  refine ⟨⟨?_, hall⟩, e⟩
  rcases hk with ⟨-, e1⟩ | ⟨-, e2⟩ | e0
  · exact Or.inl e1
  · exact Or.inr e2
  · rw [e0] at hk0; cases hk0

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

/-- The accumulator's fixed point, `2^64 - 1`, given as a constant with its value as a property (`accS_eq`), not
as a numeral: proofs use the equation where they need the value, and Lean's kernel is never led to compute with
a 64-bit numeral inside a term it compares. -/
opaque accSc : { n : Nat // n = 18446744073709551615 } := ⟨18446744073709551615, rfl⟩

def accS : Nat := accSc.1

theorem accS_eq : accS = 18446744073709551615 := accSc.2

theorem accS_pos : 0 < accS := by rw [accS_eq]; decide

/-- A word of an account read after some stack was taken is the word before. -/
theorem Scratch.read64 {n : Nat} {s t : SvmState} (h : Scratch n s t) {p : UInt64} (h1 : s.stackSp.toNat ≤ p.toNat)
    (h2 : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = s.readU64 p :=
  (Frame.of_scratch h).read64 h1 h2 (fun _ hw => nomatch hw)

/-- `accrue` computes `accrueSpec` from the farm record at `d`, with the scale `2^64 - 1` and no carry, taking at
most 8 bytes of stack: the new `last`, and the new `acc` as whole units and fraction. -/
theorem accrue_ok {d : Ptr} {now : UInt64} {r : UInt64 × UInt64 × UInt64} {s s' : SvmState}
    (hsp : 8 ≤ s.stackSp.toNat) (h : accrue d now s = .ok r s') :
    r.1.toNat = (accrueSpec (s.readU64 (d + 80)).toNat (s.readU64 (d + 96)).toNat accS (s.readU64 (d + 112)).toNat
        ((s.readU64 (d + 128)).toNat * accS + (s.readU64 (d + 120)).toNat) 0 (s.readU64 (d + 136)).toNat now.toNat).1 ∧
    r.2.2.toNat * accS + r.2.1.toNat =
      (accrueSpec (s.readU64 (d + 80)).toNat (s.readU64 (d + 96)).toNat accS (s.readU64 (d + 112)).toNat
        ((s.readU64 (d + 128)).toNat * accS + (s.readU64 (d + 120)).toNat) 0 (s.readU64 (d + 136)).toNat now.toNat).2.1 ∧
    Scratch 8 s s' := by
  unfold accrue loadU64 at h
  simp only [fRate, fEnd, fLast, fAcc, fAccW, fTotal] at h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  generalize s.readU64 (d + 80) = rate at h ⊢
  generalize s.readU64 (d + 96) = endSlot at h ⊢
  generalize s.readU64 (d + 112) = last at h ⊢
  generalize s.readU64 (d + 120) = accF at h ⊢
  generalize s.readU64 (d + 128) = accW at h ⊢
  generalize s.readU64 (d + 136) = total at h ⊢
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
    exact ⟨by simp [this], by simp [this], (Scratch.refl s).mono (by omega)⟩
  · rename_i hle
    have hnle : ¬ t.toNat ≤ last.toNat := fun h' => hle (UInt64.le_iff_toNat_le.mpr h')
    split at h
    · rename_i h0
      obtain ⟨rfl, hs⟩ := pure_ok h; rw [hs]
      have : total.toNat = 0 := by rw [beq_iff_eq.mp h0]; rfl
      exact ⟨by simp [hnle, this], by simp [hnle, this], (Scratch.refl s).mono (by omega)⟩
    · rename_i h0
      have htot : total.toNat ≠ 0 := fun e => h0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [e]; rfl)))
      have hb := bind_ok h; clear h; obtain ⟨r0, s1, h1, h⟩ := hb; obtain ⟨hr, -, hs⟩ := checkedMul64_ok h1; rw [hs] at h
      have hb := bind_ok h; clear h; obtain ⟨f, s1, h1, h⟩ := hb; obtain ⟨-, hf, hsc⟩ := mulDiv64_scratch hsp h1
      have hb := bind_ok h; clear h; obtain ⟨w, s2, h2, h⟩ := hb; obtain ⟨hw, -, hs⟩ := checkedAdd64_ok h2; rw [hs] at h
      have hts : (t - last).toNat = t.toNat - last.toNat := sub_toNat (by omega)
      have hS : accScale.toNat = accS := accS_eq.symm
      have hsplit := mul_div_split r0.toNat accS (Nat.pos_of_ne_zero htot)
      rw [UInt64.toNat_mod, hS] at hf
      rw [UInt64.toNat_div] at hw
      have hAle : accF.toNat ≤ accS := by have := accF.toNat_lt; rw [accS_eq]; omega
      have hsub : (accScale - accF).toNat = accS - accF.toNat := by rw [sub_toNat (by rw [hS]; exact hAle), hS]
      simp only [hnle, htot, ite_false, Nat.zero_add, ← hts, ← hr, hsplit]
      split at h
      · rename_i hge
        have hge' : accS - accF.toNat ≤ f.toNat := by rw [← hsub]; exact UInt64.le_iff_toNat_le.mp hge
        have hb := bind_ok h; clear h; obtain ⟨w', s3, h3, h⟩ := hb; obtain ⟨hw', -, hs⟩ := checkedAdd64_ok h3; rw [hs] at h
        obtain ⟨rfl, hs⟩ := pure_ok h; rw [hs]
        refine ⟨rfl, ?_, hsc⟩
        show w'.toNat * accS + (f - (accScale - accF)).toNat = _
        rw [sub_toNat (by rw [hsub]; exact hge'), hsub, hw', hw, ← hf]
        show _ = accW.toNat * accS + accF.toNat + (r0.toNat / total.toNat * accS + f.toNat)
        have e1 : (1 : UInt64).toNat = 1 := rfl
        rw [e1, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        simp only [accS_eq] at *; omega
      · rename_i hge
        have hlt : f.toNat < accS - accF.toNat := by
          rw [← hsub]; exact Nat.lt_of_not_le (fun h' => hge (UInt64.le_iff_toNat_le.mpr h'))
        obtain ⟨rfl, hs⟩ := pure_ok h; rw [hs]
        refine ⟨rfl, ?_, hsc⟩
        show w.toNat * accS + (accF + f).toNat = _
        rw [add_toNat (by simp only [accS_eq] at *; omega), hw, ← hf, Nat.add_mul]
        show _ = accW.toNat * accS + accF.toNat + (r0.toNat / total.toNat * accS + f.toNat)
        omega

/-- `settle` adds to the position record at `p` what it earned since its mark, at the scale `2^64 - 1`, taking at
most 8 bytes of stack. -/
theorem settle_ok {p : Ptr} {accF accW r : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : settle p accF accW s = .ok r s') :
    r.toNat = (s.readU64 (p + 96)).toNat + earnedSpec (s.readU64 (p + 72)).toNat
      ((s.readU64 (p + 88)).toNat * accS + (s.readU64 (p + 80)).toNat) (accW.toNat * accS + accF.toNat) accS ∧
    Scratch 8 s s' := by
  unfold settle loadU64 at h
  simp only [pAmount, pMark, pMarkW, pRewards] at h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  replace h := load64_ok h
  generalize s.readU64 (p + 72) = amount at h ⊢
  generalize s.readU64 (p + 80) = markF at h ⊢
  generalize s.readU64 (p + 88) = markW at h ⊢
  generalize s.readU64 (p + 96) = rewards at h ⊢
  have hb := bind_ok h; clear h; obtain ⟨d, s1, h1, h⟩ := hb; obtain ⟨hd, hd2, hs⟩ := checkedSub64_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨d', s1, h1, h⟩ := hb; obtain ⟨hd', hd2', hs⟩ := checkedSub64_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨whole, s1, h1, h⟩ := hb; obtain ⟨hwh, -, hs⟩ := checkedMul64_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨frac, s1, h1, h⟩ := hb; obtain ⟨-, hfr, hsc⟩ := mulDiv64_scratch hsp h1
  have hb := bind_ok h; clear h; obtain ⟨e, s2, h2, h⟩ := hb; obtain ⟨he, -, hs⟩ := checkedAdd64_ok h2; rw [hs] at h
  obtain ⟨hr, -, hs⟩ := checkedAdd64_ok h; rw [hs]
  refine ⟨?_, hsc⟩
  have hS : accScale.toNat = accS := accS_eq.symm
  have hAle : accF.toNat ≤ accS := by have := accF.toNat_lt; rw [accS_eq]; omega
  have hMle : markF.toNat ≤ accS := by have := markF.toNat_lt; rw [accS_eq]; omega
  rw [hr, he, hwh, hfr, hS]
  unfold earnedSpec
  congr 1
  by_cases hc : accF >= markF
  · have hc' : markF.toNat ≤ accF.toNat := UInt64.le_iff_toNat_le.mp hc
    simp only [hc, ite_true] at hd' hd2' ⊢
    have z : (0 : UInt64).toNat = 0 := rfl
    rw [z] at hd'
    rw [hd', hd, sub_toNat hc']
    have e : accW.toNat * accS + accF.toNat - (markW.toNat * accS + markF.toNat) =
        (accW.toNat - markW.toNat) * accS + (accF.toNat - markF.toNat) := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right accS hd2
      omega
    rw [e, earned_split _ _ _ accS_pos, Nat.sub_zero]
  · have hc' : accF.toNat < markF.toNat := Nat.lt_of_not_le (fun h' => hc (UInt64.le_iff_toNat_le.mpr h'))
    simp only [hc, ite_false] at hd' hd2' ⊢
    have o : (1 : UInt64).toNat = 1 := rfl
    rw [o] at hd' hd2'
    rw [hd', hd] at *
    have e2 : (accScale - (markF - accF)).toNat = accS - (markF.toNat - accF.toNat) := by
      rw [sub_toNat (by rw [sub_toNat (Nat.le_of_lt hc'), hS]; omega), sub_toNat (Nat.le_of_lt hc'), hS]
    rw [e2]
    have e : accW.toNat * accS + accF.toNat - (markW.toNat * accS + markF.toNat) =
        (accW.toNat - markW.toNat - 1) * accS + (accS - (markF.toNat - accF.toNat)) := by
      obtain ⟨Y, hY⟩ : ∃ Y, accW.toNat = markW.toNat + (Y + 1) := ⟨accW.toNat - markW.toNat - 1, by omega⟩
      rw [hY, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have : markW.toNat + (Y + 1) - markW.toNat - 1 = Y := by omega
      rw [this]
      omega
    rw [e, earned_split _ _ _ accS_pos]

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

/-- The farm's `acc` as its record in `s` has it, in units of `1 / (2^64 - 1)`: whole units and fraction. -/
def accOf (s : SvmState) (farm : AccountView) : Nat :=
  (s.readU64 (farm + 216)).toNat * accS + (s.readU64 (farm + 208)).toNat

/-- A position's mark, likewise. -/
def markOf (s : SvmState) (pos : AccountView) : Nat :=
  (s.readU64 (pos + 176)).toNat * accS + (s.readU64 (pos + 168)).toNat

/-- The farm's schedule brought up to slot `now`, from its record in `s`: `(last, acc, 0)`. -/
def accrued (s : SvmState) (farm : AccountView) (now : Nat) : Nat × Nat × Nat :=
  accrueSpec (s.readU64 (farm + 168)).toNat (s.readU64 (farm + 184)).toNat accS
    (s.readU64 (farm + 200)).toNat (accOf s farm) 0 (s.readU64 (farm + 224)).toNat now

/-- What a Claim at slot `now` pays the position: its settled rewards and what it earned since its mark. -/
def dueAt (s : SvmState) (farm pos : AccountView) (now : Nat) : Nat :=
  (s.readU64 (pos + 184)).toNat + earnedSpec (s.readU64 (pos + 160)).toNat (markOf s pos)
    (accrued s farm now).2.1 accS

/-- `accrue` on the farm's record, called after some stack was taken: the schedule of the record as it was. -/
theorem accrue_at {n : Nat} {s t t' : SvmState} {farm : AccountView} {now : UInt64} {r : UInt64 × UInt64 × UInt64}
    (sc : Scratch n s t) (hfa : s.stackSp.toNat ≤ farm.toNat) (hfb : farm.toNat + 2 ^ 24 < 2 ^ 64)
    (hsp : 8 ≤ t.stackSp.toNat) (h : accrue (farm + 88) now t = .ok r t') :
    r.1.toNat = (accrued s farm now.toNat).1 ∧ r.2.2.toNat * accS + r.2.1.toNat = (accrued s farm now.toNat).2.1 ∧
    Scratch 8 t t' := by
  obtain ⟨h1, h2, h3⟩ := accrue_ok hsp h
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at h1 h2
  rw [sc.read64 (p := farm + 168) (by addr) (by addr), sc.read64 (p := farm + 184) (by addr) (by addr),
    sc.read64 (p := farm + 200) (by addr) (by addr), sc.read64 (p := farm + 208) (by addr) (by addr),
    sc.read64 (p := farm + 216) (by addr) (by addr), sc.read64 (p := farm + 224) (by addr) (by addr)] at h1 h2
  exact ⟨h1, h2, h3⟩

/-- `settle` on the position's record, called after some stack was taken. -/
theorem settle_at {n : Nat} {s t t' : SvmState} {pos : AccountView} {accF accW r : UInt64}
    (sc : Scratch n s t) (hpa : s.stackSp.toNat ≤ pos.toNat) (hpb : pos.toNat + 2 ^ 24 < 2 ^ 64)
    (hsp : 8 ≤ t.stackSp.toNat) (h : settle (pos + 88) accF accW t = .ok r t') :
    r.toNat = (s.readU64 (pos + 184)).toNat + earnedSpec (s.readU64 (pos + 160)).toNat (markOf s pos)
      (accW.toNat * accS + accF.toNat) accS ∧ Scratch 8 t t' := by
  obtain ⟨h1, h2⟩ := settle_ok hsp h
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at h1
  rw [sc.read64 (p := pos + 160) (by addr) (by addr), sc.read64 (p := pos + 168) (by addr) (by addr),
    sc.read64 (p := pos + 176) (by addr) (by addr), sc.read64 (p := pos + 184) (by addr) (by addr)] at h1
  exact ⟨h1, h2⟩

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
  acc' : accOf s' farm = (accrued s farm s.slot.toNat).2.1
  paid' : (s'.readU64 (farm + 232)).toNat = (s.readU64 (farm + 232)).toNat + dueAt s farm pos s.slot.toNat
  mark' : markOf s' pos = (accrued s farm s.slot.toNat).2.1
  rewards' : s'.readU64 (pos + 184) = 0
  moved : ∃ due : UInt64, due.toNat = dueAt s farm pos s.slot.toNat ∧ Moved s s' vault mint userTok auth due
  pda : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (farm + 8) 32, ⟨#[s.readU8 (farm + 96)]⟩] pid =
      some (bytesAt s.mem (auth + 8) 32)
  frame : Frame s s' s.stackSp [(pos + 184, 8), (pos + 176, 8), (pos + 168, 8), (farm + 232, 8), (farm + 216, 8),
    (farm + 208, 8), (farm + 200, 8), (vault + 152, 8), (userTok + 152, 8)]

set_option maxHeartbeats 1000000 in
theorem claim_ok {farm pos user userTok vault mint auth tokProg : AccountView} {progId : Ptr} {s s' : SvmState}
    {u : Unit} (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hT2 : TransferChecked2022Spec s.cpiHandler)
    (hl : Layout s farm pos user userTok vault mint auth tokProg)
    (h : claim farm pos user userTok vault mint auth tokProg progId s = .ok u s') :
    ClaimDone farm pos user userTok vault mint auth progId s s' := by
  obtain ⟨hsp, h0, h01, h12, h23, h34, h45, h56, h67, hi, -, len3, len4, len5⟩ := hl
  unfold claim loadU64 loadU8 storeU64 AccountView.readDataU8 AccountView.dataPtr AccountView.keyPtr at h
  simp only [ABI.accDataOffset, ABI.accKeyOffset, fRewardVault, fBump, fLast, fAcc, fAccW, fPaid, pMark, pMarkW,
    pRewards, UInt64.reduceAdd, UInt64.add_assoc] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hfarm, hs⟩ := checkFarm_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hv, hs⟩ := requireKey_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨htl, hs⟩ := checkTokenAccount_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨htok, hs⟩ := checkToken_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hpos, hs⟩ := checkPos_ok h1; rw [hs] at h
  replace h := load8_ok h
  replace h := load64_ok h
  replace h := load8_ok h
  have hb := bind_ok h; clear h; obtain ⟨now, s1, h1, h⟩ := hb; obtain ⟨rfl, sc1⟩ := clockSlot_ok (by omega) (by omega) h1
  obtain ⟨⟨l', aF, aW⟩, s2, h2, h⟩ := bind_ok h
  obtain ⟨hl', hacc, sc2⟩ := accrue_at sc1 (by omega) (by omega) (by have := sc1.sp_ge; omega) h2
  have sc12 := sc1.trans sc2
  have hb := bind_ok h; clear h; obtain ⟨due, s3, h3, h⟩ := hb
  obtain ⟨hdue, sc3⟩ := settle_at sc12 (by omega) (by omega) (by have := sc12.sp_ge; omega) h3
  have sc := sc12.trans sc3
  have hb := bind_ok h; clear h; obtain ⟨paid', s4, h4, h⟩ := hb; obtain ⟨hpaid, -, hs⟩ := checkedAdd64_ok h4; rw [hs] at h
  store; store; store; store; store; store; store
  simp only at hl' hacc hdue
  have hdue' : due.toNat = dueAt s farm pos s.slot.toNat := by unfold dueAt; rw [hdue, hacc]
  have spge := sc.sp_ge; have sple := sc.sp_le
  generalize ht : (((((((s3.writeU64 (farm + 200) l').writeU64 (farm + 208) aF).writeU64 (farm + 216) aW).writeU64
    (farm + 232) paid').writeU64 (pos + 168) aF).writeU64 (pos + 176) aW).writeU64 (pos + 184) 0) = t at h
  have hf : Frame s t s.stackSp [(pos + 184, 8), (pos + 176, 8), (pos + 168, 8), (farm + 232, 8), (farm + 216, 8),
      (farm + 208, 8), (farm + 200, 8)] := by
    rw [← ht]
    exact ((((((((Frame.of_scratch sc).write64 _ _ (by addr)).write64 _ _ (by addr)).write64 _ _ (by addr)).write64
      _ _ (by addr)).write64 _ _ (by addr)).write64 _ _ (by addr)).write64 _ _ (by addr))
  have hh : t.cpiHandler = s.cpiHandler := by rw [← ht]; exact sc.handler
  have hts : t.stackSp = s3.stackSp := by rw [← ht]; rfl
  obtain ⟨hmv, hf2, hpda, -, -⟩ := transferSigned_frame hT hT2 htok hh (by rw [hts]; omega) (by rw [hts]; omega) hf
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by addr, by addr⟩ (by omega) ⟨len4, len3⟩
    (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges)
    (by unfold Clear; ranges) (by ranges) (UInt64.le_iff_toNat_le.mp len5) (by ranges) h
  have rb : t.readU64 (farm + 200) = l' ∧ t.readU64 (farm + 208) = aF ∧ t.readU64 (farm + 216) = aW ∧
      t.readU64 (farm + 232) = paid' ∧ t.readU64 (pos + 168) = aF ∧ t.readU64 (pos + 176) = aW ∧
      t.readU64 (pos + 184) = 0 := by
    rw [← ht]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rdback
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rb
  refine ⟨hfarm, hv, htl, hpos, ?_, ?_, ?_, ?_, ?_, ⟨due, hdue', hmv⟩, hpda, hf.trans hf2⟩
  · rw [hf2.read64 (by addr) (by addr) (by ranges), r1, hl']
  · unfold accOf
    rw [hf2.read64 (by addr) (by addr) (by ranges), hf2.read64 (by addr) (by addr) (by ranges), r2, r3, hacc]
  · rw [hf2.read64 (by addr) (by addr) (by ranges), r4, hpaid, hdue']
  · unfold markOf
    rw [hf2.read64 (by addr) (by addr) (by ranges), hf2.read64 (by addr) (by addr) (by ranges), r5, r6, hacc]
  · rw [hf2.read64 (by addr) (by addr) (by ranges), r7]

/-! ## Stake -/

theorem handler_of_rest {s t : SvmState} (h : { t with mem := s.mem } = s) : t.cpiHandler = s.cpiHandler := by
  have := congrArg SvmState.cpiHandler h; exact this

theorem stackSp_of_rest {s t : SvmState} (h : { t with mem := s.mem } = s) : t.stackSp = s.stackSp := by
  have := congrArg SvmState.stackSp h; exact this

/-- The position before a Stake, as numbers: nothing if the account is new (magic 0), else its amount, mark and
rewards. -/
def prior (s : SvmState) (pos : AccountView) : Nat × Nat × Nat :=
  if s.readU64 (pos + 88) = 0 then (0, 0, 0)
  else ((s.readU64 (pos + 160)).toNat, markOf s pos, (s.readU64 (pos + 184)).toNat)

theorem stakePos_ok {pos farm user : AccountView} {progId : Ptr} {r : UInt64} {s s' : SvmState}
    (h : stakePos pos farm user progId s = .ok r s') :
    s' = s ∧ PosAccountOk s pos progId ∧ s.readU8 (user + 1) ≠ 0 ∧
    ((r = 1 ∧ s.readU64 (pos + 88) = 0 ∧ s.readU8 (pos + 1) ≠ 0) ∨
      (r = 0 ∧ s.readU64 (pos + 88) ≠ 0 ∧ PosOk s pos farm user progId)) := by
  unfold stakePos AccountView.readDataU64 at h
  simp only [ABI.accDataOffset, UInt64.reduceAdd] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hp, hs⟩ := checkPosAccount_ok h1; rw [hs] at h
  replace h := load64_ok h
  split at h
  · rename_i h0
    have h0' : s.readU64 (pos + 88) = 0 := by simpa using h0
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hsp, hs⟩ := requireSigner_ok h1; rw [hs] at h
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hsu, hs⟩ := requireSigner_ok h1; rw [hs] at h
    obtain ⟨rfl, hs⟩ := pure_ok h
    exact ⟨hs, hp, hsu, Or.inl ⟨rfl, h0', hsp⟩⟩
  · rename_i h0
    have h0' : ¬ s.readU64 (pos + 88) = 0 := by simpa using h0
    have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hpo, hs⟩ := checkPos_ok h1; rw [hs] at h
    obtain ⟨rfl, hs⟩ := pure_ok h
    exact ⟨hs, hp, hpo.2.2.2.2, Or.inr ⟨rfl, h0', hpo⟩⟩

/-- A successful Stake: the farm and the stake vault are the farm's; the user signed and the token account taken
from is the user's own; the position is an account of the program that is either new (and signed) or this farm's
and the user's; the schedule was brought up to the clock's slot and the position settled at the new `acc`; `amount`
moved from the user's token account to the stake vault, by a transfer the user signed, and was added to the
position and to the farm's total; the position now holds this farm's and this user's keys; nothing else changed. -/
structure StakeDone (farm pos user userTok vault mint : AccountView) (progId : Ptr) (amount : UInt64)
    (s s' : SvmState) : Prop where
  farmOk : FarmOk s farm progId
  vaultKey : key s (vault + 8) = key s (farm + 104)
  tokLen : 165 ≤ s.readU64 (userTok + 80)
  tokOwner : key s (user + 8) = key s (userTok + 120)
  mintOk : Mint2022Ok (fun i => s.mem (mint + 88 + i)) (s.readU64 (mint + 80))
  posAccount : PosAccountOk s pos progId
  userSigned : s.readU8 (user + 1) ≠ 0
  posCase : (s.readU64 (pos + 88) = 0 ∧ s.readU8 (pos + 1) ≠ 0) ∨ PosOk s pos farm user progId
  last' : (s'.readU64 (farm + 200)).toNat = (accrued s farm s.slot.toNat).1
  acc' : accOf s' farm = (accrued s farm s.slot.toNat).2.1
  total' : (s'.readU64 (farm + 224)).toNat = (s.readU64 (farm + 224)).toNat + amount.toNat
  magic' : s'.readU64 (pos + 88) = posMagic
  farm' : key s' (pos + 96) = key s (farm + 8)
  owner' : key s' (pos + 128) = key s (user + 8)
  amount' : (s'.readU64 (pos + 160)).toNat = (prior s pos).1 + amount.toNat
  mark' : markOf s' pos = (accrued s farm s.slot.toNat).2.1
  rewards' : (s'.readU64 (pos + 184)).toNat = (prior s pos).2.2 +
    earnedSpec (prior s pos).1 (prior s pos).2.1 (accrued s farm s.slot.toNat).2.1 accS
  moved : Moved s s' userTok mint vault user amount
  frame : Frame s s' s.stackSp [(pos + 88, 8), (farm + 224, 8), (farm + 216, 8), (farm + 208, 8), (farm + 200, 8),
    (pos + 128, 32), (pos + 96, 32), (pos + 184, 8), (pos + 176, 8), (pos + 168, 8), (pos + 160, 8),
    (userTok + 152, 8), (vault + 152, 8)]

set_option maxHeartbeats 4000000 in
theorem stake_ok {farm pos user userTok vault mint tokProg : AccountView} {progId : Ptr} {amount : UInt64}
    {s s' : SvmState} {u : Unit} {a6 : AccountView} (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hT2 : TransferChecked2022Spec s.cpiHandler)
    (hl : Layout s farm pos user userTok vault mint a6 tokProg)
    (h : stake farm pos user userTok vault mint tokProg progId amount s = .ok u s') :
    StakeDone farm pos user userTok vault mint progId amount s s' := by
  obtain ⟨hsp, h0, h01, h12, h23, h34, h45, h56, h67, hi, -, len3, len4, len5⟩ := hl
  unfold stake loadU64 storeU64 AccountView.readDataU8 AccountView.dataPtr AccountView.keyPtr at h
  simp only [ABI.accDataOffset, ABI.accKeyOffset, fStakeVault, fLast, fAcc, fAccW, fTotal, pFarm, pOwner, pAmount,
    pMark, pMarkW, pRewards, UInt64.reduceAdd, UInt64.add_assoc, UInt64.add_zero] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hfarm, hs⟩ := checkFarm_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hv, hs⟩ := requireKey_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨htl, hs⟩ := checkTokenAccount_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨hown, hs⟩ := requireKey_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨_, s1, h1, h⟩ := hb; obtain ⟨htok, hs⟩ := checkToken_ok h1; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨isNew, s1, h1, h⟩ := hb
  obtain ⟨hs, hpa, hsu, hcase⟩ := stakePos_ok h1; rw [hs] at h
  replace h := load64_ok h
  replace h := load8_ok h
  have hb := bind_ok h; clear h; obtain ⟨now, s1, h1, h⟩ := hb; obtain ⟨rfl, sc1⟩ := clockSlot_ok (by omega) (by omega) h1
  obtain ⟨⟨l', aF, aW⟩, s2, h2, h⟩ := bind_ok h
  obtain ⟨hl', hacc, sc2⟩ := accrue_at sc1 (by omega) (by omega) (by have := sc1.sp_ge; omega) h2
  have sc12 := sc1.trans sc2
  simp only at hl' hacc h
  -- the position's amount and its settled rewards
  have hb := bind_ok h; clear h; obtain ⟨a, s3, h3, h⟩ := hb
  have ha : a.toNat = (prior s pos).1 ∧ s3 = s2 := by
    unfold prior
    unfold priorAmount loadU64 at h3
    simp only [pAmount, UInt64.reduceAdd, UInt64.add_assoc] at h3
    rcases hcase with ⟨rfl, hz, -⟩ | ⟨rfl, hnz, -⟩
    · simp only [show ((1 : UInt64) != 0) = true from rfl, ite_true] at h3
      obtain ⟨rfl, hs⟩ := pure_ok h3
      exact ⟨by simp [hz], hs⟩
    · simp only [show ((0 : UInt64) != 0) = false from rfl, Bool.false_eq_true, ite_false] at h3
      simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h3
      obtain ⟨rfl, hs⟩ := h3
      exact ⟨by simp only [hnz, ite_false]; rw [sc12.read64 (by addr) (by addr)], hs.symm⟩
  obtain ⟨ha, hs3⟩ := ha
  rw [hs3] at h
  clear h3 hs3 s3
  have hb := bind_ok h; clear h; obtain ⟨rew', s3, h3, h⟩ := hb
  have hrew : rew'.toNat = (prior s pos).2.2 +
      earnedSpec (prior s pos).1 (prior s pos).2.1 (accrued s farm s.slot.toNat).2.1 accS ∧ Scratch 8 s2 s3 := by
    unfold prior
    unfold priorRewards at h3
    rcases hcase with ⟨rfl, hz, -⟩ | ⟨rfl, hnz, -⟩
    · simp only [show ((1 : UInt64) != 0) = true from rfl, ite_true] at h3
      obtain ⟨rfl, hs⟩ := pure_ok h3
      exact ⟨by simp [hz, earnedSpec], hs ▸ (Scratch.refl _).mono (by omega)⟩
    · simp only [show ((0 : UInt64) != 0) = false from rfl, Bool.false_eq_true, ite_false] at h3
      obtain ⟨hr, sc3⟩ := settle_at sc12 (by omega) (by omega) (by have := sc12.sp_ge; omega) h3
      exact ⟨by simp only [hnz, ite_false]; rw [hr, hacc], sc3⟩
  obtain ⟨hrew, sc3⟩ := hrew
  have sc := sc12.trans sc3
  have hb := bind_ok h; clear h; obtain ⟨am', s4, h4, h⟩ := hb; obtain ⟨ham, -, hs⟩ := checkedAdd64_ok h4; rw [hs] at h
  have hb := bind_ok h; clear h; obtain ⟨tot', s4, h4, h⟩ := hb; obtain ⟨htot, -, hs⟩ := checkedAdd64_ok h4; rw [hs] at h
  store; store; store; store; store
  have spge := sc.sp_ge; have sple := sc.sp_le
  generalize ht1 : (((((s3.writeU64 (farm + 200) l').writeU64 (farm + 208) aF).writeU64 (farm + 216) aW).writeU64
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
  store; store; store; store
  generalize ht : (((t3.writeU64 (pos + 160) am').writeU64 (pos + 168) aF).writeU64 (pos + 176) aW).writeU64
    (pos + 184) rew' = t at h
  have hf13 : Frame t1 t3 s.stackSp [(pos + 128, 32), (pos + 96, 32)] :=
    ((Frame.refl t1 _).copyKey (by addr) hk1).copyKey (by addr) hk2
  have hf23 : Frame t2 t3 s.stackSp [(pos + 128, 32)] := (Frame.refl t2 _).copyKey (by addr) hk2
  have hf3t : Frame t3 t s.stackSp [(pos + 184, 8), (pos + 176, 8), (pos + 168, 8), (pos + 160, 8)] := by
    rw [← ht]
    exact ((((Frame.refl t3 _).write64 _ _ (by addr)).write64 _ _ (by addr)).write64 _ _ (by addr)).write64 _ _
      (by addr)
  have hf : Frame s t s.stackSp [(pos + 88, 8), (farm + 224, 8), (farm + 216, 8), (farm + 208, 8), (farm + 200, 8),
      (pos + 128, 32), (pos + 96, 32), (pos + 184, 8), (pos + 176, 8), (pos + 168, 8), (pos + 160, 8)] :=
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
  have rb1 : t1.readU64 (farm + 200) = l' ∧ t1.readU64 (farm + 208) = aF ∧ t1.readU64 (farm + 216) = aW ∧
      t1.readU64 (farm + 224) = tot' ∧ t1.readU64 (pos + 88) = posMagic := by
    rw [← ht1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rdback
  have rb : t.readU64 (pos + 160) = am' ∧ t.readU64 (pos + 168) = aF ∧ t.readU64 (pos + 176) = aW ∧
      t.readU64 (pos + 184) = rew' := by
    rw [← ht]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rdback
  have e200 : (farm + 200).toNat = farm.toNat + 200 := by addr
  have e208 : (farm + 208).toNat = farm.toNat + 208 := by addr
  have e216 : (farm + 216).toNat = farm.toNat + 216 := by addr
  have e224 : (farm + 224).toNat = farm.toNat + 224 := by addr
  have e88 : (pos + 88).toNat = pos.toNat + 88 := by addr
  have htot' : tot'.toNat = (s.readU64 (farm + 224)).toNat + amount.toNat := htot
  have hcase' : (s.readU64 (pos + 88) = 0 ∧ s.readU8 (pos + 1) ≠ 0) ∨ PosOk s pos farm user progId :=
    hcase.elim (fun x => Or.inl x.2) (fun x => Or.inr x.2.2)
  refine ⟨hfarm, hv, htl, hown, htok.2, hpa, hsu, hcase', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmv, hf.trans hf2⟩
  · rw [hf2.read64 (by addr) (by addr) (by ranges), hf3t.read64 (by addr) (by addr) (by ranges),
      r1 _ (by omega) (by omega) (by omega), rb1.1, hl']
  · unfold accOf
    rw [hf2.read64 (by addr) (by addr) (by ranges), hf3t.read64 (by addr) (by addr) (by ranges),
      r1 _ (by omega) (by omega) (by omega), rb1.2.2.1,
      hf2.read64 (by addr) (by addr) (by ranges), hf3t.read64 (by addr) (by addr) (by ranges),
      r1 _ (by omega) (by omega) (by omega), rb1.2.1, hacc]
  · rw [hf2.read64 (by addr) (by addr) (by ranges), hf3t.read64 (by addr) (by addr) (by ranges),
      r1 _ (by omega) (by omega) (by omega), rb1.2.2.2.1, htot']
  · rw [hf2.read64 (by addr) (by addr) (by ranges), hf3t.read64 (by addr) (by addr) (by ranges),
      r1 _ (by omega) (by omega) (by omega), rb1.2.2.2.2]
  · rw [hf2.key (by addr) (by addr) (by ranges), hf3t.key (by addr) (by addr) (by ranges),
      hf23.key (by addr) (by addr) (by ranges), kf, hf1.key (by addr) (by addr) (by ranges)]
  · rw [hf2.key (by addr) (by addr) (by ranges), hf3t.key (by addr) (by addr) (by ranges), ko,
      ((Frame.refl t1 s.stackSp).copyKey (by addr) hk1).key (by addr) (by addr) (by ranges),
      hf1.key (by addr) (by addr) (by ranges)]
  · rw [hf2.read64 (by addr) (by addr) (by ranges), rb.1, ham, ha]
  · unfold markOf
    rw [hf2.read64 (by addr) (by addr) (by ranges), hf2.read64 (by addr) (by addr) (by ranges), rb.2.2.1, rb.2.1,
      hacc]
  · rw [hf2.read64 (by addr) (by addr) (by ranges), rb.2.2.2, hrew]

end LeanFarms
