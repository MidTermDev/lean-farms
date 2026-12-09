import LeanFarms.Open

/-!
# The whole program

Every successful run of the entrypoint parsed eight accounts in full and an instruction, changing nothing, and was
then exactly one of Open, Stake, Claim and Exit on those accounts: there is no other path to success.
-/

namespace LeanFarms

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math FarmSafety

/-- What a successful run did, after parsing. -/
def Outcome (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s s' : SvmState) :
    Prop :=
  (s.readU8 ix.ptr = 0 ∧ ix.len = 26 ∧ OpenDone a0 a1 a2 a3 a4 a5 a6 a7 progId ix.ptr s s') ∨
  (s.readU8 ix.ptr = 1 ∧ ix.len = 9 ∧ StakeDone a0 a1 a2 a3 a4 a5 progId (s.readU64 (ix.ptr + 1)) s s') ∨
  (s.readU8 ix.ptr = 2 ∧ ix.len = 1 ∧ ClaimDone a0 a1 a2 a3 a4 a5 a6 progId s s') ∨
  (s.readU8 ix.ptr = 3 ∧ ix.len = 1 ∧ ExitDone a0 a1 a2 a3 a4 a5 a6 progId s s')

theorem entrypoint_ok {input : Ptr} {s s' : SvmState} {u : Unit}
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey) (hT2 : TransferChecked2022Spec s.cpiHandler)
    (h : entrypoint input s = .ok u s') :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 ix progId,
      Input.parseStrict8 input Err.invalidAccountData s = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ix, progId) s ∧
      (Layout s a0 a1 a2 a3 a4 a5 a6 a7 → Outcome a0 a1 a2 a3 a4 a5 a6 a7 ix progId s s') := by
  unfold entrypoint at h
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, ix, progId⟩, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs, -⟩ := Input.parseStrict8_sound input _ s s1 a0 a1 a2 a3 a4 a5 a6 a7 ix progId h1
  rw [hs] at h1 h
  refine ⟨a0, a1, a2, a3, a4, a5, a6, a7, ix, progId, h1, fun hl => ?_⟩
  simp only at h
  unfold loadU8 loadU64 at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
  replace h := load8_ok h
  rw [UInt64.add_zero] at h
  split at h
  · rename_i hop
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hlen, hs⟩ := require_ok h1; rw [hs] at h
    exact Or.inl ⟨by simpa using hop, by simpa using hlen, open_ok hT hT2 hl h⟩
  · split at h
    · rename_i hop
      obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hlen, hs⟩ := require_ok h1; rw [hs] at h
      replace h := load64_ok h
      exact Or.inr (Or.inl ⟨by simpa using hop, by simpa using hlen, stake_ok hT hT2 hl h⟩)
    · split at h
      · rename_i hop
        obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hlen, hs⟩ := require_ok h1; rw [hs] at h
        exact Or.inr (Or.inr (Or.inl ⟨by simpa using hop, by simpa using hlen, claim_ok hT hT2 hl h⟩))
      · split at h
        · rename_i hop
          obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hlen, hs⟩ := require_ok h1; rw [hs] at h
          exact Or.inr (Or.inr (Or.inr ⟨by simpa using hop, by simpa using hlen, exit_ok hT hT2 hl h⟩))
        · cases h

end LeanFarms
