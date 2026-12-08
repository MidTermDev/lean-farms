import Kit

/-!
# A payment through the System program

Accounts: 0 the payer (signs, writable); 1 the recipient (writable); 2 the System program.
Instruction data: a u64 amount of lamports, little-endian: the payer sends it to the recipient by a call of the
System program's `Transfer` (lean-svm's `systemTransfer`). Refused if the payer did not sign, the recipient is not
writable, account 2 is not the System program, or the System program refuses.

Proven of the source: `checks_ok`, what the two checks before the call establish. Proven by `lsk prove`: on every
run that finishes, the build exits with the code and leaves the account bytes that `entrypoint` does, on inputs
laid out as the runtime lays them out (`InputLaidOut`) and assuming the runtime answers a call from what the call
contains and the accounts' bytes (`CpiSeesContents`, the kit's Spec/Cpi.lean; assumed, not proven). Tested only
(tests/, in LiteSVM): that the System program then moves the lamports. Kit has no specification of the System
program's Transfer.
-/

namespace Program

open LeanSVM Kit LeanSVM.CPI

@[inline] def checks (payer dest : AccountView) : SolanaM Unit := do
  requireSigner payer
  requireWritable dest

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (payer, dest, sys, ix, _) ← Input.parseStrict3 input
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let amt ← loadU64 ix.ptr 0
  checks payer dest
  checkSystemProg sys
  systemTransfer sys payer dest amt

/-! ## Proof

When the checks pass, the payer signed and the recipient is writable, and nothing changed. -/

theorem checks_ok {payer dest : AccountView} {s s' : SvmState} {u : Unit} (h : checks payer dest s = .ok u s') :
    s.readU8 (payer + 1) ≠ 0 ∧ s.readU8 (dest + 2) ≠ 0 ∧ s' = s := by
  unfold checks at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsig, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨hw, hs⟩ := requireWritable_ok h
  exact ⟨hsig, hw, hs⟩

end Program
