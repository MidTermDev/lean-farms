import LeanFarms.Safety
import Lean.Elab.Tactic

/-!
# The signed transfer, run forwards

Kit's theorems say what a token transfer did when it succeeded. P4 needs the other direction: that the call lean-svm's
helper builds is one the token program accepts. This file follows the helper forwards: the frame it writes, the
invocation the runtime decodes from it, and the checks of `TransferCheckedLive` on that invocation.
-/

namespace LeanFarms

open LeanSVM Kit LeanSVM.CPI FarmSafety

/-- A step that succeeds, taken off the front of a run. -/
theorem bind_run {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s1 : SvmState} {a : α} {r : SvmStep β}
    (hm : m s = .ok a s1) (h : (m >>= f) s = r) : f a s1 = r := by
  simp only [bind_apply, hm] at h; exact h

/-! The primitive steps, each stated once. A run is followed by naming the step taken (`run1`), never by leaving
the step to `rfl`: with the step, its value and the state after it all unknown, unification is free to split
`m >>= f` some other way than it is written, and the kernel is then left to check that split by unfolding
whatever follows the step. -/

theorem ld8_run (p : Ptr) (s : SvmState) : rawLoadU8 p s = .ok (s.readU8 p) s := rfl
theorem ld32_run (p : Ptr) (s : SvmState) : rawLoadU32 p s = .ok (s.readU32 p) s := rfl
theorem ld64_run (p : Ptr) (s : SvmState) : rawLoadU64 p s = .ok (s.readU64 p) s := rfl
theorem st8_run (p : Ptr) (v : UInt8) (s : SvmState) : rawStoreU8 p v s = .ok () (s.writeU8 p v) := rfl
theorem st32_run (p : Ptr) (v : UInt32) (s : SvmState) : rawStoreU32 p v s = .ok () (s.writeU32 p v) := rfl
theorem st64_run (p : Ptr) (v : UInt64) (s : SvmState) : rawStoreU64 p v s = .ok () (s.writeU64 p v) := rfl

open Lean Elab Tactic Meta in
/-- One load, store or `pure` off the front of the run `h : (m >>= f) s = r`: the step's lemma is chosen by the name of
`m`, so nothing is tried that does not fit. -/
elab "run1 " h:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← inferType (← getLocalDeclFromUserName h.getId).toExpr)
  let m := ty.appFn!.appArg!.appFn!.appFn!.appArg!
  let lem ← match m.getAppFn.constName? with
    | some ``rawLoadU64 => `(ld64_run _ _) | some ``rawStoreU64 => `(st64_run _ _ _)
    | some ``rawLoadU8 => `(ld8_run _ _) | some ``rawStoreU8 => `(st8_run _ _ _)
    | some ``rawLoadU32 => `(ld32_run _ _) | some ``rawStoreU32 => `(st32_run _ _ _)
    | some ``Pure.pure => `(pure_apply _ _)
    | _ => throwError "run1: not a load, a store or a pure"
  evalTactic (← `(tactic| replace $h:ident := bind_run $lem $h))

/-- The account info of an account of the input, written on the stack: it lies in the input region as the
standard's liveness assumption asks (`InInput`). -/
theorem inInput_mk (ip acc len : UInt64) (sg wr : Bool) (h1 : ip.toNat + 24 ≤ 0x400000000)
    (h2 : 0x400000000 ≤ acc.toNat) (h3 : acc.toNat + 2 ^ 24 < 2 ^ 64) (h4 : len.toNat ≤ 10485760) :
    InInput ⟨ip, acc + 8, acc + 72, len, acc + 88, acc + 40, sg, wr⟩ := by
  have e8 : (acc + 8).toNat = acc.toNat + 8 := by addr
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, h1⟩, ?_⟩
  · show acc + 40 = acc + 8 + 32; rw [UInt64.add_assoc]; rfl
  · show acc + 72 = acc + 8 + 64; rw [UInt64.add_assoc]; rfl
  · show acc + 88 = acc + 8 + 80; rw [UInt64.add_assoc]; rfl
  · show (0x400000000 : UInt64).toNat ≤ (acc + 8).toNat; rw [e8]; exact Nat.le_trans h2 (Nat.le_add_right _ _)
  · show (acc + 8).toNat + 128 < 2 ^ 64; rw [e8]; omega
  · show (acc + 8).toNat + 80 + len.toNat ≤ 2 ^ 64; rw [e8]; omega

/-- The account info lean-svm writes at `p` for the account at `acc`: key, lamports, data length, data, owner, and
the signer and writable flags. -/
def InfoAt (t : SvmState) (p : UInt64) (acc : AccountView) (s : SvmState) : Prop :=
  t.readU64 p = acc + 8 ∧ t.readU64 (p + 8) = acc + 72 ∧ t.readU64 (p + 16) = s.readU64 (acc + 80) ∧
  t.readU64 (p + 24) = acc + 88 ∧ t.readU64 (p + 32) = acc + 40 ∧ t.mem (p + 48) = s.mem (acc + 1) ∧
  t.mem (p + 49) = s.mem (acc + 2)

set_option maxHeartbeats 8000000 in
/-- lean-svm's `TransferChecked` call, forwards: the frame of 344 bytes it writes below the stack pointer (the
instruction, its four metas, its four account infos, its data), and then the invocation on it. -/
theorem cpiExecTC_run {tp source mint dest auth : AccountView} {accs amt sig : UInt64} {dec : UInt8} {s : SvmState}
    (hsp : 344 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hauth : AboveStack s.stackSp auth)
    (a0 : s.readU64 (accs + 0) = source) (a1 : s.readU64 (accs + 8) = mint) (a2 : s.readU64 (accs + 16) = dest)
    (a3 : s.readU64 (accs + 24) = auth) :
    ∃ t : SvmState, t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp - 344 ∧
      (∀ x : UInt64, x.toNat < (s.stackSp - 344).toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      (t.readU64 (s.stackSp - 344 + 0) = tp + 8 ∧ t.readU64 (s.stackSp - 344 + 8) = s.stackSp - 344 + 40 ∧
        t.readU64 (s.stackSp - 344 + 16) = 4 ∧ t.readU64 (s.stackSp - 344 + 24) = s.stackSp - 344 + 328 ∧
        t.readU64 (s.stackSp - 344 + 32) = 10 ∧ t.mem (s.stackSp - 344 + 328) = 12 ∧
        t.readU64 (s.stackSp - 344 + 329) = amt ∧ t.mem (s.stackSp - 344 + 337) = dec) ∧
      (t.readU64 (s.stackSp - 344 + 40) = source + 8 ∧ t.mem (s.stackSp - 344 + 48) = 1 ∧
        t.mem (s.stackSp - 344 + 49) = 0 ∧
        t.readU64 (s.stackSp - 344 + 56) = mint + 8 ∧ t.mem (s.stackSp - 344 + 64) = 0 ∧
        t.mem (s.stackSp - 344 + 65) = 0 ∧
        t.readU64 (s.stackSp - 344 + 72) = dest + 8 ∧ t.mem (s.stackSp - 344 + 80) = 1 ∧
        t.mem (s.stackSp - 344 + 81) = 0 ∧
        t.readU64 (s.stackSp - 344 + 88) = auth + 8 ∧ t.mem (s.stackSp - 344 + 96) = 0 ∧
        t.mem (s.stackSp - 344 + 97) = 1) ∧
      InfoAt t (s.stackSp - 344 + 104) source s ∧ InfoAt t (s.stackSp - 344 + 160) mint s ∧
      InfoAt t (s.stackSp - 344 + 216) dest s ∧ InfoAt t (s.stackSp - 344 + 272) auth s ∧
      cpiExecTC tp accs amt dec sig s =
        (sysInvokeSignedC (s.stackSp - 344) (s.stackSp - 344 + 104) 4 sig (if sig == 0 then 0 else 1) >>= fun rc =>
          SolanaM.require (rc == 0) rc) t := by
  have hbN : (s.stackSp - 344).toNat + 344 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (s.stackSp - 344).toNat + 344 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hbR : (s.stackSp - 344).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  obtain ⟨hs80, hs80'⟩ := fact _ hsrc 80 (by decide)
  obtain ⟨hm80, hm80'⟩ := fact _ hmint 80 (by decide)
  obtain ⟨hd80, hd80'⟩ := fact _ hdst 80 (by decide)
  obtain ⟨ha80, ha80'⟩ := fact _ hauth 80 (by decide)
  have hx (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (a + c).toNat < (s.stackSp - 344).toNat ∨ (s.stackSp - 344).toNat + 344 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  have xs1 := hx _ hsrc 1 (by decide); have xs2 := hx _ hsrc 2 (by decide); have xs3 := hx _ hsrc 3 (by decide)
  have xm1 := hx _ hmint 1 (by decide); have xm2 := hx _ hmint 2 (by decide); have xm3 := hx _ hmint 3 (by decide)
  have xd1 := hx _ hdst 1 (by decide); have xd2 := hx _ hdst 2 (by decide); have xd3 := hx _ hdst 3 (by decide)
  have xa1 := hx _ hauth 1 (by decide); have xa2 := hx _ hauth 2 (by decide); have xa3 := hx _ hauth 3 (by decide)
  clear fact hx
  suffices H : ∀ r, cpiExecTC tp accs amt dec sig s = r → ∃ t : SvmState, t.cpiHandler = s.cpiHandler ∧
      t.stackSp = s.stackSp - 344 ∧
      (∀ x : UInt64, x.toNat < (s.stackSp - 344).toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      (t.readU64 (s.stackSp - 344 + 0) = tp + 8 ∧ t.readU64 (s.stackSp - 344 + 8) = s.stackSp - 344 + 40 ∧
        t.readU64 (s.stackSp - 344 + 16) = 4 ∧ t.readU64 (s.stackSp - 344 + 24) = s.stackSp - 344 + 328 ∧
        t.readU64 (s.stackSp - 344 + 32) = 10 ∧ t.mem (s.stackSp - 344 + 328) = 12 ∧
        t.readU64 (s.stackSp - 344 + 329) = amt ∧ t.mem (s.stackSp - 344 + 337) = dec) ∧
      (t.readU64 (s.stackSp - 344 + 40) = source + 8 ∧ t.mem (s.stackSp - 344 + 48) = 1 ∧
        t.mem (s.stackSp - 344 + 49) = 0 ∧
        t.readU64 (s.stackSp - 344 + 56) = mint + 8 ∧ t.mem (s.stackSp - 344 + 64) = 0 ∧
        t.mem (s.stackSp - 344 + 65) = 0 ∧
        t.readU64 (s.stackSp - 344 + 72) = dest + 8 ∧ t.mem (s.stackSp - 344 + 80) = 1 ∧
        t.mem (s.stackSp - 344 + 81) = 0 ∧
        t.readU64 (s.stackSp - 344 + 88) = auth + 8 ∧ t.mem (s.stackSp - 344 + 96) = 0 ∧
        t.mem (s.stackSp - 344 + 97) = 1) ∧
      InfoAt t (s.stackSp - 344 + 104) source s ∧ InfoAt t (s.stackSp - 344 + 160) mint s ∧
      InfoAt t (s.stackSp - 344 + 216) dest s ∧ InfoAt t (s.stackSp - 344 + 272) auth s ∧
      r = (sysInvokeSignedC (s.stackSp - 344) (s.stackSp - 344 + 104) 4 sig (if sig == 0 then 0 else 1) >>= fun rc =>
          SolanaM.require (rc == 0) rc) t from H _ rfl
  intro r h
  unfold cpiExecTC writeMeta writeAccountInfo writeInstruction storeU64 storeU8 loadU64 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  -- the four account pointers, from the caller's array
  run1 h; rw [a0] at h
  run1 h; rw [a1] at h
  run1 h; rw [a2] at h
  run1 h; rw [a3] at h
  -- the frame
  replace h := bind_run (m := rawStackAlloc 344) (a := s.stackSp - 344) (s1 := { s with stackSp := s.stackSp - 344 }) rfl h
  -- every store and load
  repeat (run1 h)
  simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, m_w64_out, m_w8_out, readU64_setStackSp,
    SvmState.readU8] at h
  refine ⟨_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.symm⟩
  · simp only [cpiHandler_writeU64, cpiHandler_writeU8]
  · simp only [stackSp_writeU64, stackSp_writeU8]
  · intro x hx
    rw [hbN.symm] at hx
    simp (disch := frame_disch) only [m_w64_out, m_w8_out]
  all_goals (try simp only [UInt64.add_assoc, UInt64.reduceAdd])
  all_goals simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off,
    m_w8_off, mem_writeU8_self]

end LeanFarms
