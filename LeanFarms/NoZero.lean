import LeanFarms.Program
import Spec.Lemmas

/-!
# The source never fails with code 0

Solana reads an exit code of 0 as success, so a run of the source that "failed" with 0 would be a success no
theorem about `.ok` describes. `entrypoint_nz`: whenever `LeanFarms.entrypoint` fails, its code is not 0. It is the
side condition `hne` of `FarmSafety.P1.of_build` … `P5.of_build` (`standard/FarmSafety/Standard.lean`).

Proven by walking the source, `entrypoint` and every function it calls down to lean-svm's loads, stores and
syscalls (`NZ`, `nz_basic`). Every error raised is a nonzero constant, with one exception, the token program's
answer to a transfer: the helper fails with the call's own return code, `SolanaM.require (rc == 0) rc`, which is
not 0 exactly when it fails (`nz_require_rc`). The Clock syscall's return code is not looked at by `clockSlot`, so
it cannot fail at all. Nothing is assumed about the input or about what the called program does.
-/

namespace LeanFarms

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math

/-- A computation that never fails with code 0. -/
def NZ {α : Type} (m : SolanaM α) : Prop := ∀ s c s', m s = .err c s' → c ≠ 0

theorem nz_def {α : Type} {m : SolanaM α} : NZ m ↔ ∀ s c s', m s = .err c s' → c ≠ 0 := Iff.rfl

theorem nz_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : NZ m) (hf : ∀ a, NZ (f a)) :
    NZ (m >>= f) := by
  intro s c s' h
  show c ≠ 0
  change (match m s with | .ok a s' => f a s' | .err c s' => .err c s') = _ at h
  split at h
  · exact hf _ _ _ _ h
  · rename_i e; cases h; exact hm _ _ _ e

theorem nz_pure {α : Type} (a : α) : NZ (pure a : SolanaM α) := fun _ _ _ h => by cases h
theorem nz_spure {α : Type} (a : α) : NZ (SolanaM.pure a) := fun _ _ _ h => by cases h
theorem nz_fail {α : Type} {c : UInt64} (hc : c ≠ 0) : NZ (SolanaM.fail c : SolanaM α) :=
  fun _ _ _ h => by cases h; exact hc
theorem nz_require {b : Bool} {c : UInt64} (hc : c ≠ 0) : NZ (SolanaM.require b c) := by
  intro s c' s' h; unfold SolanaM.require at h; split at h
  · cases h
  · cases h; exact hc
/-- A failed call fails with its own return code, which is then not 0. -/
theorem nz_require_rc (rc : UInt64) : NZ (SolanaM.require (rc == 0) rc) := by
  intro s c' s' h; unfold SolanaM.require at h; split at h
  · cases h
  · rename_i hr; cases h; intro e; subst e; exact hr rfl
theorem nz_ite {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α} (ha : NZ a) (hb : NZ b) :
    NZ (if p then a else b) := by split <;> assumption
/-- What cannot fail at all: lean-svm's loads, stores, stack allocation and syscalls. -/
theorem nz_of_ok {α : Type} {m : SolanaM α} (h : ∀ s, ∃ a s', m s = .ok a s') : NZ m := by
  intro s c s' e; obtain ⟨a, t, e'⟩ := h s; rw [e'] at e; cases e

theorem nz_rawLoadU8 (p : Ptr) : NZ (rawLoadU8 p) := nz_of_ok fun _ => ⟨_, _, rfl⟩
theorem nz_rawLoadU16 (p : Ptr) : NZ (rawLoadU16 p) := nz_of_ok fun _ => ⟨_, _, rfl⟩
theorem nz_rawLoadU32 (p : Ptr) : NZ (rawLoadU32 p) := nz_of_ok fun _ => ⟨_, _, rfl⟩
theorem nz_rawLoadU64 (p : Ptr) : NZ (rawLoadU64 p) := nz_of_ok fun _ => ⟨_, _, rfl⟩
theorem nz_rawStoreU8 (p : Ptr) (v : UInt8) : NZ (rawStoreU8 p v) := nz_of_ok fun _ => ⟨_, _, rfl⟩
theorem nz_rawStoreU32 (p : Ptr) (v : UInt32) : NZ (rawStoreU32 p v) := nz_of_ok fun _ => ⟨_, _, rfl⟩
theorem nz_rawStoreU64 (p : Ptr) (v : UInt64) : NZ (rawStoreU64 p v) := nz_of_ok fun _ => ⟨_, _, rfl⟩
theorem nz_rawStackAlloc (n : UInt64) : NZ (rawStackAlloc n) := nz_of_ok fun _ => ⟨_, _, rfl⟩
theorem nz_sysInvoke (a b c d e : UInt64) : NZ (sysInvokeSignedC a b c d e) := by
  apply nz_of_ok; intro s; unfold sysInvokeSignedC; split
  · exact ⟨_, _, rfl⟩
  · dsimp only; split <;> exact ⟨_, _, rfl⟩
theorem nz_getClock (p : UInt64) : NZ (getClock p) := by
  apply nz_of_ok; intro s; unfold getClock sysGetClock; split <;> exact ⟨_, _, rfl⟩

theorem nz_loadU8 (p o : UInt64) : NZ (loadU8 p o) := nz_rawLoadU8 _
theorem nz_storeU8 (p o : UInt64) (v : UInt8) : NZ (storeU8 p o v) := nz_rawStoreU8 _ _
theorem nz_loadU16 (p o : UInt64) : NZ (loadU16 p o) := nz_rawLoadU16 _
theorem nz_loadU32 (p o : UInt64) : NZ (loadU32 p o) := nz_rawLoadU32 _
theorem nz_storeU32 (p o : UInt64) (v : UInt32) : NZ (storeU32 p o v) := nz_rawStoreU32 _ _
theorem nz_loadU64 (p o : UInt64) : NZ (loadU64 p o) := nz_rawLoadU64 _
theorem nz_storeU64 (p o : UInt64) (v : UInt64) : NZ (storeU64 p o v) := nz_rawStoreU64 _ _
theorem nz_stackAlloc (n : UInt64) : NZ (stackAlloc n) := nz_rawStackAlloc _

theorem nz_numAccounts (p : Ptr) : NZ (Input.numAccounts p) := nz_rawLoadU64 _
theorem nz_skipAccounts (c r : UInt64) : NZ (Input.skipAccounts c r) :=
  nz_of_ok fun s => ⟨_, _, Spec.skipAccounts_eq' s c r⟩

/-- The scan of a mint's extensions fails only with the program's own error 7, whatever the fuel. -/
theorem nz_mintExts (d : Ptr) (len : UInt64) :
    ∀ (n : Nat) (off fuel : UInt64), fuel.toNat = n → NZ (mintExts d len off fuel) := by
  intro n
  induction n with
  | zero =>
    intro off fuel hf
    have e : fuel = 0 := UInt64.toNat_inj.mp hf
    rw [mintExts]; simp only [e, dite_true]
    exact nz_fail (by decide)
  | succ n ih =>
    intro off fuel hf
    have hne : fuel ≠ 0 := fun e => by rw [e] at hf; cases hf
    have hf' : (fuel - 1).toNat = n := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show (1 : UInt64).toNat ≤ _; simp; omega))]
      simp; omega
    rw [mintExts]; simp only [hne, dite_false]
    refine nz_ite (nz_pure _) (nz_bind (nz_loadU16 _ _) fun t => nz_ite (nz_pure _) ?_)
    exact nz_bind (nz_require (by decide)) fun _ => nz_bind (nz_loadU16 _ _) fun l => ih _ _ hf'

-- (so that `intro` in `nz_basic` does not unfold it)
attribute [irreducible] NZ

/-- Walk a computation down to its loads, stores, calls and checks: every `require` and `fail` has a nonzero
code, every failed call returns its nonzero code. A function with a lemma below is taken by its lemma; any other
(the inlined helpers, lean-svm's private ones) is opened by `apply nz_bind`. -/
syntax "nz_basic" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| nz_basic) => `(tactic| repeat' (first
      | intro _
      | with_reducible exact nz_rawLoadU8 _ | with_reducible exact nz_rawLoadU32 _
      | with_reducible exact nz_rawLoadU64 _ | with_reducible exact nz_rawStoreU8 _ _
      | with_reducible exact nz_rawStoreU32 _ _ | with_reducible exact nz_rawStoreU64 _ _
      | with_reducible exact nz_rawStackAlloc _ | with_reducible exact nz_sysInvoke _ _ _ _ _
      | with_reducible apply nz_getClock
      | with_reducible apply nz_loadU8 | with_reducible apply nz_loadU32 | with_reducible apply nz_loadU64
      | with_reducible apply nz_storeU8 | with_reducible apply nz_storeU32 | with_reducible apply nz_storeU64
      | with_reducible apply nz_stackAlloc
      | with_reducible apply nz_numAccounts | with_reducible apply nz_skipAccounts
      | with_reducible exact nz_pure _ | with_reducible exact nz_spure _
      | with_reducible exact nz_require_rc _
      | (with_reducible apply nz_require; decide)
      | (with_reducible apply nz_fail; decide)
      | with_reducible apply nz_pubkeyEq
      | with_reducible apply nz_nextCursor
      | (with_reducible apply nz_parseStrict8; decide)
      | (with_reducible apply nz_requireSigner; decide)
      | (with_reducible apply nz_requireWritable; decide)
      | (with_reducible apply nz_requireOwner; decide)
      | (with_reducible apply nz_requireKey; decide)
      | (with_reducible apply nz_requireDistinct; decide)
      | with_reducible apply nz_checkedMul64
      | with_reducible apply nz_checkedAdd64
      | (with_reducible apply nz_checkedSub64; decide)
      | with_reducible apply nz_mulDiv64
      | with_reducible apply nz_mulDiv64Ceil
      | with_reducible apply nz_copyKey
      | with_reducible apply nz_tokenKind
      | with_reducible apply nz_checkToken
      | with_reducible apply nz_transfer
      | with_reducible apply nz_transferSigned
      | with_reducible apply nz_checkFarm
      | with_reducible apply nz_checkPosAccount
      | with_reducible apply nz_checkPos
      | with_reducible apply nz_checkVault
      | with_reducible apply nz_checkTokenAccount
      | with_reducible apply nz_clockSlot
      | with_reducible apply nz_accrue
      | with_reducible apply nz_settle
      | with_reducible apply nz_priorAmount
      | with_reducible apply nz_priorRewards
      | with_reducible apply nz_openFarm
      | with_reducible apply nz_stakePos
      | with_reducible apply nz_stake
      | with_reducible apply nz_claim
      | with_reducible apply nz_exit
      | (simp only [AccountView.dataLen, AccountView.isSigner, AccountView.isWritable,
          AccountView.readDataU8, AccountView.readDataU32, AccountView.readDataU64])
      | apply nz_bind
      | apply nz_ite
      | split))

/-! ## lean-svm and the kit -/

theorem nz_pubkeyEq (a b : Ptr) : NZ (pubkeyEq a b) := by unfold pubkeyEq; nz_basic
theorem nz_nextCursor (a : AccountView) : NZ (AccountView.nextCursor a) := by unfold AccountView.nextCursor; nz_basic
theorem nz_parseStrict8 (a : Ptr) {e : UInt64} (he : e ≠ 0) : NZ (Input.parseStrict8 a e) := by
  unfold Input.parseStrict8 Input.parse8 AccountView.requireNonDup; nz_basic
  all_goals exact nz_fail he
theorem nz_requireSigner (a : AccountView) {e : UInt64} (he : e ≠ 0) : NZ (requireSigner a e) := by
  unfold requireSigner; nz_basic; exact nz_fail he
theorem nz_requireWritable (a : AccountView) {e : UInt64} (he : e ≠ 0) : NZ (requireWritable a e) := by
  unfold requireWritable; nz_basic; exact nz_fail he
theorem nz_requireOwner (a : AccountView) (k : Ptr) {e : UInt64} (he : e ≠ 0) : NZ (requireOwner a k e) := by
  unfold requireOwner; nz_basic; exact nz_fail he
theorem nz_requireKey (a : AccountView) (k : Ptr) {e : UInt64} (he : e ≠ 0) : NZ (requireKey a k e) := by
  unfold requireKey; nz_basic; exact nz_fail he
theorem nz_requireDistinct (a b : AccountView) {e : UInt64} (he : e ≠ 0) : NZ (requireDistinct a b e) := by
  unfold requireDistinct; nz_basic; exact nz_fail he
theorem nz_checkedMul64 (a b : UInt64) : NZ (checkedMul64 a b) := by unfold checkedMul64; nz_basic
theorem nz_checkedAdd64 (a b : UInt64) : NZ (checkedAdd64 a b) := by unfold checkedAdd64; nz_basic
theorem nz_checkedSub64 (a b : UInt64) {e : UInt64} (he : e ≠ 0) : NZ (checkedSub64 a b e) := by
  unfold checkedSub64; nz_basic; exact nz_fail he
theorem nz_mulDiv64 (a b c : UInt64) : NZ (mulDiv64 a b c) := by unfold mulDiv64; nz_basic
theorem nz_mulDiv64Ceil (a b c : UInt64) : NZ (mulDiv64Ceil a b c) := by unfold mulDiv64Ceil; nz_basic
theorem nz_copyKey (a b : Ptr) : NZ (copyKey a b) := by unfold copyKey; nz_basic
-- the two transfers: lean-svm's shared, private call ends in `SolanaM.require (rc == 0) rc`
theorem nz_transfer (a b c d e : AccountView) (amt : UInt64) (dec : UInt8) :
    NZ (tokenTransferChecked a b c d e amt dec) := by unfold tokenTransferChecked; nz_basic
theorem nz_transferSigned (a b c d e : AccountView) (amt : UInt64) (dec : UInt8) (t : UInt32) (k : Ptr)
    (bump : UInt8) : NZ (tokenTransferCheckedSigned a b c d e amt dec t k bump) := by
  unfold tokenTransferCheckedSigned; nz_basic

/-! ## The program -/

theorem nz_tokenKind (p : Ptr) : NZ (tokenKind p) := by unfold tokenKind; nz_basic
theorem nz_checkToken (a b : AccountView) : NZ (checkToken a b) := by
  unfold checkToken; nz_basic; exact nz_mintExts _ _ 8 166 8 rfl
theorem nz_checkFarm (a : AccountView) (p : Ptr) : NZ (checkFarm a p) := by unfold checkFarm; nz_basic
theorem nz_checkPosAccount (a : AccountView) (p : Ptr) : NZ (checkPosAccount a p) := by unfold checkPosAccount; nz_basic
theorem nz_checkPos (a b c : AccountView) (p : Ptr) : NZ (checkPos a b c p) := by unfold checkPos; nz_basic
theorem nz_checkVault (a b : AccountView) : NZ (checkVault a b) := by unfold checkVault; nz_basic
theorem nz_checkTokenAccount (a : AccountView) : NZ (checkTokenAccount a) := by unfold checkTokenAccount; nz_basic
theorem nz_clockSlot : NZ clockSlot := by unfold clockSlot; nz_basic
theorem nz_accrue (d : Ptr) (now : UInt64) : NZ (accrue d now) := by
  unfold accrue
  refine nz_bind (nz_loadU64 _ _) fun _ => nz_bind (nz_loadU64 _ _) fun _ => nz_bind (nz_loadU64 _ _) fun _ =>
    nz_bind (nz_loadU64 _ _) fun _ => nz_bind (nz_loadU64 _ _) fun _ => nz_bind (nz_loadU64 _ _) fun _ => ?_
  dsimp only
  refine nz_ite (nz_pure _) (nz_ite (nz_pure _) ?_)
  refine nz_bind (nz_checkedMul64 _ _) fun _ => nz_bind (nz_mulDiv64 _ _ _) fun _ =>
    nz_bind (nz_checkedAdd64 _ _) fun _ => ?_
  exact nz_ite (nz_bind (nz_checkedAdd64 _ _) fun _ => nz_pure _) (nz_pure _)
theorem nz_settle (p : Ptr) (a b : UInt64) : NZ (settle p a b) := by unfold settle; nz_basic
theorem nz_priorAmount (n : UInt64) (p : Ptr) : NZ (priorAmount n p) := by
  unfold priorAmount; exact nz_ite (nz_pure _) (nz_loadU64 _ _)
theorem nz_priorRewards (n : UInt64) (p : Ptr) (a b : UInt64) : NZ (priorRewards n p a b) := by
  unfold priorRewards; exact nz_ite (nz_pure _) (nz_settle _ _ _)
theorem nz_openFarm (a b c d e f g h : AccountView) (p i : Ptr) : NZ (openFarm a b c d e f g h p i) := by
  unfold openFarm; nz_basic
theorem nz_stakePos (a b c : AccountView) (p : Ptr) : NZ (stakePos a b c p) := by unfold stakePos; nz_basic
theorem nz_stake (a b c d e f g : AccountView) (p : Ptr) (n : UInt64) : NZ (stake a b c d e f g p n) := by
  unfold stake; nz_basic
theorem nz_claim (a b c d e f g h : AccountView) (p : Ptr) : NZ (claim a b c d e f g h p) := by
  unfold claim; nz_basic
theorem nz_exit (a b c d e f g h : AccountView) (p : Ptr) : NZ (exit a b c d e f g h p) := by
  unfold exit; nz_basic
theorem nz_entry (input : Ptr) : NZ (entrypoint input) := by unfold entrypoint; nz_basic

/-- **The source never fails with code 0.** -/
theorem entrypoint_nz : ∀ s c s', LeanFarms.entrypoint Spec.inputStart s = .err c s' → c ≠ 0 :=
  nz_def.mp (nz_entry Spec.inputStart)

end LeanFarms

#print axioms LeanFarms.entrypoint_nz
