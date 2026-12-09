import LeanFarms.Sanity

/-!
# A step exists: one Open, run by Lean's kernel

The slots of the standard speak of every `Step` of the program. This file shows that there is one: a concrete
machine, as the runtime lays out an Open, on which the farm's source runs to success, and the two chains it goes
between. So the slots are not statements about nothing.

* `s0`: the machine. Its memory is given byte by byte (`segments`: eight accounts as the runtime serializes them,
  the 26 bytes of Open's instruction data, the program id), its clock is at slot 1000, and its call handler is the
  token model of `Sanity.lean` (`tokenModel sg pid`), proven there to meet `TransferCheckedSpec`, `TransferChecked2022Spec`, `AgaveSigners` and
  `TransferCheckedLive` together.
* `machine : Machine s0 pid`. The two signers' keys are points of ed25519 (`signers_on_curve`), and no seeds derive
  a point of the curve (`derived_off_curve`).
* `authority_derived`: the authority account's key is `createProgramAddress ["farm", farm key, [255]] pid`.
* `run : entrypoint Spec.inputStart s0 = .ok () s1`. Both token calls are accepted by the handler: the funder's
  transfer of the budget (5 a slot for 1000 slots: 5000) into the reward vault, and the authority's signed transfer
  of nothing.
* `step : Step (ofSource entrypoint) pid sg 1000 c0 c1`, `reach : Reach (ofSource entrypoint) pid c1` and
  `farm : IsFarm adapter pid c1 farmKey`, for the explicit chains `c0` and `c1`.

How the run is proven. The source is followed forwards as `Exit.lean` does (`open_run`, for any machine), down to
the two calls; there the token model's seventeen checks (`Accepts`) are each evaluated by Lean's kernel on the
frame the program wrote (`decide +kernel`: SHA-256 and the curve test included), and so is every other fact about
the concrete memory. The states are kept as terms (`sP`, `s2`, `s1`), and every byte the chains need is read back
from them by the kernel. Evaluating the whole run in one piece also works but takes 15 GB; piece by piece no
single check takes more than a third of that.

The keys are SHA-256 hashes of labels, the signers' chosen on the curve and the others not constrained; the
token program's account is given no data (nothing reads it). The data was generated outside Lean and is only
checked here.
-/

namespace LeanFarms.Witness

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math FarmSafety

set_option maxRecDepth 100000

/-! ## Runs, their values and their states -/

/-- The state a run ends in. -/
def stOf {α : Type} : SvmStep α → SvmState
  | .ok _ s => s
  | .err _ s => s

/-- The value of a run that succeeded. -/
def vOf {α : Type} [Inhabited α] : SvmStep α → α
  | .ok a _ => a
  | .err _ _ => default

/-! ## A call of the token model, forwards -/

instance (k : Key) : Decidable (IsTokenProgram k) := by unfold IsTokenProgram; infer_instance
instance (i : CpiAccountInfo) : Decidable (InInput i) := by unfold InInput Spec.SerialInfo; infer_instance
instance (p : Prop) [Decidable p] (d : UInt64 → UInt8) (l : UInt64) : Decidable (Plain p d l) := by
  unfold Plain; infer_instance
instance (d : UInt64 → UInt8) (l : UInt64) : Decidable (Mint2022Ok d l) := by unfold Mint2022Ok; infer_instance
instance (d : UInt64 → UInt8) (l : UInt64) : Decidable (MintLayout2022 d l) := by unfold MintLayout2022; infer_instance
instance (prog : Key) (mem : Mem) (i : CpiAccountInfo) : Decidable (TokenInfo prog mem i) := by
  unfold TokenInfo; infer_instance
instance (prog : Key) (mem : Mem) (i : CpiAccountInfo) : Decidable (MintInfo prog mem i) := by
  unfold MintInfo; infer_instance
instance (mem : Mem) (inv : CpiInvocation) (p k : ByteArray) : Decidable (Derived mem inv p k) := by
  unfold Derived; infer_instance

/-- The account info at `p` of a call, as the runtime decodes it. -/
def infoAt (mem : Mem) (p : UInt64) : CpiAccountInfo :=
  { infoPtr := p, keyPtr := memReadU64 mem p, lamportsPtr := memReadU64 mem (p + 8),
    dataLen := memReadU64 mem (p + 16), dataPtr := memReadU64 mem (p + 24), ownerPtr := memReadU64 mem (p + 32),
    isSigner := mem (p + 48) != 0, isWritable := mem (p + 49) != 0 }

theorem infos4 (mem : Mem) (p : UInt64) : decodeCpiInfos mem p (4 : UInt64).toNat =
    [infoAt mem p, infoAt mem (p + 56), infoAt mem (p + 56 + 56), infoAt mem (p + 56 + 56 + 56)] := rfl

/-- The call with four accounts whose instruction is at `ix` and whose infos are at `infos`. -/
def invAt (t : SvmState) (ix infos sp sl : UInt64) : CpiInvocation := decodeCpiInvocation t.mem ix infos 4 sp sl

/-- The token model accepts that call. -/
def AcceptsCall (sg : Key → Prop) (pid : Key) (t : SvmState) (ix infos sp sl : UInt64) : Prop :=
  Accepts sg pid t.mem (invAt t ix infos sp sl) (infoAt t.mem infos) (infoAt t.mem (infos + 56))
    (infoAt t.mem (infos + 56 + 56)) (infoAt t.mem (infos + 56 + 56 + 56))

/-- The memory the token model proposes: the amount taken from the source and added to the destination. -/
def movedMem (t : SvmState) (ix infos sp sl : UInt64) : Mem :=
  ((({ mem := t.mem } : SvmState).writeU64 ((infoAt t.mem infos).dataPtr + 64)
    (rd t.mem ((infoAt t.mem infos).dataPtr + 64) - rd t.mem ((invAt t ix infos sp sl).dataPtr + 1))).writeU64
    ((infoAt t.mem (infos + 56 + 56)).dataPtr + 64)
    (rd t.mem ((infoAt t.mem (infos + 56 + 56)).dataPtr + 64) + rd t.mem ((invAt t ix infos sp sl).dataPtr + 1))).mem

/-- The state after the call: what the runtime writes back of the proposed memory. -/
def afterCall (t : SvmState) (ix infos sp sl : UInt64) : SvmState :=
  { t with mem := fun a =>
      if cpiAddrWritable (movedMem t ix infos sp sl) (invAt t ix infos sp sl).infos a then movedMem t ix infos sp sl a
      else t.mem a }

/-- A call the token model accepts succeeds, and leaves `afterCall`. -/
theorem invoke_run {sg : Key → Prop} {pid : Key} {t : SvmState} {ix infos sp sl : UInt64}
    (hH : t.cpiHandler = tokenModel sg pid)
    (hg : (ix == 0 || ((4 : UInt64) != 0 && infos == 0) || (4 : UInt64) > 255) = false)
    (hA : AcceptsCall sg pid t ix infos sp sl) :
    (sysInvokeSignedC ix infos 4 sp sl >>= fun rc => SolanaM.require (rc == 0) rc) t =
      .ok () (afterCall t ix infos sp sl) := by
  have hm : t.cpiHandler t.mem (decodeCpiInvocation t.mem ix infos 4 sp sl) = (0, movedMem t ix infos sp sl) := by
    rw [hH]
    unfold tokenModel
    have e : (decodeCpiInvocation t.mem ix infos 4 sp sl).infos = [infoAt t.mem infos, infoAt t.mem (infos + 56),
        infoAt t.mem (infos + 56 + 56), infoAt t.mem (infos + 56 + 56 + 56)] := infos4 t.mem infos
    rw [e]
    simp only
    exact if_pos hA
  simp only [bind_apply]
  unfold sysInvokeSignedC
  simp only [hg, Bool.false_eq_true, ite_false, hm]
  rfl

/-- The frame of a `TransferChecked` call (the beginning of the kit's `cpiExecTC`, up to the call): the
instruction and where its account infos are. -/
def framed (tokProg : AccountView) (accs4Ptr : Ptr) (amount : UInt64) (decimals : UInt8) : SolanaM (Ptr × Ptr) := do
  let source    ← loadU64 accs4Ptr 0
  let mint      ← loadU64 accs4Ptr 8
  let dest      ← loadU64 accs4Ptr 16
  let authority ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  writeMeta metas        source    1 0
  writeMeta (metas + 16) mint      0 0
  writeMeta (metas + 32) dest      1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) authority
  writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  return (buf, infos)

/-- What `tokenTransferChecked` does before its call: the four accounts on the stack, then the frame. Gives the
instruction, the infos, and the signer seeds (none). -/
def frameU (tp src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) : SolanaM (Ptr × Ptr × Ptr) := do
  let accs4 ← stackAlloc 32
  storeU64 accs4 0 src
  storeU64 accs4 8 mint
  storeU64 accs4 16 dst
  storeU64 accs4 24 auth
  let p ← framed tp accs4 amt dec
  return (p.1, p.2, 0)

/-- What `tokenTransferCheckedSigned` does before its call: the four accounts and the seeds `[tag, key, bump]` on the
stack, then the frame. -/
def frameS (tp src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8) (tag : UInt32) (keySeed : Ptr)
    (bump : UInt8) : SolanaM (Ptr × Ptr × Ptr) := do
  let sbuf ← stackAlloc 104
  storeU64 sbuf 0  src
  storeU64 sbuf 8  mint
  storeU64 sbuf 16 dst
  storeU64 sbuf 24 pda
  let seedBuf    := sbuf + 32
  let seedsArr   := sbuf + 40
  let signersArr := sbuf + 88
  storeU32 seedBuf 0 tag
  storeU8  seedBuf 4 bump
  storeU64 seedsArr 0  seedBuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 keySeed
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (seedBuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  let p ← framed tp sbuf amt dec
  return (p.1, p.2, signersArr)

/-- The call after a frame. -/
def callOf (p : Ptr × Ptr × Ptr) : SolanaM Unit := do
  let rc ← sysInvokeSignedC p.1 p.2.1 4 p.2.2 (if p.2.2 == 0 then 0 else 1)
  SolanaM.require (rc == 0) rc

theorem frameU_eq (tp src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (s : SvmState) :
    frameU tp src mint dst auth amt dec s =
      .ok (vOf (frameU tp src mint dst auth amt dec s)) (stOf (frameU tp src mint dst auth amt dec s)) := rfl

theorem frameS_eq (tp src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8) (tag : UInt32) (keySeed : Ptr)
    (bump : UInt8) (s : SvmState) :
    frameS tp src mint dst pda amt dec tag keySeed bump s =
      .ok (vOf (frameS tp src mint dst pda amt dec tag keySeed bump s))
        (stOf (frameS tp src mint dst pda amt dec tag keySeed bump s)) := rfl

theorem frameU_handler (tp src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (s : SvmState) :
    (stOf (frameU tp src mint dst auth amt dec s)).cpiHandler = s.cpiHandler := rfl

theorem frameS_handler (tp src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8) (tag : UInt32) (keySeed : Ptr)
    (bump : UInt8) (s : SvmState) :
    (stOf (frameS tp src mint dst pda amt dec tag keySeed bump s)).cpiHandler = s.cpiHandler := rfl

theorem transfer_split (tp src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (s : SvmState) :
    tokenTransferChecked tp src mint dst auth amt dec s = (frameU tp src mint dst auth amt dec >>= callOf) s := by
  rw [tokenTransferChecked_eq]
  rfl

theorem transferSigned_split (tp src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8) (tag : UInt32)
    (keySeed : Ptr) (bump : UInt8) (s : SvmState) :
    tokenTransferCheckedSigned tp src mint dst pda amt dec tag keySeed bump s =
      (frameS tp src mint dst pda amt dec tag keySeed bump >>= callOf) s := by
  rw [tokenTransferCheckedSigned_eq]
  rfl

/-! ## Open, forwards -/

/-- A run succeeded. -/
def okB {α : Type} : SvmStep α → Bool
  | .ok _ _ => true
  | .err _ _ => false

theorem checkVault_run {vault auth : AccountView} {s : SvmState} (h : VaultOk s vault auth) :
    checkVault vault auth s = .ok () s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  suffices H : ∀ r, checkVault vault auth s = r → r = .ok () s from (H _ rfl)
  intro r h
  unfold checkVault AccountView.dataLen AccountView.readDataU32 AccountView.readDataU8 AccountView.dataPtr
    AccountView.ownerPtr at h
  simp only [ABI.accDataLenOffset, ABI.accDataOffset, ABI.accOwnerOffset, UInt64.reduceAdd, UInt64.add_assoc] at h
  obtain ⟨k, hk1, hk2⟩ : ∃ k, tokenKind (vault + 40) s = .ok k s ∧ (k != 0) = true :=
    h1.elim (fun e => ⟨1, tokenKind_run_spl e, rfl⟩) (fun e => ⟨2, tokenKind_run_2022 e, rfl⟩)
  replace h := bind_run hk1 h
  replace h := bind_run (require_run hk2) h
  run1 h
  rcases h2 with e | ⟨e1, e2, e3⟩
  · rw [e, if_neg (by decide)] at h
    replace h := bind_run (requireKey_run h3) h
    run1 h
    replace h := bind_run (require_run (by rw [h4]; rfl)) h
    run1 h
    replace h := bind_run (require_run (by rw [h5]; rfl)) h
    run1 h
    replace h := bind_run (require_run (by rw [h6]; rfl)) h
    run1 h
    rw [require_run (by rw [h7]; rfl)] at h
    exact h.symm
  · rw [e1, if_pos (by decide)] at h
    run1 h
    replace h := bind_run (require_run (by rw [e1]; rfl)) h
    run1 h
    replace h := bind_run (require_run (by rw [e2]; rfl)) h
    run1 h
    replace h := bind_run (require_run (by rw [e3]; rfl)) h
    replace h := bind_run (requireKey_run h3) h
    run1 h
    replace h := bind_run (require_run (by rw [h4]; rfl)) h
    run1 h
    replace h := bind_run (require_run (by rw [h5]; rfl)) h
    run1 h
    replace h := bind_run (require_run (by rw [h6]; rfl)) h
    run1 h
    rw [require_run (by rw [h7]; rfl)] at h
    exact h.symm

theorem requireDistinct_run {a b : AccountView} {e : UInt64} {s : SvmState}
    (h : Kit.key s (a + 8) ≠ Kit.key s (b + 8)) : requireDistinct a b e s = .ok () s := by
  rw [requireDistinct_eq, if_pos h]

theorem checkedMul64_run {a b : UInt64} {s : SvmState} (h : a.toNat * b.toNat < 2 ^ 64) :
    checkedMul64 a b s = .ok (a * b) s := by rw [checkedMul64_eq, if_pos h]

theorem clockSlot_run {s : SvmState} (hsp : 40 < s.stackSp.toNat) (hhi : s.stackSp.toNat + 4096 < 2 ^ 64) :
    clockSlot s = .ok s.slot (stOf (clockSlot s)) := by
  have hok : okB (clockSlot s) = true := by
    unfold clockSlot stackAlloc getClock loadU64 rawStackAlloc sysGetClock
    simp only [bind_apply]
    split <;> rename_i heq <;> split at heq <;> first | rfl | cases heq
  cases h : clockSlot s with
  | ok t s' => obtain ⟨rfl, -⟩ := clockSlot_ok hsp hhi h; rfl
  | err c s' => rw [h] at hok; cases hok

/-- The record Open writes into the farm. -/
def openWrites (farm stakeVault rewardVault : AccountView) (bump : UInt8) (rate start endSlot : UInt64) :
    SolanaM Unit := do
  rawStoreU64 (farm + 88) farmMagic
  rawStoreU64 (farm + 96) bump.toUInt64
  copyKey (farm + 104) (stakeVault + 8)
  copyKey (farm + 136) (rewardVault + 8)
  rawStoreU64 (farm + 168) rate
  rawStoreU64 (farm + 176) start
  rawStoreU64 (farm + 184) endSlot
  rawStoreU64 (farm + 192) 0
  rawStoreU64 (farm + 200) start
  rawStoreU64 (farm + 208) 0
  rawStoreU64 (farm + 216) 0
  rawStoreU64 (farm + 224) 0
  rawStoreU64 (farm + 232) 0

/-- The state in which Open makes its two transfers: the clock read (40 bytes of stack), the record written. -/
def openState (farm stakeVault rewardVault : AccountView) (bump : UInt8) (rate start endSlot : UInt64)
    (s : SvmState) : SvmState :=
  stOf (openWrites farm stakeVault rewardVault bump rate start endSlot (stOf (clockSlot s)))

/-- Open, forwards: when its checks hold it reads the clock, writes the record and makes the two transfers. -/
theorem open_run {farm funder funderTok rewardVault rewardMint auth tokProg stakeVault : AccountView}
    {progId ixPtr : Ptr} {s : SvmState} {bump dec : UInt8} {rate start endSlot : UInt64}
    (c1 : s.readU8 (farm + 1) ≠ 0) (c2 : s.readU8 (farm + 2) ≠ 0) (c3 : Kit.key s (farm + 40) = Kit.key s progId)
    (c4 : s.readU64 (farm + 80) = 152) (c5 : s.readU64 (farm + 88) = 0) (c6 : s.readU8 (funder + 1) ≠ 0)
    (c7 : 165 ≤ s.readU64 (funderTok + 80)) (c7' : Kit.key s (funder + 8) = Kit.key s (funderTok + 120))
    (c8 : s.readU8 (auth + 1) = 0)
    (c9 : TokOk s tokProg rewardMint)
    (c10 : VaultOk s stakeVault auth) (c11 : VaultOk s rewardVault auth)
    (c12 : Kit.key s (stakeVault + 8) ≠ Kit.key s (rewardVault + 8))
    (hb : s.readU8 (ixPtr + 1) = bump) (hr : s.readU64 (ixPtr + 2) = rate) (hs : s.readU64 (ixPtr + 10) = start)
    (he : s.readU64 (ixPtr + 18) = endSlot) (hd : s.readU8 (rewardMint + 132) = dec)
    (hsp : 40 < s.stackSp.toNat) (hhi : s.stackSp.toNat + 4096 < 2 ^ 64)
    (c13 : (s.slot <= start && start < endSlot) = true) (c14 : rate.toNat * (endSlot - start).toNat < 2 ^ 64)
    (c15 : (rate * (endSlot - start) != 0) = true) :
    openFarm farm funder funderTok rewardVault rewardMint auth tokProg stakeVault progId ixPtr s =
      (tokenTransferChecked tokProg funderTok rewardMint rewardVault funder (rate * (endSlot - start)) dec >>= fun _ =>
        tokenTransferCheckedSigned tokProg rewardVault rewardMint funderTok auth 0 dec tagAuth (farm + 8) bump)
        (openState farm stakeVault rewardVault bump rate start endSlot s) := by
  suffices H : ∀ r, openFarm farm funder funderTok rewardVault rewardMint auth tokProg stakeVault progId ixPtr s = r →
      r = _ from (H _ rfl)
  intro r h
  unfold openFarm loadU64 loadU8 storeU64 AccountView.readDataU8 AccountView.readDataU64 AccountView.dataLen
    AccountView.dataPtr AccountView.keyPtr at h
  simp only [ABI.accDataOffset, ABI.accKeyOffset, ABI.accDataLenOffset, fBump, fStakeVault, fRewardVault, fRate,
    fStart, fEnd, fSpare, fLast, fAcc, fAccW, fTotal, fPaid, UInt64.reduceAdd, UInt64.add_assoc, UInt64.add_zero]
    at h
  replace h := bind_run (requireSigner_run c1) h
  replace h := bind_run (requireWritable_run c2) h
  replace h := bind_run (requireOwner_run c3) h
  replace h := bind_run rfl h
  replace h := bind_run (require_run (by rw [c4]; rfl)) h
  replace h := bind_run rfl h
  replace h := bind_run (require_run (by rw [c5]; rfl)) h
  replace h := bind_run (requireSigner_run c6) h
  replace h := bind_run (checkTokenAccount_run c7) h
  replace h := bind_run (requireKey_run c7') h
  replace h := bind_run rfl h
  simp only [ABI.accIsSignerOffset] at h
  replace h := bind_run (require_run (by rw [c8]; rfl)) h
  replace h := bind_run (checkToken_run c9) h
  replace h := bind_run (checkVault_run c10) h
  replace h := bind_run (checkVault_run c11) h
  replace h := bind_run (requireDistinct_run c12) h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  rw [hb, hr, hs, he, hd] at h
  replace h := bind_run (clockSlot_run hsp hhi) h
  replace h := bind_run (require_run c13) h
  replace h := bind_run (checkedMul64_run c14) h
  replace h := bind_run (require_run c15) h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  replace h := bind_run rfl h
  exact h.symm

/-- The entrypoint on an Open: instruction data of 26 bytes beginning with 0. -/
theorem entrypoint_open {s : SvmState} (hF : ∀ i < 8, Full s i) (hlen : dataLen s = 26)
    (hop : s.mem (dataPtr s) = 0) :
    entrypoint Spec.inputStart s =
      openFarm (entry s 0) (entry s 1) (entry s 2) (entry s 3) (entry s 4) (entry s 5) (entry s 6) (entry s 7)
        (dataPtr s + dataLen s) (dataPtr s) s := by
  suffices H : ∀ r, entrypoint Spec.inputStart s = r → r = _ from (H _ rfl)
  intro r h
  unfold entrypoint loadU8 at h
  replace h := bind_run (parse8_run hF) h
  simp only at h
  replace h := bind_run (require_run (by rw [hlen]; rfl)) h
  replace h := bind_run rfl h
  have e : s.readU8 (dataPtr s + 0) = 0 := by rw [UInt64.add_zero]; exact hop
  rw [e] at h
  simp only [show ((0 : UInt8) == 0) = true from rfl, ite_true] at h
  replace h := bind_run (require_run (by rw [hlen]; rfl)) h
  exact h.symm

/-! ## The machine -/

/-- The program id, the eight accounts' keys (and two owners), the bump, and the accounts' data before and
after. -/
def pid : Key := ⟨#[123, 16, 164, 125, 113, 168, 94, 111, 11, 50, 161, 100, 177, 53, 201, 15, 88, 122, 17, 109, 28, 135, 185, 192, 163, 146, 44, 172, 165, 142, 29, 114]⟩
def farmKey : Key := ⟨#[180, 246, 208, 21, 172, 60, 183, 140, 26, 159, 249, 25, 48, 122, 132, 158, 235, 224, 47, 189, 148, 160, 22, 211, 244, 58, 36, 23, 251, 179, 139, 83]⟩
def funderKey : Key := ⟨#[167, 53, 134, 254, 193, 76, 115, 67, 155, 219, 201, 190, 158, 185, 2, 51, 77, 198, 156, 61, 4, 214, 82, 125, 104, 192, 11, 253, 25, 72, 207, 137]⟩
def funderTokKey : Key := ⟨#[249, 196, 77, 53, 176, 233, 23, 95, 120, 227, 10, 104, 249, 33, 167, 138, 107, 155, 71, 12, 55, 170, 255, 167, 191, 108, 29, 76, 225, 22, 41, 11]⟩
def rewardVaultKey : Key := ⟨#[12, 25, 14, 156, 126, 159, 72, 24, 115, 166, 138, 188, 25, 140, 143, 236, 189, 194, 241, 37, 164, 227, 227, 82, 164, 206, 85, 16, 208, 111, 205, 211]⟩
def rewardMintKey : Key := ⟨#[19, 75, 168, 135, 50, 178, 95, 230, 104, 110, 117, 22, 55, 57, 28, 147, 13, 52, 103, 131, 86, 115, 217, 119, 95, 191, 3, 243, 104, 31, 48, 154]⟩
def authKey : Key := ⟨#[96, 2, 79, 121, 207, 26, 114, 131, 52, 46, 108, 200, 132, 237, 118, 44, 84, 11, 9, 27, 213, 88, 237, 188, 85, 161, 37, 125, 171, 233, 15, 9]⟩
def stakeVaultKey : Key := ⟨#[98, 214, 125, 148, 88, 40, 26, 192, 123, 3, 219, 46, 141, 27, 17, 62, 183, 143, 211, 178, 109, 250, 142, 19, 222, 10, 94, 231, 230, 42, 81, 35]⟩
def stakeMintKey : Key := ⟨#[52, 212, 121, 65, 118, 12, 232, 203, 108, 112, 68, 190, 232, 131, 162, 118, 62, 47, 96, 229, 192, 245, 79, 165, 169, 70, 120, 5, 48, 197, 79, 194]⟩
def loaderKey : Key := ⟨#[2, 168, 246, 145, 78, 136, 161, 107, 189, 35, 149, 133, 95, 100, 4, 217, 180, 244, 86, 183, 130, 27, 176, 20, 87, 73, 66, 140, 0, 0, 0, 0]⟩
def systemKey : Key := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
def bump : UInt8 := 255
def funderTok0 : List UInt8 := [19, 75, 168, 135, 50, 178, 95, 230, 104, 110, 117, 22, 55, 57, 28, 147, 13, 52, 103, 131, 86, 115, 217, 119, 95, 191, 3, 243, 104, 31, 48, 154, 167, 53, 134, 254, 193, 76, 115, 67, 155, 219, 201, 190, 158, 185, 2, 51, 77, 198, 156, 61, 4, 214, 82, 125, 104, 192, 11, 253, 25, 72, 207, 137, 64, 66, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rewardVault0 : List UInt8 := [19, 75, 168, 135, 50, 178, 95, 230, 104, 110, 117, 22, 55, 57, 28, 147, 13, 52, 103, 131, 86, 115, 217, 119, 95, 191, 3, 243, 104, 31, 48, 154, 96, 2, 79, 121, 207, 26, 114, 131, 52, 46, 108, 200, 132, 237, 118, 44, 84, 11, 9, 27, 213, 88, 237, 188, 85, 161, 37, 125, 171, 233, 15, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rewardMint0 : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 66, 15, 0, 0, 0, 0, 0, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def stakeVault0 : List UInt8 := [52, 212, 121, 65, 118, 12, 232, 203, 108, 112, 68, 190, 232, 131, 162, 118, 62, 47, 96, 229, 192, 245, 79, 165, 169, 70, 120, 5, 48, 197, 79, 194, 96, 2, 79, 121, 207, 26, 114, 131, 52, 46, 108, 200, 132, 237, 118, 44, 84, 11, 9, 27, 213, 88, 237, 188, 85, 161, 37, 125, 171, 233, 15, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def farm1 : List UInt8 := [76, 70, 65, 82, 77, 48, 48, 49, 255, 0, 0, 0, 0, 0, 0, 0, 98, 214, 125, 148, 88, 40, 26, 192, 123, 3, 219, 46, 141, 27, 17, 62, 183, 143, 211, 178, 109, 250, 142, 19, 222, 10, 94, 231, 230, 42, 81, 35, 12, 25, 14, 156, 126, 159, 72, 24, 115, 166, 138, 188, 25, 140, 143, 236, 189, 194, 241, 37, 164, 227, 227, 82, 164, 206, 85, 16, 208, 111, 205, 211, 5, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 208, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def funderTok1 : List UInt8 := [19, 75, 168, 135, 50, 178, 95, 230, 104, 110, 117, 22, 55, 57, 28, 147, 13, 52, 103, 131, 86, 115, 217, 119, 95, 191, 3, 243, 104, 31, 48, 154, 167, 53, 134, 254, 193, 76, 115, 67, 155, 219, 201, 190, 158, 185, 2, 51, 77, 198, 156, 61, 4, 214, 82, 125, 104, 192, 11, 253, 25, 72, 207, 137, 184, 46, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rewardVault1 : List UInt8 := [19, 75, 168, 135, 50, 178, 95, 230, 104, 110, 117, 22, 55, 57, 28, 147, 13, 52, 103, 131, 86, 115, 217, 119, 95, 191, 3, 243, 104, 31, 48, 154, 96, 2, 79, 121, 207, 26, 114, 131, 52, 46, 108, 200, 132, 237, 118, 44, 84, 11, 9, 27, 213, 88, 237, 188, 85, 161, 37, 125, 171, 233, 15, 9, 136, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- The input, as the runtime serializes it: the count, the eight accounts (flags, key, owner, lamports, data
length, data; then the rent epoch after the 10240 spare bytes), the instruction data and the program id. -/
def segments : List (Nat × Nat × List UInt8) := [
  (0, 8, [8, 0, 0, 0, 0, 0, 0, 0]),
  (8, 240, [255, 1, 1, 0, 0, 0, 0, 0, 180, 246, 208, 21, 172, 60, 183, 140, 26, 159, 249, 25, 48, 122, 132, 158, 235, 224, 47, 189, 148, 160, 22, 211, 244, 58, 36, 23, 251, 179, 139, 83, 123, 16, 164, 125, 113, 168, 94, 111, 11, 50, 161, 100, 177, 53, 201, 15, 88, 122, 17, 109, 28, 135, 185, 192, 163, 146, 44, 172, 165, 142, 29, 114, 128, 188, 29, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (10488, 8, [255, 255, 255, 255, 255, 255, 255, 255]),
  (10496, 88, [255, 1, 0, 0, 0, 0, 0, 0, 167, 53, 134, 254, 193, 76, 115, 67, 155, 219, 201, 190, 158, 185, 2, 51, 77, 198, 156, 61, 4, 214, 82, 125, 104, 192, 11, 253, 25, 72, 207, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 202, 154, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20824, 8, [255, 255, 255, 255, 255, 255, 255, 255]),
  (20832, 253, [255, 0, 1, 0, 0, 0, 0, 0, 249, 196, 77, 53, 176, 233, 23, 95, 120, 227, 10, 104, 249, 33, 167, 138, 107, 155, 71, 12, 55, 170, 255, 167, 191, 108, 29, 76, 225, 22, 41, 11, 6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169, 240, 29, 31, 0, 0, 0, 0, 0, 165, 0, 0, 0, 0, 0, 0, 0, 19, 75, 168, 135, 50, 178, 95, 230, 104, 110, 117, 22, 55, 57, 28, 147, 13, 52, 103, 131, 86, 115, 217, 119, 95, 191, 3, 243, 104, 31, 48, 154, 167, 53, 134, 254, 193, 76, 115, 67, 155, 219, 201, 190, 158, 185, 2, 51, 77, 198, 156, 61, 4, 214, 82, 125, 104, 192, 11, 253, 25, 72, 207, 137, 64, 66, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (31328, 8, [255, 255, 255, 255, 255, 255, 255, 255]),
  (31336, 253, [255, 0, 1, 0, 0, 0, 0, 0, 12, 25, 14, 156, 126, 159, 72, 24, 115, 166, 138, 188, 25, 140, 143, 236, 189, 194, 241, 37, 164, 227, 227, 82, 164, 206, 85, 16, 208, 111, 205, 211, 6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169, 240, 29, 31, 0, 0, 0, 0, 0, 165, 0, 0, 0, 0, 0, 0, 0, 19, 75, 168, 135, 50, 178, 95, 230, 104, 110, 117, 22, 55, 57, 28, 147, 13, 52, 103, 131, 86, 115, 217, 119, 95, 191, 3, 243, 104, 31, 48, 154, 96, 2, 79, 121, 207, 26, 114, 131, 52, 46, 108, 200, 132, 237, 118, 44, 84, 11, 9, 27, 213, 88, 237, 188, 85, 161, 37, 125, 171, 233, 15, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (41832, 8, [255, 255, 255, 255, 255, 255, 255, 255]),
  (41840, 170, [255, 0, 0, 0, 0, 0, 0, 0, 19, 75, 168, 135, 50, 178, 95, 230, 104, 110, 117, 22, 55, 57, 28, 147, 13, 52, 103, 131, 86, 115, 217, 119, 95, 191, 3, 243, 104, 31, 48, 154, 6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169, 96, 77, 22, 0, 0, 0, 0, 0, 82, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 66, 15, 0, 0, 0, 0, 0, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (52256, 8, [255, 255, 255, 255, 255, 255, 255, 255]),
  (52264, 88, [255, 0, 0, 0, 0, 0, 0, 0, 96, 2, 79, 121, 207, 26, 114, 131, 52, 46, 108, 200, 132, 237, 118, 44, 84, 11, 9, 27, 213, 88, 237, 188, 85, 161, 37, 125, 171, 233, 15, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (62592, 8, [255, 255, 255, 255, 255, 255, 255, 255]),
  (62600, 88, [255, 0, 0, 1, 0, 0, 0, 0, 6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169, 2, 168, 246, 145, 78, 136, 161, 107, 189, 35, 149, 133, 95, 100, 4, 217, 180, 244, 86, 183, 130, 27, 176, 20, 87, 73, 66, 140, 0, 0, 0, 0, 192, 106, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (72928, 8, [255, 255, 255, 255, 255, 255, 255, 255]),
  (72936, 253, [255, 0, 0, 0, 0, 0, 0, 0, 98, 214, 125, 148, 88, 40, 26, 192, 123, 3, 219, 46, 141, 27, 17, 62, 183, 143, 211, 178, 109, 250, 142, 19, 222, 10, 94, 231, 230, 42, 81, 35, 6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169, 240, 29, 31, 0, 0, 0, 0, 0, 165, 0, 0, 0, 0, 0, 0, 0, 52, 212, 121, 65, 118, 12, 232, 203, 108, 112, 68, 190, 232, 131, 162, 118, 62, 47, 96, 229, 192, 245, 79, 165, 169, 70, 120, 5, 48, 197, 79, 194, 96, 2, 79, 121, 207, 26, 114, 131, 52, 46, 108, 200, 132, 237, 118, 44, 84, 11, 9, 27, 213, 88, 237, 188, 85, 161, 37, 125, 171, 233, 15, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (83432, 8, [255, 255, 255, 255, 255, 255, 255, 255]),
  (83440, 66, [26, 0, 0, 0, 0, 0, 0, 0, 0, 255, 5, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 208, 7, 0, 0, 0, 0, 0, 0, 123, 16, 164, 125, 113, 168, 94, 111, 11, 50, 161, 100, 177, 53, 201, 15, 88, 122, 17, 109, 28, 135, 185, 192, 163, 146, 44, 172, 165, 142, 29, 114])]

/-- The byte at offset `n` of the input region: in one of the segments (offset, length, bytes), or zero. -/
def look : List (Nat × Nat × List UInt8) → Nat → UInt8
  | [], _ => 0
  | (b, l, bs) :: r, n => if Nat.ble b n && Nat.blt n (b + l) then bs.getD (n - b) 0 else look r n

/-- The memory: the segments in the input region (from `0x400000000`), zero everywhere else. -/
def mem0 : Mem := fun a => if Nat.ble 0x400000000 a.toNat then look segments (a.toNat - 0x400000000) else 0

/-- Who signs: the farm's key and the funder's. -/
def sg (k : Key) : Prop := k = farmKey ∨ k = funderKey

instance (k : Key) : Decidable (sg k) := by unfold sg; infer_instance

/-- The machine: that memory, the stack where the loader puts it, the clock at slot 1000, and the token model of
`Sanity.lean` for those signers and that program id as the call handler. -/
noncomputable def s0 : SvmState := { mem := mem0, slot := 1000, cpiHandler := tokenModel sg pid }

/-- Where the eight accounts' entries are. -/
abbrev a0 : UInt64 := 0x400000008
abbrev a1 : UInt64 := 0x400002900
abbrev a2 : UInt64 := 0x400005160
abbrev a3 : UInt64 := 0x400007a68
abbrev a4 : UInt64 := 0x40000a370
abbrev a5 : UInt64 := 0x40000cc28
abbrev a6 : UInt64 := 0x40000f488
abbrev a7 : UInt64 := 0x400011ce8

instance (s : SvmState) (i : Nat) : Decidable (Full s i) := by unfold Full; infer_instance
instance (s : SvmState) (v a : AccountView) : Decidable (VaultOk s v a) := by unfold VaultOk; infer_instance

theorem cnt : count s0 = 8 := by decide +kernel
theorem full8 : ∀ i < 8, Full s0 i := by decide +kernel
theorem ent : entry s0 0 = a0 ∧ entry s0 1 = a1 ∧ entry s0 2 = a2 ∧ entry s0 3 = a3 ∧ entry s0 4 = a4 ∧
    entry s0 5 = a5 ∧ entry s0 6 = a6 ∧ entry s0 7 = a7 := by decide +kernel
theorem dptr : dataPtr s0 = 0x4000145f8 := by decide +kernel
theorem dlen : dataLen s0 = 26 := by decide +kernel

/-! ## The run -/

theorem transfer_run {sg : Key → Prop} {pid : Key} {tp src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8}
    {s : SvmState} (hH : s.cpiHandler = tokenModel sg pid)
    (hg : ((vOf (frameU tp src mint dst auth amt dec s)).1 == 0 ||
      ((4 : UInt64) != 0 && (vOf (frameU tp src mint dst auth amt dec s)).2.1 == 0) || (4 : UInt64) > 255) = false)
    (hA : AcceptsCall sg pid (stOf (frameU tp src mint dst auth amt dec s))
      (vOf (frameU tp src mint dst auth amt dec s)).1 (vOf (frameU tp src mint dst auth amt dec s)).2.1
      (vOf (frameU tp src mint dst auth amt dec s)).2.2
      (if (vOf (frameU tp src mint dst auth amt dec s)).2.2 == 0 then 0 else 1)) :
    tokenTransferChecked tp src mint dst auth amt dec s =
      .ok () (afterCall (stOf (frameU tp src mint dst auth amt dec s))
        (vOf (frameU tp src mint dst auth amt dec s)).1 (vOf (frameU tp src mint dst auth amt dec s)).2.1
        (vOf (frameU tp src mint dst auth amt dec s)).2.2
        (if (vOf (frameU tp src mint dst auth amt dec s)).2.2 == 0 then 0 else 1)) := by
  rw [transfer_split]
  simp only [bind_apply]
  rw [frameU_eq]
  simp only
  exact invoke_run (by rw [frameU_handler]; exact hH) hg hA

theorem transferSigned_run {sg : Key → Prop} {pid : Key} {tp src mint dst pda : AccountView} {amt : UInt64}
    {dec : UInt8} {tag : UInt32} {keySeed : Ptr} {bump : UInt8}
    {s : SvmState} (hH : s.cpiHandler = tokenModel sg pid)
    (hg : ((vOf (frameS tp src mint dst pda amt dec tag keySeed bump s)).1 == 0 ||
      ((4 : UInt64) != 0 && (vOf (frameS tp src mint dst pda amt dec tag keySeed bump s)).2.1 == 0) ||
      (4 : UInt64) > 255) = false)
    (hA : AcceptsCall sg pid (stOf (frameS tp src mint dst pda amt dec tag keySeed bump s))
      (vOf (frameS tp src mint dst pda amt dec tag keySeed bump s)).1
      (vOf (frameS tp src mint dst pda amt dec tag keySeed bump s)).2.1
      (vOf (frameS tp src mint dst pda amt dec tag keySeed bump s)).2.2
      (if (vOf (frameS tp src mint dst pda amt dec tag keySeed bump s)).2.2 == 0 then 0 else 1)) :
    tokenTransferCheckedSigned tp src mint dst pda amt dec tag keySeed bump s =
      .ok () (afterCall (stOf (frameS tp src mint dst pda amt dec tag keySeed bump s))
        (vOf (frameS tp src mint dst pda amt dec tag keySeed bump s)).1
        (vOf (frameS tp src mint dst pda amt dec tag keySeed bump s)).2.1
        (vOf (frameS tp src mint dst pda amt dec tag keySeed bump s)).2.2
        (if (vOf (frameS tp src mint dst pda amt dec tag keySeed bump s)).2.2 == 0 then 0 else 1)) := by
  rw [transferSigned_split]
  simp only [bind_apply]
  rw [frameS_eq]
  simp only
  exact invoke_run (by rw [frameS_handler]; exact hH) hg hA

theorem openState_handler (farm stakeVault rewardVault : AccountView) (bump : UInt8) (rate start endSlot : UInt64)
    (s : SvmState) : (openState farm stakeVault rewardVault bump rate start endSlot s).cpiHandler = s.cpiHandler := by
  have h : (stOf (clockSlot s)).cpiHandler = s.cpiHandler := by
    unfold clockSlot stackAlloc getClock loadU64 rawStackAlloc sysGetClock
    simp only [bind_apply]
    split <;> rename_i heq <;> split at heq <;> first | (cases heq; rfl) | cases heq
  exact h

/-- The state in which Open makes its first transfer. -/
noncomputable def sP : SvmState := openState a0 a7 a3 255 5 1000 2000 s0

theorem open_s0 : entrypoint Spec.inputStart s0 =
    (tokenTransferChecked a6 a2 a4 a3 a1 (5 * (2000 - 1000)) 6 >>= fun _ =>
      tokenTransferCheckedSigned a6 a3 a4 a2 a5 0 6 tagAuth (a0 + 8) 255) sP := by
  rw [entrypoint_open full8 dlen (by decide +kernel)]
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := ent
  rw [e0, e1, e2, e3, e4, e5, e6, e7, dptr, dlen]
  exact open_run (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨Or.inl (by decide +kernel), by decide +kernel⟩ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


/-- The frame of the first call: the funder's transfer of the budget into the reward vault. -/
noncomputable def f1 : SvmStep (Ptr × Ptr × Ptr) := frameU a6 a2 a4 a3 a1 (5 * (2000 - 1000)) 6 sP

/-- The state after the first call. -/
noncomputable def s2 : SvmState :=
  afterCall (stOf f1) (vOf f1).1 (vOf f1).2.1 (vOf f1).2.2 (if (vOf f1).2.2 == 0 then 0 else 1)

set_option maxHeartbeats 0 in
/-- The token model accepts the first call: each of its seventeen checks, evaluated by Lean's kernel on the frame. -/
theorem accepts1 : AcceptsCall sg pid (stOf f1) (vOf f1).1 (vOf f1).2.1 (vOf f1).2.2
    (if (vOf f1).2.2 == 0 then 0 else 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem call1 : tokenTransferChecked a6 a2 a4 a3 a1 (5 * (2000 - 1000)) 6 sP = .ok () s2 :=
  transfer_run (sg := sg) (pid := pid) (openState_handler _ _ _ _ _ _ _ _) (by decide +kernel)
    accepts1

/-- The frame of the second call: the authority's transfer of nothing, signed with the seeds
`["farm", farm key, bump]`. -/
noncomputable def f2 : SvmStep (Ptr × Ptr × Ptr) := frameS a6 a3 a4 a2 a5 0 6 tagAuth (a0 + 8) 255 s2

/-- The state the Open ends in. -/
noncomputable def s1 : SvmState :=
  afterCall (stOf f2) (vOf f2).1 (vOf f2).2.1 (vOf f2).2.2 (if (vOf f2).2.2 == 0 then 0 else 1)

set_option maxHeartbeats 0 in
/-- The token model accepts the second call; the last check is that the seeds passed derive the authority. -/
theorem accepts2 : AcceptsCall sg pid (stOf f2) (vOf f2).1 (vOf f2).2.1 (vOf f2).2.2
    (if (vOf f2).2.2 == 0 then 0 else 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem afterCall_handler (t : SvmState) (ix infos sp sl : UInt64) :
    (afterCall t ix infos sp sl).cpiHandler = t.cpiHandler := rfl

theorem s2_handler : s2.cpiHandler = tokenModel sg pid := by
  unfold s2
  rw [afterCall_handler]
  unfold f1
  rw [frameU_handler]
  exact openState_handler _ _ _ _ _ _ _ _

theorem call2 : tokenTransferCheckedSigned a6 a3 a4 a2 a5 0 6 tagAuth (a0 + 8) 255 s2 = .ok () s1 :=
  transferSigned_run (sg := sg) (pid := pid) s2_handler (by decide +kernel) accepts2

/-- **The Open succeeds**: the entrypoint, run on the machine, ends in `s1`. -/
theorem run : entrypoint Spec.inputStart s0 = .ok () s1 := by
  rw [open_s0]
  simp only [bind_apply]
  rw [call1]
  exact call2

/-! ## The machine is one the runtime could have set up -/

instance (a : UInt64) : Decidable (Spec.InRegion a) := by unfold Spec.InRegion; infer_instance
instance (s : SvmState) : Decidable (Spec.InputLaidOut s) := by unfold Spec.InputLaidOut; infer_instance

/-- The keys of the eight accounts, in the instruction's order. -/
def keyList : List Key :=
  [farmKey, funderKey, funderTokKey, rewardVaultKey, rewardMintKey, authKey, tokenProgramId, stakeVaultKey]

theorem keys : ∀ i < 8, keyAt s0 (entry s0 i) = keyList.getD i ByteArray.empty := by decide +kernel

theorem keys_distinct : ∀ i < 8, ∀ j < 8, keyList.getD i ByteArray.empty = keyList.getD j ByteArray.empty → i = j := by
  decide +kernel

/-- An address `createProgramAddress` gives is not a point of the curve. -/
theorem derived_off_curve {seeds : List ByteArray} {p k : ByteArray} (h : createProgramAddress seeds p = some k) :
    onCurve k = false := by
  unfold createProgramAddress at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
    · rename_i hc
      cases h
      simpa using hc

/-- The two signers' keys are points of the curve: no seeds derive them. -/
theorem signers_on_curve : onCurve farmKey = true ∧ onCurve funderKey = true := by decide +kernel

/-- The signers of the machine are exactly `sg`: the farm and the funder. -/
theorem signed_iff (k : Key) : sg k ↔ Signed s0 k := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by decide +kernel⟩
    · exact ⟨1, by decide +kernel⟩
  · rintro ⟨i, hf, hs, rfl⟩
    have hi : i < 8 := by have := hf.1; rw [cnt] at this; exact this
    have all : ∀ i < 8, s0.readU8 (entry s0 i + 1) ≠ 0 → sg (keyAt s0 (entry s0 i)) := by decide +kernel
    exact all i hi hs

/-- **The machine meets every assumption of `Machine`**, for the program id `pid`. -/
theorem machine : Machine s0 pid where
  laid := by decide +kernel
  stack := rfl
  program := by decide +kernel
  distinct := by
    intro i j hi hj h
    have hi' : i < 8 := by have := hi.1; rw [cnt] at this; exact this
    have hj' : j < 8 := by have := hj.1; rw [cnt] at this; exact this
    rw [keys i hi', keys j hj'] at h
    exact keys_distinct i hi' j hj' h
  token := model_spec sg pid
  token2022 := model_spec2022 sg pid
  signers := by
    have e : Signed s0 = sg := funext fun k => propext (signed_iff k).symm
    rw [e]
    exact model_signers sg pid
  keysHeld := by
    rintro k hk ⟨seeds, hd⟩
    have off := derived_off_curve hd
    rcases (signed_iff k).mpr hk with rfl | rfl
    · rw [signers_on_curve.1] at off; cases off
    · rw [signers_on_curve.2] at off; cases off

/-- **The authority is the address the seeds `["farm", farm key, bump]` derive with `pid`**, for the bump 255
passed in the instruction data. -/
theorem authority_derived : createProgramAddress [tagBytes tagAuth, farmKey, ⟨#[bump]⟩] pid = some authKey := by
  decide +kernel

/-! ## The chains -/

/-- An account given by its owner, its lamports and its data bytes. -/
def acct (owner : Key) (lamports : UInt64) (data : List UInt8) : Account :=
  { owner := owner, len := data.length.toUInt64, data := fun i => data.getD i.toNat 0, lamports := lamports }

/-- The chain before: the eight accounts as the machine shows them (the farm owned by the program, 152 zero
bytes), every other address an empty account of the system program. -/
def c0 : Chain := fun k =>
  if k = farmKey then acct pid 1948800 (List.replicate 152 0)
  else if k = funderKey then acct systemKey 1000000000 []
  else if k = funderTokKey then acct tokenProgramId 2039280 funderTok0
  else if k = rewardVaultKey then acct tokenProgramId 2039280 rewardVault0
  else if k = rewardMintKey then acct tokenProgramId 1461600 rewardMint0
  else if k = authKey then acct systemKey 0 []
  else if k = tokenProgramId then acct loaderKey 1141440 []
  else if k = stakeVaultKey then acct tokenProgramId 2039280 stakeVault0
  else acct systemKey 0 []

/-- The chain after: the farm's record written, the budget of 5000 moved from the funder's token account into the
reward vault, everything else as before. -/
def c1 : Chain := fun k =>
  if k = farmKey then acct pid 1948800 farm1
  else if k = funderTokKey then acct tokenProgramId 2039280 funderTok1
  else if k = rewardVaultKey then acct tokenProgramId 2039280 rewardVault1
  else c0 k

/-- The account `a` is what the machine `s` shows at the entry `e`: owner, lamports, length `n`, and the `n` data
bytes. Decidable, unlike `Account.Same`, which speaks of every 64-bit offset. -/
def Shows (a : Account) (s : SvmState) (e : UInt64) (n : Nat) : Prop :=
  a.owner = (view s e).owner ∧ a.len = (view s e).len ∧ a.len.toNat = n ∧ a.lamports = s.readU64 (e + 72) ∧
    ∀ i, i < n → a.data i.toUInt64 = (view s e).data i.toUInt64

instance (a : Account) (s : SvmState) (e : UInt64) (n : Nat) : Decidable (Shows a s e n) := by
  unfold Shows; infer_instance

theorem Shows.same {a : Account} {s : SvmState} {e : UInt64} {n : Nat} (h : Shows a s e n) : a.Same (view s e) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  refine ⟨h1, h2, fun i hi => ?_⟩
  have := h5 i.toNat (by rw [← h3]; exact UInt64.lt_iff_toNat_lt.mp hi)
  rw [show i.toNat.toUInt64 = i from UInt64.ofNat_toNat] at this
  exact this

/-- The data lengths of the eight accounts. -/
def lenOf (i : Nat) : Nat := [152, 0, 165, 165, 82, 0, 0, 165].getD i 0

/-- The machine shows `c0`. -/
theorem shows0 : ∀ i < 8, Shows (c0 (keyAt s0 (entry s0 i))) s0 (entry s0 i) (lenOf i) := by decide +kernel

/-- The state the run ends in shows `c1`, one account at a time (each is read through every store of the run). -/
def Ends (i : Nat) : Prop :=
  (s1.readU64 (entry s0 i + 80)).toNat ≤ 10485760 ∧ Shows (c1 (keyAt s0 (entry s0 i))) s1 (entry s0 i) (lenOf i)

noncomputable instance (i : Nat) : Decidable (Ends i) := by unfold Ends; infer_instance

set_option maxHeartbeats 0 in
theorem ends0 : Ends 0 := by decide +kernel
set_option maxHeartbeats 0 in
theorem ends1 : Ends 1 := by decide +kernel
set_option maxHeartbeats 0 in
theorem ends2 : Ends 2 := by decide +kernel
set_option maxHeartbeats 0 in
theorem ends3 : Ends 3 := by decide +kernel
set_option maxHeartbeats 0 in
theorem ends4 : Ends 4 := by decide +kernel
set_option maxHeartbeats 0 in
theorem ends5 : Ends 5 := by decide +kernel
set_option maxHeartbeats 0 in
theorem ends6 : Ends 6 := by decide +kernel
set_option maxHeartbeats 0 in
theorem ends7 : Ends 7 := by decide +kernel

theorem ends : ∀ i < 8, Ends i
  | 0, _ => ends0 | 1, _ => ends1 | 2, _ => ends2 | 3, _ => ends3
  | 4, _ => ends4 | 5, _ => ends5 | 6, _ => ends6 | 7, _ => ends7
  | n + 8, h => absurd h (by omega)

theorem full_lt {i : Nat} (h : Full s0 i) : i < 8 := by have := h.1; rw [cnt] at this; exact this

/-! ## The step -/

/-- **A step of the program exists**: the Open, signed by the farm's key and the funder's at slot 1000, takes the
chain `c0` to `c1`. -/
theorem step : Step (ofSource entrypoint) pid sg 1000 c0 c1 := by
  refine ⟨s0, s1, machine, signed_iff, rfl, fun i hi => (shows0 i (full_lt hi)).same, trivial, run, ⟨fun i hi => ?_, fun k hk => ?_⟩,
    fun i hi => ⟨(shows0 i (full_lt hi)).2.2.2.1, (ends i (full_lt hi)).2.2.2.2.1⟩⟩
  · exact ⟨(ends i (full_lt hi)).1, (ends i (full_lt hi)).2.same⟩
  · have n0 : k ≠ farmKey := fun e => hk 0 (full8 0 (by decide)) ((keys 0 (by decide)).trans e.symm)
    have n2 : k ≠ funderTokKey := fun e => hk 2 (full8 2 (by decide)) ((keys 2 (by decide)).trans e.symm)
    have n3 : k ≠ rewardVaultKey := fun e => hk 3 (full8 3 (by decide)) ((keys 3 (by decide)).trans e.symm)
    unfold c1
    rw [if_neg n0, if_neg n2, if_neg n3]

/-- On `c0` every account the program owns is all zero: it is a chain from which `Reach` starts. -/
theorem c0_init : ∀ k, (c0 k).owner = pid → (c0 k).Zero := by
  intro k h
  by_cases h0 : k = farmKey
  · have z : (acct pid 1948800 (List.replicate 152 0)).len.toNat = 152 ∧
        ∀ i, i < 152 → (acct pid 1948800 (List.replicate 152 0)).data i.toUInt64 = 0 := by decide +kernel
    have e : c0 k = acct pid 1948800 (List.replicate 152 0) := by unfold c0; rw [if_pos h0]
    rw [e]
    intro i hi
    have := z.2 i.toNat (by rw [← z.1]; exact UInt64.lt_iff_toNat_lt.mp hi)
    rw [show i.toNat.toUInt64 = i from UInt64.ofNat_toNat] at this
    exact this
  · exfalso
    revert h
    unfold c0
    rw [if_neg h0]
    repeat' split
    all_goals decide +kernel

/-- **`c1` can come about.** -/
theorem reach : Reach (ofSource entrypoint) pid c1 := .step (.init c0 c0_init) step

instance (c : Chain) (f : Key) : Decidable (IsFarm adapter pid c f) := by unfold IsFarm; infer_instance

/-- **`c1` holds a farm**, at the farm's key. -/
theorem farm : IsFarm adapter pid c1 farmKey := by decide +kernel

end LeanFarms.Witness

#print axioms LeanFarms.Witness.machine
#print axioms LeanFarms.Witness.authority_derived
#print axioms LeanFarms.Witness.run
#print axioms LeanFarms.Witness.step
#print axioms LeanFarms.Witness.reach
#print axioms LeanFarms.Witness.farm
