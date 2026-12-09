import LeanFarms.LiveSigned

/-!
# An Exit succeeds

`p4`: slot P4 of the standard for the farm's source. On any chain that can come about, with the reward state of
every farm and position replaced by anything, an Exit of a position signed by its owner, to a token account that can
receive the stake, succeeds and returns the whole stake, given a token program that does not refuse a transfer
meeting its checks.
-/

namespace LeanFarms

open LeanSVM Kit LeanSVM.CPI FarmSafety

/-! ## The program's steps, forwards -/

theorem require_run {cnd : Bool} {e : UInt64} {s : SvmState} (h : cnd = true) : SolanaM.require cnd e s = .ok () s := by
  rw [require_apply, h]; rfl

theorem requireKey_run {acc : AccountView} {k : Ptr} {e : UInt64} {s : SvmState} (h : Kit.key s (acc + 8) = Kit.key s k) :
    requireKey acc k e s = .ok () s := by rw [requireKey_eq, if_pos h]

theorem requireOwner_run {acc : AccountView} {k : Ptr} {e : UInt64} {s : SvmState}
    (h : Kit.key s (acc + 40) = Kit.key s k) : requireOwner acc k e s = .ok () s := by rw [requireOwner_eq, if_pos h]

theorem requireWritable_run {acc : AccountView} {e : UInt64} {s : SvmState} (h : s.readU8 (acc + 2) ≠ 0) :
    requireWritable acc e s = .ok () s := by rw [requireWritable_eq, if_pos h]

theorem requireSigner_run {acc : AccountView} {e : UInt64} {s : SvmState} (h : s.readU8 (acc + 1) ≠ 0) :
    requireSigner acc e s = .ok () s := by rw [requireSigner_eq, if_pos h]

theorem checkFarm_run {farm : AccountView} {progId : Ptr} {s : SvmState} (h : FarmOk s farm progId) :
    checkFarm farm progId s = .ok () s := by
  obtain ⟨hw, ho, hl, hm⟩ := h
  suffices H : ∀ r, checkFarm farm progId s = r → r = .ok () s from (H _ rfl)
  intro r h
  unfold checkFarm AccountView.dataLen AccountView.readDataU64 at h
  simp only [ABI.accDataLenOffset, ABI.accDataOffset, UInt64.reduceAdd] at h
  replace h := bind_run (requireWritable_run hw) h
  replace h := bind_run (requireOwner_run ho) h
  run1 h
  replace h := bind_run (require_run (by rw [hl]; rfl)) h
  run1 h
  rw [require_run (by rw [hm]; rfl)] at h
  exact h.symm

theorem checkTokenAccount_run {acc : AccountView} {s : SvmState} (h : 165 ≤ s.readU64 (acc + 80)) :
    checkTokenAccount acc s = .ok () s := by
  suffices H : ∀ r, checkTokenAccount acc s = r → r = .ok () s from (H _ rfl)
  intro r hr
  unfold checkTokenAccount AccountView.dataLen at hr
  simp only [ABI.accDataLenOffset] at hr
  run1 hr
  rw [require_run (by simpa using h)] at hr
  exact hr.symm

theorem tokenKind_run_spl {p : Ptr} {s : SvmState} (h : Kit.key s p = tokenProgramKey) : tokenKind p s = .ok 1 s := by
  unfold Kit.key tokenProgramKey at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold tokenKind loadU64
  simp only [bind_apply, rawLoadU64_apply, UInt64.add_zero, h0, h1, h2, h3]
  rfl

theorem tokenKind_run_2022 {p : Ptr} {s : SvmState} (h : Kit.key s p = token2022Key) : tokenKind p s = .ok 2 s := by
  unfold Kit.key token2022Key at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold tokenKind loadU64
  simp only [bind_apply, rawLoadU64_apply, UInt64.add_zero, h0, h1, h2, h3]
  rfl

/-- The scan of a mint's extensions, forwards: on a list the standard allows it succeeds. -/
theorem mintExts_run {d : Ptr} {len : UInt64} {s : SvmState} :
    ∀ (n : Nat) (off fuel : UInt64), fuel.toNat = n → extsAllowed (fun i => s.mem (d + i)) len n off = true →
      mintExts d len off fuel s = .ok () s := by
  intro n
  induction n with
  | zero => intro off fuel _ h; cases h
  | succ n ih =>
    intro off fuel hf h
    have hne : fuel ≠ 0 := fun e => by rw [e] at hf; cases hf
    have hf' : (fuel - 1).toNat = n := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show (1 : UInt64).toNat ≤ _; simp; omega))]
      simp; omega
    unfold extsAllowed at h
    rw [mintExts]
    simp only [hne, dite_false]
    by_cases hlt : len < off + 4
    · simp only [hlt, ite_true]; rfl
    · simp only [hlt, ite_false, u16At_view] at h ⊢
      have l16 : ∀ p : Ptr, rawLoadU16 p s = .ok (s.readU16 p) s := fun _ => rfl
      unfold loadU16
      simp only [bind_apply, l16]
      by_cases ht : s.readU16 (d + off) = 0
      · simp only [ht, beq_self_eq_true, ite_true]; rfl
      · simp only [ht, ite_false, Bool.and_eq_true] at h
        have hb : (s.readU16 (d + off) == 0) = false := by simpa using ht
        simp only [hb, Bool.false_eq_true, ite_false]
        unfold extAllowed at h
        simp only [bind_apply, require_apply, h.1, ite_true, l16]
        exact ih _ _ hf' h.2

theorem checkToken_run {tp mint : AccountView} {s : SvmState} (h : TokOk s tp mint) : checkToken tp mint s = .ok () s := by
  suffices H : ∀ r, checkToken tp mint s = r → r = .ok () s from (H _ rfl)
  intro r hr
  unfold checkToken AccountView.keyPtr AccountView.dataLen AccountView.dataPtr at hr
  simp only [ABI.accKeyOffset, ABI.accDataLenOffset, ABI.accDataOffset] at hr
  obtain ⟨hk, hall⟩ := h
  obtain ⟨k, hk1, hk2⟩ : ∃ k, tokenKind (tp + 8) s = .ok k s ∧ (k != 0) = true :=
    hk.elim (fun e => ⟨1, tokenKind_run_spl e, rfl⟩) (fun e => ⟨2, tokenKind_run_2022 e, rfl⟩)
  replace hr := bind_run hk1 hr
  replace hr := bind_run (require_run hk2) hr
  run1 hr
  rw [mintExts_run 8 166 8 rfl hall] at hr
  exact hr.symm

theorem checkPos_run {pos farm user : AccountView} {progId : Ptr} {s : SvmState} (h : PosOk s pos farm user progId) :
    checkPos pos farm user progId s = .ok () s := by
  obtain ⟨⟨hw, ho, hl⟩, hm, hf, hown, hsig⟩ := h
  suffices H : ∀ r, checkPos pos farm user progId s = r → r = .ok () s from (H _ rfl)
  intro r h
  unfold checkPos checkPosAccount AccountView.readDataU64 AccountView.dataPtr AccountView.dataLen at h
  simp only [ABI.accDataOffset, ABI.accDataLenOffset, UInt64.reduceAdd, UInt64.add_assoc, bind_assoc', pFarm, pOwner] at h
  replace h := bind_run (requireWritable_run hw) h
  replace h := bind_run (requireOwner_run ho) h
  run1 h
  replace h := bind_run (require_run (by rw [hl]; rfl)) h
  run1 h
  replace h := bind_run (require_run (by rw [hm]; rfl)) h
  replace h := bind_run (requireKey_run hf) h
  replace h := bind_run (requireKey_run hown) h
  rw [requireSigner_run hsig] at h
  exact h.symm

theorem checkedSub64_run {a b e : UInt64} {s : SvmState} (h : b.toNat ≤ a.toNat) :
    checkedSub64 a b e s = .ok (a - b) s := by rw [checkedSub64_eq, if_pos h]

/-- Exit, forwards: when its checks hold it stores the new total and the emptied amount and makes the signed
transfer. -/
theorem exit_run {farm pos user userTok vault mint auth tokProg : AccountView} {progId : Ptr} {s : SvmState}
    (hf : FarmOk s farm progId) (hv : Kit.key s (vault + 8) = Kit.key s (farm + 104))
    (ht : 165 ≤ s.readU64 (userTok + 80)) (hk : TokOk s tokProg mint) (hp : PosOk s pos farm user progId)
    (hle : (s.readU64 (pos + 160)).toNat ≤ (s.readU64 (farm + 224)).toNat) :
    exit farm pos user userTok vault mint auth tokProg progId s =
      tokenTransferCheckedSigned tokProg vault mint userTok auth (s.readU64 (pos + 160)) (s.readU8 (mint + 132)) tagAuth
        (farm + 8) (s.readU8 (farm + 96))
        ((s.writeU64 (farm + 224) (s.readU64 (farm + 224) - s.readU64 (pos + 160))).writeU64 (pos + 160) 0) := by
  suffices H : ∀ r, exit farm pos user userTok vault mint auth tokProg progId s = r → r = _ from (H _ rfl)
  intro r h
  unfold exit loadU64 loadU8 storeU64 AccountView.readDataU8 AccountView.dataPtr AccountView.keyPtr at h
  simp only [ABI.accDataOffset, ABI.accKeyOffset, fStakeVault, fBump, fTotal, pAmount, UInt64.reduceAdd,
    UInt64.add_assoc] at h
  replace h := bind_run (checkFarm_run hf) h
  replace h := bind_run (requireKey_run hv) h
  replace h := bind_run (checkTokenAccount_run ht) h
  replace h := bind_run (checkToken_run hk) h
  replace h := bind_run (checkPos_run hp) h
  run1 h
  run1 h
  run1 h
  run1 h
  replace h := bind_run (checkedSub64_run hle) h
  run1 h
  run1 h
  exact h.symm

/-- The parse, forwards: on an input whose first eight entries are accounts in full, `parseStrict8` succeeds
(with what `parse8_entries` says). -/
theorem parse8_run {s : SvmState} (hF : ∀ i < 8, Full s i) :
    Input.parseStrict8 Spec.inputStart Err.invalidAccountData s =
      .ok (entry s 0, entry s 1, entry s 2, entry s 3, entry s 4, entry s 5, entry s 6, entry s 7,
        ⟨dataPtr s, dataLen s⟩, dataPtr s + dataLen s) s := by
  have h8 : 8 ≤ count s := (hF 7 (by decide)).1
  have hn : (decide (s.readU64 Spec.inputStart ≥ 8)) = true := by
    simp only [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]; exact h8
  have nd : ∀ i < 8, AccountView.requireNonDup (entry s i) Err.invalidAccountData s = .ok () s := fun i hi =>
    (AccountView.requireNonDup_ok_iff _ _ _ _).mpr ⟨(hF i hi).2, rfl⟩
  have ex : ∃ x, Input.parseStrict8 Spec.inputStart Err.invalidAccountData s = .ok x s := by
    suffices H : ∀ r, Input.parseStrict8 Spec.inputStart Err.invalidAccountData s = r → ∃ x, r = .ok x s from H _ rfl
    intro r h
    unfold Input.parseStrict8 Input.parse8 Input.numAccounts Input.firstAccount at h
    simp only [bind_assoc'] at h
    run1 h
    replace h := bind_run (require_run hn) h
    replace h := bind_run (Spec.nextCursor_eq _ _) h
    replace h := bind_run (Spec.nextCursor_eq _ _) h
    replace h := bind_run (Spec.nextCursor_eq _ _) h
    replace h := bind_run (Spec.nextCursor_eq _ _) h
    replace h := bind_run (Spec.nextCursor_eq _ _) h
    replace h := bind_run (Spec.nextCursor_eq _ _) h
    replace h := bind_run (Spec.nextCursor_eq _ _) h
    replace h := bind_run (Spec.nextCursor_eq _ _) h
    replace h := bind_run (Spec.skipAccounts_eq' _ _ _) h
    run1 h
    run1 h
    replace h := bind_run (nd 0 (by decide)) h
    replace h := bind_run (nd 1 (by decide)) h
    replace h := bind_run (nd 2 (by decide)) h
    replace h := bind_run (nd 3 (by decide)) h
    replace h := bind_run (nd 4 (by decide)) h
    replace h := bind_run (nd 5 (by decide)) h
    replace h := bind_run (nd 6 (by decide)) h
    replace h := bind_run (nd 7 (by decide)) h
    exact ⟨_, h.symm⟩
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, ix, pid⟩, hx⟩ := ex
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, rfl⟩ := parse8_entries hx
  have : ix = ⟨dataPtr s, dataLen s⟩ := by cases ix; simp only at h1 h2; rw [h1, h2]
  rw [hx, this]

/-- The entrypoint on an Exit: instruction data `[3]`. -/
theorem entrypoint_exit {s : SvmState} (hF : ∀ i < 8, Full s i) (hlen : dataLen s = 1)
    (hop : s.mem (dataPtr s) = 3) :
    entrypoint Spec.inputStart s =
      exit (entry s 0) (entry s 1) (entry s 2) (entry s 3) (entry s 4) (entry s 5) (entry s 6) (entry s 7)
        (dataPtr s + dataLen s) s := by
  suffices H : ∀ r, entrypoint Spec.inputStart s = r → r = _ from (H _ rfl)
  intro r h
  unfold entrypoint loadU8 at h
  replace h := bind_run (parse8_run hF) h
  simp only at h
  replace h := bind_run (require_run (by rw [hlen]; rfl)) h
  run1 h
  have e : s.readU8 (dataPtr s + 0) = 3 := by rw [UInt64.add_zero]; exact hop
  rw [e] at h
  simp only [show ((3 : UInt8) == 0) = false from rfl, show ((3 : UInt8) == 1) = false from rfl,
    show ((3 : UInt8) == 2) = false from rfl, show ((3 : UInt8) == 3) = true from rfl, Bool.false_eq_true,
    ite_false, ite_true] at h
  replace h := bind_run (require_run (by rw [hlen]; rfl)) h
  exact h.symm

/-- The signed transfer goes through, told of the state `s` the instruction began in: the call is made in a state
`t` that differs from `s` only by records stored in between (`ws`), which lie apart from the accounts it names. -/
theorem transferSigned_runs_frame {tp source mint dest pda : AccountView} {amt : UInt64} {dec : UInt8} {tag : UInt32}
    {keySeed : Ptr} {bump : UInt8} {s t : SvmState} {ws : List (UInt64 × Nat)} {signed : Key → Prop} {pid : Key}
    (hL : TransferCheckedLive s.cpiHandler signed pid)
    (hh : t.cpiHandler = s.cpiHandler) (hst : t.stackSp = s.stackSp) (hf : Frame s t s.stackSp ws)
    (hsp : 448 < s.stackSp.toNat) (hlow : s.stackSp.toNat ≤ 0x400000000)
    (hin : 0x400000000 ≤ source.toNat ∧ 0x400000000 ≤ mint.toNat ∧ 0x400000000 ≤ dest.toNat ∧ 0x400000000 ≤ pda.toNat)
    (hla : (s.readU64 (pda + 80)).toNat ≤ 10485760)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hpda : AboveStack s.stackSp pda) (hks : AboveStack s.stackSp keySeed)
    (ctp : Clear tp ws) (csrc : Clear source ws) (cmint : Clear mint ws) (cdst : Clear dest ws) (cpda : Clear pda ws)
    (cks : ∀ w ∈ ws, keySeed.toNat + 32 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ keySeed.toNat)
    (dsrc : ∀ w ∈ ws, source.toNat + 264 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ source.toNat)
    (ddst : ∀ w ∈ ws, dest.toNat + 264 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ dest.toNat)
    (cdata : ∀ w ∈ ws, mint.toNat + 88 + (s.readU64 (mint + 80)).toNat ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ mint.toNat)
    {prog : Key} (hpg : IsTokenProgram prog) (hprog : bytesAt s.mem (tp + 8) 32 = prog)
    (srcTok : bytesAt s.mem (source + 40) 32 = prog ∧
      Plain (prog = token2022ProgramId) (fun j => s.mem (source + 88 + j)) (s.readU64 (source + 80)) ∧
      s.mem (source + 196) = 1 ∧ s.readU32 (source + 197) = 0)
    (dstTok : bytesAt s.mem (dest + 40) 32 = prog ∧
      Plain (prog = token2022ProgramId) (fun j => s.mem (dest + 88 + j)) (s.readU64 (dest + 80)) ∧
      s.mem (dest + 196) = 1 ∧ s.readU32 (dest + 197) = 0)
    (hml : (s.readU64 (mint + 80)).toNat ≤ 10485760)
    (mintOk : bytesAt s.mem (mint + 40) 32 = prog ∧ s.mem (mint + 133) = 1 ∧
      ((prog = tokenProgramId ∧ s.readU64 (mint + 80) = 82) ∨
       (prog = token2022ProgramId ∧ MintLayout2022 (fun j => s.mem (mint + 88 + j)) (s.readU64 (mint + 80)) ∧
         Mint2022Ok (fun j => s.mem (mint + 88 + j)) (s.readU64 (mint + 80)))))
    (hsm : bytesAt s.mem (source + 88) 32 = bytesAt s.mem (mint + 8) 32)
    (hdm : bytesAt s.mem (dest + 88) 32 = bytesAt s.mem (mint + 8) 32)
    (hdec : s.mem (mint + 132) = dec)
    (hown : bytesAt s.mem (source + 120) 32 = bytesAt s.mem (pda + 8) 32)
    (hne : bytesAt s.mem (source + 8) 32 ≠ bytesAt s.mem (dest + 8) 32)
    (hwS : s.mem (source + 2) ≠ 0) (hwD : s.mem (dest + 2) ≠ 0)
    (hamt : amt.toNat ≤ (s.readU64 (source + 152)).toNat)
    (hov : (s.readU64 (dest + 152)).toNat + amt.toNat < 2 ^ 64)
    (hderive : createProgramAddress [tagBytes tag, bytesAt s.mem keySeed 32, ⟨#[bump]⟩] pid =
      some (bytesAt s.mem (pda + 8) 32)) :
    ∃ s', tokenTransferCheckedSigned tp source mint dest pda amt dec tag keySeed bump t = .ok () s' := by
  have B : ∀ (a : UInt64), AboveStack s.stackSp a → Clear a ws → ∀ (c : UInt64) (n : Nat), c.toNat + n ≤ 256 →
      bytesAt t.mem (a + c) n = bytesAt s.mem (a + c) n := fun a ha ca c n hc => by
    obtain ⟨h1, h2⟩ := ha
    have e : (a + c).toNat = a.toNat + c.toNat := by rw [UInt64.toNat_add]; omega
    exact hf.bytesAt (by omega) (by omega) (ca.sub (by omega) (by omega))
  have W : ∀ (a : UInt64), AboveStack s.stackSp a → Clear a ws → ∀ (c : UInt64), c.toNat + 8 ≤ 256 →
      t.readU64 (a + c) = s.readU64 (a + c) := fun a ha ca c hc => by
    obtain ⟨h1, h2⟩ := ha
    have e : (a + c).toNat = a.toNat + c.toNat := by rw [UInt64.toNat_add]; omega
    exact hf.read64 (by omega) (by omega) (ca.sub (by omega) (by omega))
  have M : ∀ (a : UInt64), AboveStack s.stackSp a → Clear a ws → ∀ (c : UInt64), c.toNat + 1 ≤ 256 →
      t.mem (a + c) = s.mem (a + c) := fun a ha ca c hc => by
    obtain ⟨h1, h2⟩ := ha
    have e : (a + c).toNat = a.toNat + c.toNat := by rw [UInt64.toNat_add]; omega
    exact hf.mem (by omega) (ca.sub (by omega) (by omega))
  have R32 : ∀ (a : UInt64), AboveStack s.stackSp a → Clear a ws → ∀ (c : UInt64), c.toNat + 4 ≤ 256 →
      t.readU32 (a + c) = s.readU32 (a + c) := fun a ha ca c hc =>
    readU32_eq_of_mem (bytesAt_eq_iff.mp (B a ha ca c 4 hc))
  have K : ∀ (a : UInt64), AboveStack s.stackSp a → Clear a ws → ∀ (c : UInt64), c.toNat + 32 ≤ 256 →
      Kit.key t (a + c) = Kit.key s (a + c) := fun a ha ca c hc => key_eq_iff.mpr (B a ha ca c 32 hc)
  have ek : bytesAt t.mem keySeed 32 = bytesAt s.mem keySeed 32 :=
    hf.bytesAt hks.1 (by have := hks.2; omega) cks
  -- the first 170 bytes of a token account's data, and a mint's whole data, are as in `s`
  have D : ∀ (a : UInt64), AboveStack s.stackSp a →
      (∀ w ∈ ws, a.toNat + 264 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ a.toNat) → ∀ j : UInt64, j.toNat < 170 →
      s.mem (a + 88 + j) = t.mem (a + 88 + j) := fun a ha da j hj => by
    obtain ⟨h1, h2⟩ := ha
    have e : (a + 88 + j).toNat = a.toNat + 88 + j.toNat := by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
    exact (hf _ (by omega) (fun w hw => by have := da w hw; omega)).symm
  have cg : ∀ j : UInt64, j < s.readU64 (mint + 80) → s.mem (mint + 88 + j) = t.mem (mint + 88 + j) := fun j hj => by
    obtain ⟨h1, h2⟩ := hmint
    have hj' := UInt64.lt_iff_toNat_lt.mp hj
    have e : (mint + 88 + j).toNat = mint.toNat + 88 + j.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
    exact (hf _ (by omega) (fun w hw => by have := cdata w hw; omega)).symm
  refine transferSigned_runs (hh ▸ hL) (by rw [hst]; exact hsp) (by rw [hst]; exact hlow) hin
    (by rw [W pda hpda cpda 80 (by decide)]; exact hla) (hst ▸ htp) (hst ▸ hsrc) (hst ▸ hmint) (hst ▸ hdst)
    (hst ▸ hpda) (hst ▸ hks) hpg ((B tp htp ctp 8 32 (by decide)).trans hprog) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [B source hsrc csrc 40 32 (by decide), W source hsrc csrc 80 (by decide), M source hsrc csrc 196 (by decide),
      R32 source hsrc csrc 197 (by decide)]
    exact ⟨srcTok.1, Plain.congr (fun j hj => D source hsrc dsrc j (by
      have := UInt64.lt_iff_toNat_lt.mp hj; have := Plain.le srcTok.2.1; omega)) srcTok.2.1, srcTok.2.2⟩
  · rw [B dest hdst cdst 40 32 (by decide), W dest hdst cdst 80 (by decide), M dest hdst cdst 196 (by decide),
      R32 dest hdst cdst 197 (by decide)]
    exact ⟨dstTok.1, Plain.congr (fun j hj => D dest hdst ddst j (by
      have := UInt64.lt_iff_toNat_lt.mp hj; have := Plain.le dstTok.2.1; omega)) dstTok.2.1, dstTok.2.2⟩
  · rw [W mint hmint cmint 80 (by decide)]; exact hml
  · rw [B mint hmint cmint 40 32 (by decide), W mint hmint cmint 80 (by decide), M mint hmint cmint 133 (by decide)]
    exact ⟨mintOk.1, mintOk.2.1, mintOk.2.2.elim Or.inl
      (fun h2 => Or.inr ⟨h2.1, MintLayout2022.congr cg h2.2.1, Mint2022Ok.congr cg h2.2.2⟩)⟩
  · rw [B source hsrc csrc 88 32 (by decide), B mint hmint cmint 8 32 (by decide)]; exact hsm
  · rw [B dest hdst cdst 88 32 (by decide), B mint hmint cmint 8 32 (by decide)]; exact hdm
  · rw [M mint hmint cmint 132 (by decide)]; exact hdec
  · rw [B source hsrc csrc 120 32 (by decide), B pda hpda cpda 8 32 (by decide)]; exact hown
  · rw [B source hsrc csrc 8 32 (by decide), B dest hdst cdst 8 32 (by decide)]; exact hne
  · rw [M source hsrc csrc 2 (by decide)]; exact hwS
  · rw [M dest hdst cdst 2 (by decide)]; exact hwD
  · rw [W source hsrc csrc 152 (by decide)]; exact hamt
  · rw [W dest hdst cdst 152 (by decide)]; exact hov
  · rw [ek, B pda hpda cpda 8 32 (by decide)]; exact hderive

/-! ## P4 -/

theorem sameExcept_of_except {a b : Account} {rs : List (UInt64 × UInt64)} (h : Except a b rs) :
    SameExcept a b (rs.map fun r => (r.1.toNat, r.2.toNat)) :=
  ⟨h.1, h.2.1, fun i hi hr => h.2.2 i hi fun r hr' => hr (r.1.toNat, r.2.toNat) (List.mem_map.mpr ⟨r, hr', rfl⟩)⟩

set_option maxHeartbeats 32000000 in
/-- **P4, exit.** -/
theorem p4 : P4 (ofSource entrypoint) adapter := by
  intro pid c hr c₂ hsame s p d hm _ hload hlive hcall
  have hi := inv_reach hr
  have hF : ∀ i < 8, Full s i := hcall.full
  have F0 := hF 0 (by decide); have F1 := hF 1 (by decide); have F2 := hF 2 (by decide)
  have F3 := hF 3 (by decide); have F4 := hF 4 (by decide); have F5 := hF 5 (by decide)
  have F6 := hF 6 (by decide); have F7 := hF 7 (by decide)
  -- the accounts of the call, by their place in the input
  obtain ⟨hp, hpos⟩ := hcall.pos
  have hp' : keyAt s (entry s 1) = p := hp
  subst hp'
  have hd' : keyAt s (entry s 3) = d := hcall.dest
  subst hd'
  obtain ⟨hP2, hFf2⟩ := isPos_iff.mp hpos
  have ef : (c₂ (keyAt s (entry s 1))).key 8 = keyAt s (entry s 0) := hcall.farm.symm
  rw [ef] at hFf2
  have ev : (c₂ (keyAt s (entry s 0))).key 16 = keyAt s (entry s 4) := by
    have : keyAt s (entry s 4) = (c₂ ((c₂ (keyAt s (entry s 1))).key 8)).key 16 := hcall.vault
    rw [ef] at this; exact this.symm
  have eown : (c₂ (keyAt s (entry s 1))).key 40 = keyAt s (entry s 2) := hcall.owner.1.symm
  have hsig : s.readU8 (entry s 2 + 1) ≠ 0 := hcall.owner.2
  have emint : tokenMint (c₂ (keyAt s (entry s 4))) = keyAt s (entry s 5) := by
    have : keyAt s (entry s 5) = tokenMint (c₂ ((c₂ ((c₂ (keyAt s (entry s 1))).key 8)).key 16)) := hcall.mint
    rw [ef, ev] at this; exact this.symm
  have eauth : tokenOwner (c₂ (keyAt s (entry s 4))) = keyAt s (entry s 6) := by
    have : keyAt s (entry s 6) = tokenOwner (c₂ ((c₂ ((c₂ (keyAt s (entry s 1))).key 8)).key 16)) := hcall.auth
    rw [ef, ev] at this; exact this.symm
  obtain ⟨wF, wP, wV, wD⟩ : s.readU8 (entry s 0 + 2) ≠ 0 ∧ s.readU8 (entry s 1 + 2) ≠ 0 ∧
      s.readU8 (entry s 4 + 2) ≠ 0 ∧ s.readU8 (entry s 3 + 2) ≠ 0 := hcall.writable
  have eSV : stakeVault adapter c₂ (farmOf adapter c₂ (keyAt s (entry s 1))) = keyAt s (entry s 4) := by
    show (c₂ ((c₂ (keyAt s (entry s 1))).key 8)).key 16 = _; rw [ef, ev]
  have etok : keyAt s (entry s 7) = (c₂ (keyAt s (entry s 4))).owner := by
    have := hcall.token; rw [eSV] at this; exact this
  obtain ⟨dOwn, dPlain, dSt, dNat, dMint, dOv⟩ : (c₂ (keyAt s (entry s 3))).owner = (c₂ (keyAt s (entry s 4))).owner ∧
      Plain ((c₂ (keyAt s (entry s 3))).owner = token2022ProgramId) (c₂ (keyAt s (entry s 3))).data
        (c₂ (keyAt s (entry s 3))).len ∧
      (c₂ (keyAt s (entry s 3))).u8 108 = 1 ∧ (c₂ (keyAt s (entry s 3))).u32 109 = 0 ∧
      tokenMint (c₂ (keyAt s (entry s 3))) = tokenMint (c₂ (keyAt s (entry s 4))) ∧
      tokenAmount (c₂ (keyAt s (entry s 3))) + qAmt (c₂ (keyAt s (entry s 1))) < 2 ^ 64 := by
    have := hcall.destToken; rw [eSV] at this; exact this
  obtain ⟨vPlain, vSt, vNat⟩ : Plain ((c₂ (keyAt s (entry s 4))).owner = token2022ProgramId)
        (c₂ (keyAt s (entry s 4))).data (c₂ (keyAt s (entry s 4))).len ∧
      (c₂ (keyAt s (entry s 4))).u8 108 = 1 ∧ (c₂ (keyAt s (entry s 4))).u32 109 = 0 := by
    have := hcall.vaultLive; rw [eSV] at this; exact this
  obtain ⟨mOwn, mInit, mCase⟩ : (c₂ (keyAt s (entry s 5))).owner = (c₂ (keyAt s (entry s 4))).owner ∧
      (c₂ (keyAt s (entry s 5))).u8 45 = 1 ∧
      (((c₂ (keyAt s (entry s 4))).owner = tokenProgramId ∧ (c₂ (keyAt s (entry s 5))).len = 82) ∨
       ((c₂ (keyAt s (entry s 4))).owner = token2022ProgramId ∧
        MintLayout2022 (c₂ (keyAt s (entry s 5))).data (c₂ (keyAt s (entry s 5))).len ∧
        Mint2022Ok (c₂ (keyAt s (entry s 5))).data (c₂ (keyAt s (entry s 5))).len)) := by
    have := hcall.mintLive; rw [eSV, emint] at this; exact this
  -- the records as they were before the reward state was replaced
  have lp2 : (c₂ (keyAt s (entry s 1))).len = 104 := hP2.2.1
  have lf2 : (c₂ (keyAt s (entry s 0))).len = 152 := hFf2.2.1
  obtain ⟨hPc, Ep⟩ : PosAcc pid (c (keyAt s (entry s 1))) ∧
      SameExcept (c₂ (keyAt s (entry s 1))) (c (keyAt s (entry s 1))) [(80, 24)] := by
    obtain ⟨hfa, hpt, hno⟩ := hsame (keyAt s (entry s 1))
    by_cases hpc : PosAcc pid (c (keyAt s (entry s 1)))
    · exact ⟨hpc, sameExcept_of_except (hpt hpc)⟩
    · by_cases hfc : FarmAcc pid (c (keyAt s (entry s 1)))
      · have := (hfa hfc).2.1; rw [lp2, hfc.2.1] at this; exact absurd this (by decide)
      · have := hno hfc hpc; rw [this] at hP2; exact absurd hP2 hpc
  obtain ⟨hFc, Ef⟩ : FarmAcc pid (c (keyAt s (entry s 0))) ∧
      SameExcept (c₂ (keyAt s (entry s 0))) (c (keyAt s (entry s 0))) [(48, 88), (144, 8)] := by
    obtain ⟨hfa, hpt, hno⟩ := hsame (keyAt s (entry s 0))
    by_cases hfc : FarmAcc pid (c (keyAt s (entry s 0)))
    · exact ⟨hfc, sameExcept_of_except (hfa hfc)⟩
    · by_cases hpc : PosAcc pid (c (keyAt s (entry s 0)))
      · have := (hpt hpc).2.1; rw [lf2, hpc.2.1] at this; exact absurd this (by decide)
      · have := hno hfc hpc; rw [this] at hFf2; exact absurd hFf2 hfc
  have k8 : (c (keyAt s (entry s 1))).key 8 = keyAt s (entry s 0) := (Ep.fkey lp2 8).symm.trans ef
  have eAmt : qAmt (c₂ (keyAt s (entry s 1))) = qAmt (c (keyAt s (entry s 1))) := by unfold qAmt; rw [Ep.f64 lp2 72]
  have eTot : aTotal (c₂ (keyAt s (entry s 0))) = aTotal (c (keyAt s (entry s 0))) := by
    unfold aTotal; rw [Ef.f64 lf2 136]
  have eBump : (c₂ (keyAt s (entry s 0))).u8 8 = (c (keyAt s (entry s 0))).u8 8 := Ef.f8 lf2 8
  have k16 : (c (keyAt s (entry s 0))).key 16 = keyAt s (entry s 4) := (Ef.fkey lf2 16).symm.trans ev
  have If := hi.farm _ hFc
  have vHeld : Sealed pid (c (keyAt s (entry s 4))) := k16 ▸ If.svHeld
  have eV : c₂ (keyAt s (entry s 4)) = c (keyAt s (entry s 4)) := by
    obtain ⟨-, -, hno⟩ := hsame (keyAt s (entry s 4))
    exact hno (fun hf => by have h1 := vHeld.1.le; rw [hf.2.1] at h1; exact absurd h1 (by decide))
      (fun hp => by have h1 := vHeld.1.le; rw [hp.2.1] at h1; exact absurd h1 (by decide))
  have pOf : PosOf pid c (keyAt s (entry s 0)) (keyAt s (entry s 1)) := ⟨hPc, k8⟩
  have hStk : qAmt (c (keyAt s (entry s 1))) ≤ aTotal (c (keyAt s (entry s 0))) := by
    have := If.staked [keyAt s (entry s 1)] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) (fun q hq => by
      rw [List.mem_singleton.mp hq]; exact pOf)
    simpa using this
  have hBal : qAmt (c (keyAt s (entry s 1))) ≤ tokenAmount (c (keyAt s (entry s 4))) := by
    have := hi.vault (keyAt s (entry s 4)) [keyAt s (entry s 1)] [] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
      List.nodup_nil (fun q hq => by rw [List.mem_singleton.mp hq, k8]; exact ⟨hPc, k16⟩)
      (fun _ hq => (List.not_mem_nil hq).elim)
    simpa using this
  obtain ⟨A, hA, o1, -⟩ := If.auth
  rw [k16] at o1
  -- the machine
  have hl := hm.laid
  obtain ⟨lsp, l0, l01, l12, l23, l34, l45, l56, l67, lhi, -, -, -, -⟩ := layout_of_machine hm hF
  have lf : (s.readU64 (entry s 0 + 80)).toNat = 152 := by rw [← ld_len hload F0, lf2]; rfl
  have lp : (s.readU64 (entry s 1 + 80)).toNat = 104 := by rw [← ld_len hload F1, lp2]; rfl
  have lv : 165 ≤ (s.readU64 (entry s 4 + 80)).toNat := by rw [← ld_len hload F4]; exact (Plain.le vPlain).1
  have ld : 165 ≤ (s.readU64 (entry s 3 + 80)).toNat := by rw [← ld_len hload F3]; exact (Plain.le dPlain).1
  have lm : 82 ≤ (s.readU64 (entry s 5 + 80)).toNat := by
    rw [← ld_len hload F5]
    rcases mCase with ⟨-, e⟩ | ⟨-, e | ⟨e, -⟩, -⟩
    · rw [e]; decide
    · rw [e]; decide
    · exact Nat.le_trans (by decide) (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp e))
  -- the token program of the call, and the mint as the program's check sees it
  have hpg : IsTokenProgram (c₂ (keyAt s (entry s 4))).owner := eV ▸ vHeld.1.1
  have idne : tokenProgramId ≠ token2022ProgramId := by decide
  have mData : ∀ i : UInt64, i < (c₂ (keyAt s (entry s 5))).len →
      (c₂ (keyAt s (entry s 5))).data i = s.mem (entry s 5 + 88 + i) := fun i hi => (hload 5 F5).2.2 i hi
  have hTokOk : TokOk s (entry s 7) (entry s 5) := by
    refine ⟨hpg.elim (fun e => Or.inl (tokenProgram_key_iff.mpr (etok.trans e)))
      (fun e => Or.inr (token2022_key_iff.mpr (etok.trans e))), ?_⟩
    rw [← ld_len hload F5]
    rcases mCase with ⟨-, e'⟩ | ⟨-, -, hall⟩
    · unfold Mint2022Ok extsAllowed; rw [e']; rfl
    · exact Mint2022Ok.congr mData hall
  have a (e o v : UInt64) (h : 88 + o = v) : e + 88 + o = e + v := by rw [UInt64.add_assoc, h]
  have hFarmOk : FarmOk s (entry s 0) (dataPtr s + dataLen s) := by
    refine ⟨wF, key_eq_iff.mpr ((ld_owner hload F0).symm.trans (hFf2.1.trans hm.program.symm)),
      (ld_len hload F0).symm.trans hFf2.2.1, ?_⟩
    have := ld_u64 hload F0 0 (by rw [lf]; decide)
    rw [UInt64.add_zero] at this
    exact this.symm.trans hFf2.2.2
  have hVaultKey : Kit.key s (entry s 4 + 8) = Kit.key s (entry s 0 + 104) := by
    refine key_eq_iff.mpr ?_
    have := ld_key hload F0 16 (by rw [lf]; decide)
    rw [a _ 16 104 rfl] at this
    exact ev.symm.trans this
  have hTokLen : 165 ≤ s.readU64 (entry s 3 + 80) := UInt64.le_iff_toNat_le.mpr ld
  have hPosOk : PosOk s (entry s 1) (entry s 0) (entry s 2) (dataPtr s + dataLen s) := by
    refine ⟨⟨wP, key_eq_iff.mpr ((ld_owner hload F1).symm.trans (hP2.1.trans hm.program.symm)),
      (ld_len hload F1).symm.trans hP2.2.1⟩, ?_, key_eq_iff.mpr ?_, key_eq_iff.mpr ?_, hsig⟩
    · have := ld_u64 hload F1 0 (by rw [lp]; decide)
      rw [UInt64.add_zero] at this
      exact this.symm.trans hP2.2.2
    · have := ld_key hload F1 8 (by rw [lp]; decide)
      rw [a _ 8 96 rfl] at this
      exact ef.symm.trans this
    · have := ld_key hload F1 40 (by rw [lp]; decide)
      rw [a _ 40 128 rfl] at this
      exact eown.symm.trans this
  have rAmt : (c₂ (keyAt s (entry s 1))).u64 72 = s.readU64 (entry s 1 + 160) := by
    rw [ld_u64 hload F1 72 (by rw [lp]; decide), a _ 72 160 rfl]
  have rTot : (c₂ (keyAt s (entry s 0))).u64 136 = s.readU64 (entry s 0 + 224) := by
    rw [ld_u64 hload F0 136 (by rw [lf]; decide), a _ 136 224 rfl]
  have rVBal : (c₂ (keyAt s (entry s 4))).u64 64 = s.readU64 (entry s 4 + 152) := by
    rw [ld_u64 hload F4 64 (Nat.le_trans (by decide) lv), a _ 64 152 rfl]
  have rDBal : (c₂ (keyAt s (entry s 3))).u64 64 = s.readU64 (entry s 3 + 152) := by
    rw [ld_u64 hload F3 64 (Nat.le_trans (by decide) ld), a _ 64 152 rfl]
  have hLe : (s.readU64 (entry s 1 + 160)).toNat ≤ (s.readU64 (entry s 0 + 224)).toNat := by
    rw [← rAmt, ← rTot]
    show qAmt (c₂ _) ≤ aTotal (c₂ _)
    rw [eAmt, eTot]; exact hStk
  -- the run, up to the transfer
  have hlen1 : dataLen s = 1 := UInt64.toNat_inj.mp hcall.dataLen
  have hop : s.mem (dataPtr s) = 3 := by
    have := hcall.data 0 (by decide)
    rw [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at this
    exact this
  have hrun := (entrypoint_exit hF hlen1 hop).trans (exit_run (mint := entry s 5) (auth := entry s 6)
    (tokProg := entry s 7) hFarmOk hVaultKey hTokLen hTokOk hPosOk hLe)
  have hfr : Frame s ((s.writeU64 (entry s 0 + 224) (s.readU64 (entry s 0 + 224) - s.readU64 (entry s 1 + 160))).writeU64
      (entry s 1 + 160) 0) s.stackSp [(entry s 1 + 160, 8), (entry s 0 + 224, 8)] :=
    ((Frame.refl s _).write64 _ _ (by addr)).write64 _ _ (by addr)
  -- the token program accepts the transfer
  have vOwn : bytesAt s.mem (entry s 4 + 40) 32 = (c₂ (keyAt s (entry s 4))).owner := (ld_owner hload F4).symm
  have hsrcTok : bytesAt s.mem (entry s 4 + 40) 32 = (c₂ (keyAt s (entry s 4))).owner ∧
      Plain ((c₂ (keyAt s (entry s 4))).owner = token2022ProgramId) (fun j => s.mem (entry s 4 + 88 + j))
        (s.readU64 (entry s 4 + 80)) ∧
      s.mem (entry s 4 + 196) = 1 ∧ s.readU32 (entry s 4 + 197) = 0 := by
    refine ⟨vOwn, ?_, ?_, ?_⟩
    · rw [← ld_len hload F4]; exact Plain.congr (fun i hi => (hload 4 F4).2.2 i hi) vPlain
    · rw [← a _ 108 196 rfl, ← ld_u8 hload F4 108 (Nat.le_trans (by decide) lv)]; exact vSt
    · rw [← a _ 109 197 rfl, ← ld_u32 hload F4 109 (Nat.le_trans (by decide) lv)]; exact vNat
  have hdstTok : bytesAt s.mem (entry s 3 + 40) 32 = (c₂ (keyAt s (entry s 4))).owner ∧
      Plain ((c₂ (keyAt s (entry s 4))).owner = token2022ProgramId) (fun j => s.mem (entry s 3 + 88 + j))
        (s.readU64 (entry s 3 + 80)) ∧
      s.mem (entry s 3 + 196) = 1 ∧ s.readU32 (entry s 3 + 197) = 0 := by
    refine ⟨(ld_owner hload F3).symm.trans dOwn, ?_, ?_, ?_⟩
    · rw [← ld_len hload F3]; exact Plain.congr (fun i hi => (hload 3 F3).2.2 i hi) (dOwn ▸ dPlain)
    · rw [← a _ 108 196 rfl, ← ld_u8 hload F3 108 (Nat.le_trans (by decide) ld)]; exact dSt
    · rw [← a _ 109 197 rfl, ← ld_u32 hload F3 109 (Nat.le_trans (by decide) ld)]; exact dNat
  have hmintOk : bytesAt s.mem (entry s 5 + 40) 32 = (c₂ (keyAt s (entry s 4))).owner ∧ s.mem (entry s 5 + 133) = 1 ∧
      (((c₂ (keyAt s (entry s 4))).owner = tokenProgramId ∧ s.readU64 (entry s 5 + 80) = 82) ∨
       ((c₂ (keyAt s (entry s 4))).owner = token2022ProgramId ∧
         MintLayout2022 (fun j => s.mem (entry s 5 + 88 + j)) (s.readU64 (entry s 5 + 80)) ∧
         Mint2022Ok (fun j => s.mem (entry s 5 + 88 + j)) (s.readU64 (entry s 5 + 80)))) := by
    refine ⟨(ld_owner hload F5).symm.trans mOwn, ?_, ?_⟩
    · rw [← a _ 45 133 rfl, ← ld_u8 hload F5 45 (Nat.le_trans (by decide) lm)]; exact mInit
    · rw [← ld_len hload F5]
      exact mCase.elim (fun h1 => Or.inl h1)
        (fun h2 => Or.inr ⟨h2.1, MintLayout2022.congr mData h2.2.1, Mint2022Ok.congr mData h2.2.2⟩)
  have hsm : bytesAt s.mem (entry s 4 + 88) 32 = bytesAt s.mem (entry s 5 + 8) 32 := by
    have := ld_key hload F4 0 (Nat.le_trans (by decide) lv)
    rw [UInt64.add_zero] at this
    exact this.symm.trans emint
  have hdm : bytesAt s.mem (entry s 3 + 88) 32 = bytesAt s.mem (entry s 5 + 8) 32 := by
    have := ld_key hload F3 0 (Nat.le_trans (by decide) ld)
    rw [UInt64.add_zero] at this
    exact this.symm.trans (dMint.trans emint)
  have hown : bytesAt s.mem (entry s 4 + 120) 32 = bytesAt s.mem (entry s 6 + 8) 32 := by
    have := ld_key hload F4 32 (Nat.le_trans (by decide) lv)
    rw [a _ 32 120 rfl] at this
    exact this.symm.trans eauth
  have hamt : (s.readU64 (entry s 1 + 160)).toNat ≤ (s.readU64 (entry s 4 + 152)).toNat := by
    rw [← rAmt, ← rVBal]
    show qAmt (c₂ _) ≤ tokenAmount (c₂ _)
    rw [eAmt, eV]; exact hBal
  have hov : (s.readU64 (entry s 3 + 152)).toNat + (s.readU64 (entry s 1 + 160)).toNat < 2 ^ 64 := by
    rw [← rAmt, ← rDBal]; exact dOv
  have hderive : createProgramAddress [tagBytes tagAuth, bytesAt s.mem (entry s 0 + 8) 32,
      ⟨#[s.readU8 (entry s 0 + 96)]⟩] pid = some (bytesAt s.mem (entry s 6 + 8) 32) := by
    have e1 : s.readU8 (entry s 0 + 96) = (c (keyAt s (entry s 0))).u8 8 := by
      rw [← eBump, ld_u8 hload F0 8 (by rw [lf]; decide), a _ 8 96 rfl]; rfl
    have e2 : bytesAt s.mem (entry s 6 + 8) 32 = A := by
      rw [← o1, ← eV]; exact eauth.symm
    rw [e1, e2]; exact hA
  have e8 : (entry s 0 + 8).toNat = (entry s 0).toNat + 8 := by addr
  obtain ⟨s', hs'⟩ := transferSigned_runs_frame (tp := entry s 7) (source := entry s 4) (mint := entry s 5)
    (dest := entry s 3) (pda := entry s 6) (keySeed := entry s 0 + 8) (tag := tagAuth)
    (bump := s.readU8 (entry s 0 + 96)) (dec := s.readU8 (entry s 5 + 132)) (s := s)
    (t := (s.writeU64 (entry s 0 + 224) (s.readU64 (entry s 0 + 224) - s.readU64 (entry s 1 + 160))).writeU64
      (entry s 1 + 160) 0) hlive rfl rfl hfr (by omega) (by rw [hm.stack]; decide)
    ⟨(entry_region hl (Nat.le_of_lt F4.1)).1, (entry_region hl (Nat.le_of_lt F5.1)).1,
      (entry_region hl (Nat.le_of_lt F3.1)).1, (entry_region hl (Nat.le_of_lt F6.1)).1⟩ (entry_len hl F6)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩
    (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges) (by unfold Clear; ranges)
    (by unfold Clear; ranges) (by ranges) (by ranges) (by ranges) (by ranges) hpg etok hsrcTok hdstTok
    (entry_len hl F5) hmintOk hsm hdm rfl hown
    (key_ne hm F4 F3 (by decide)) wV wD hamt hov hderive
  have hexit : exit (entry s 0) (entry s 1) (entry s 2) (entry s 3) (entry s 4) (entry s 5) (entry s 6) (entry s 7)
      (dataPtr s + dataLen s) s = .ok () s' :=
    (exit_run hFarmOk hVaultKey hTokLen hTokOk hPosOk hLe).trans hs'
  refine ⟨s', hrun.trans hs', fun c' hst => ?_⟩
  have hdone := exit_ok hm.token hm.token2022 (layout_of_machine hm hF) hexit
  have step := lift_exit hm (sg := Signed s) (fun _ => Iff.rfl) hload hst hF hdone
  refine ⟨?_, ?_⟩
  · show ((c' (keyAt s (entry s 1))).u64 72).toNat = 0
    rw [step.amount']; rfl
  · exact step.move.gave (Nat.le_trans (by decide) (Plain.le dPlain).1)

end LeanFarms
