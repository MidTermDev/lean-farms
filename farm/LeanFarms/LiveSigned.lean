import LeanFarms.Live

/-!
# The signed transfer goes through
-/

namespace LeanFarms

open LeanSVM Kit LeanSVM.CPI FarmSafety

set_option hygiene false in
/-- A word of the caller's 104-byte frame at `b`, read back through the stores made after it (`hbR` bounds `b`). -/
macro "rdS1" : tactic => `(tactic| repeat (first
  | rw [readU64_writeU64_same]
  | rw [rd_w64_off hbR (by decide) (by decide) (by decide)]
  | rw [rd_w8_off hbR (by decide) (by decide) (by decide)]
  | rw [rd_w32_off hbR (by decide) (by decide) (by decide)]))

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
/-- The signed transfer goes through: lean-svm's `tokenTransferCheckedSigned`, made on a machine whose token
programs do not refuse a transfer meeting their checks, to the token program `prog` (SPL Token or Token-2022), with
accounts that meet the checks and an authority the seeds `[tag, key at keySeed, bump]` derive, succeeds. -/
theorem transferSigned_runs {tp source mint dest pda : AccountView} {amt : UInt64} {dec : UInt8} {tag : UInt32}
    {keySeed : Ptr} {bump : UInt8} {t : SvmState} {signed : Key → Prop} {pid : Key}
    (hL : TransferCheckedLive t.cpiHandler signed pid)
    (hsp : 448 < t.stackSp.toNat) (hlow : t.stackSp.toNat ≤ 0x400000000)
    (hin : 0x400000000 ≤ source.toNat ∧ 0x400000000 ≤ mint.toNat ∧ 0x400000000 ≤ dest.toNat ∧ 0x400000000 ≤ pda.toNat)
    (hla : (t.readU64 (pda + 80)).toNat ≤ 10485760)
    (htp : AboveStack t.stackSp tp) (hsrc : AboveStack t.stackSp source) (hmint : AboveStack t.stackSp mint)
    (hdst : AboveStack t.stackSp dest) (hpda : AboveStack t.stackSp pda) (hks : AboveStack t.stackSp keySeed)
    {prog : Key} (hpg : IsTokenProgram prog) (hprog : bytesAt t.mem (tp + 8) 32 = prog)
    (srcTok : bytesAt t.mem (source + 40) 32 = prog ∧
      Plain (prog = token2022ProgramId) (fun j => t.mem (source + 88 + j)) (t.readU64 (source + 80)) ∧
      t.mem (source + 196) = 1 ∧ t.readU32 (source + 197) = 0)
    (dstTok : bytesAt t.mem (dest + 40) 32 = prog ∧
      Plain (prog = token2022ProgramId) (fun j => t.mem (dest + 88 + j)) (t.readU64 (dest + 80)) ∧
      t.mem (dest + 196) = 1 ∧ t.readU32 (dest + 197) = 0)
    (hml : (t.readU64 (mint + 80)).toNat ≤ 10485760)
    (mintOk : bytesAt t.mem (mint + 40) 32 = prog ∧ t.mem (mint + 133) = 1 ∧
      ((prog = tokenProgramId ∧ t.readU64 (mint + 80) = 82) ∨
       (prog = token2022ProgramId ∧ MintLayout2022 (fun j => t.mem (mint + 88 + j)) (t.readU64 (mint + 80)) ∧
         Mint2022Ok (fun j => t.mem (mint + 88 + j)) (t.readU64 (mint + 80)))))
    (hsm : bytesAt t.mem (source + 88) 32 = bytesAt t.mem (mint + 8) 32)
    (hdm : bytesAt t.mem (dest + 88) 32 = bytesAt t.mem (mint + 8) 32)
    (hdec : t.mem (mint + 132) = dec)
    (hown : bytesAt t.mem (source + 120) 32 = bytesAt t.mem (pda + 8) 32)
    (hne : bytesAt t.mem (source + 8) 32 ≠ bytesAt t.mem (dest + 8) 32)
    (hwS : t.mem (source + 2) ≠ 0) (hwD : t.mem (dest + 2) ≠ 0)
    (hamt : amt.toNat ≤ (t.readU64 (source + 152)).toNat)
    (hov : (t.readU64 (dest + 152)).toNat + amt.toNat < 2 ^ 64)
    (hderive : createProgramAddress [tagBytes tag, bytesAt t.mem keySeed 32, ⟨#[bump]⟩] pid =
      some (bytesAt t.mem (pda + 8) 32)) :
    ∃ s', tokenTransferCheckedSigned tp source mint dest pda amt dec tag keySeed bump t = .ok () s' := by
  suffices H : ∀ r, tokenTransferCheckedSigned tp source mint dest pda amt dec tag keySeed bump t = r →
      ∃ s', r = .ok () s' from H _ rfl
  intro r h
  rw [tokenTransferCheckedSigned_eq] at h
  unfold stackAlloc storeU64 storeU32 storeU8 at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at h
  replace h := bind_run (m := rawStackAlloc 104) (a := t.stackSp - 104) (s1 := { t with stackSp := t.stackSp - 104 }) rfl h
  have hbN : (t.stackSp - 104).toNat + 104 = t.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (t.stackSp - 104).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  generalize t.stackSp - 104 = b at h hbN hbR
  repeat (run1 h)
  obtain ⟨S1, hS1, h⟩ : ∃ S1 : SvmState, S1 = _ ∧ cpiExecTC tp b amt dec (b + 88) S1 = r := ⟨_, rfl, h⟩
  have fact (a : UInt64) (ha : AboveStack t.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      b.toNat + 104 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have frS : ∀ x : UInt64, x.toNat < b.toNat ∨ t.stackSp.toNat ≤ x.toNat → S1.mem x = t.mem x := by
    intro x hx; rw [← hbN] at hx; rw [hS1]
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
  have hsS : S1.stackSp = b := by rw [hS1]; rfl
  have hhS : S1.cpiHandler = t.cpiHandler := by rw [hS1]; rfl
  have hsp' : S1.stackSp.toNat ≤ t.stackSp.toNat := by rw [hsS]; omega
  obtain ⟨T, hTh, hTs, frT, ⟨f0, f8, f16, f24, f32, d0, d1, d9⟩, ⟨m0, m0w, m0s, m1, m1w, m1s, m2, m2w, m2s, m3, m3w, m3s⟩,
      iS, iM, iD, iA, heq⟩ :=
    cpiExecTC_run (s := S1) (amt := amt) (dec := dec) (sig := b + 88) (by rw [hsS]; omega) (htp.mono hsp')
      (hsrc.mono hsp') (hmint.mono hsp') (hdst.mono hsp') (hpda.mono hsp')
      (by rw [hS1]; rdS1)
      (by rw [hS1]; rdS1)
      (by rw [hS1]; rdS1)
      (by rw [hS1]; rdS1)
  rw [heq] at h
  rw [hsS] at hTs frT f0 f8 f16 f24 f32 d0 d1 d9 m0 m0w m0s m1 m1w m1s m2 m2w m2s m3 m3w m3s iS iM iD iA h
  have hB : (b - 344).toNat + 344 = b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  generalize hBd : b - 344 = B at hTs frT f0 f8 f16 f24 f32 d0 d1 d9 m0 m0w m0s m1 m1w m1s m2 m2w m2s m3 m3w m3s iS iM iD iA h hB
  -- everything at or above the caller's stack pointer is as in `t`
  have fr : Frame t T t.stackSp [] := fun x hx _ =>
    (frT x (Or.inr (by omega))).trans (frS x (Or.inr hx))
  have nil : ∀ {P : UInt64 × Nat → Prop}, ∀ w ∈ ([] : List (UInt64 × Nat)), P w := fun _ hw => (List.not_mem_nil hw).elim
  have frS1 : Frame t S1 t.stackSp [] := fun x hx _ => frS x (Or.inr hx)
  have above : ∀ (a : UInt64), AboveStack t.stackSp a → ∀ c : UInt64, c.toNat ≤ 2 ^ 20 →
      t.stackSp.toNat ≤ (a + c).toNat ∧ (a + c).toNat + 2 ^ 20 < 2 ^ 64 := fun a ha c hc => by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  -- the invocation the runtime decodes
  have r : ∀ p, memReadU64 T.mem p = T.readU64 p := fun _ => rfl
  have e (a c d : UInt64) : a + c + d = a + (c + d) := UInt64.add_assoc _ _ _
  rw [UInt64.add_zero] at f0
  have hsl : (if (b + 88 == 0) = true then (0 : UInt64) else 1) = 1 := by
    have : (b + 88 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_add]; simp; omega
    simp [this]
  rw [hsl] at h
  obtain ⟨S1mS, S1mD⟩ : S1.mem (source + 2) = t.mem (source + 2) ∧ S1.mem (dest + 2) = t.mem (dest + 2) :=
    ⟨frS1.mem (above _ hsrc 2 (by decide)).1 nil, frS1.mem (above _ hdst 2 (by decide)).1 nil⟩
  have lenS : S1.readU64 (source + 80) = t.readU64 (source + 80) :=
    frS1.read64 (above _ hsrc 80 (by decide)).1 (by have := (above _ hsrc 80 (by decide)).2; omega) nil
  have lenD : S1.readU64 (dest + 80) = t.readU64 (dest + 80) :=
    frS1.read64 (above _ hdst 80 (by decide)).1 (by have := (above _ hdst 80 (by decide)).2; omega) nil
  have lenM : S1.readU64 (mint + 80) = t.readU64 (mint + 80) :=
    frS1.read64 (above _ hmint 80 (by decide)).1 (by have := (above _ hmint 80 (by decide)).2; omega) nil
  -- the data of an account, read in `T`, is its data in `t`
  have dataT : ∀ (a : UInt64), AboveStack t.stackSp a → ∀ j : UInt64, j.toNat ≤ 10485760 →
      t.mem (a + 88 + j) = T.mem (a + 88 + j) := fun a ha j hj => by
    obtain ⟨h1, h2⟩ := ha
    have ex : (a + 88 + j).toNat = a.toNat + 88 + j.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
    exact (fr _ (by omega) nil).symm
  -- bytes of the accounts, read in `T`
  have by32 : ∀ (a : UInt64), AboveStack t.stackSp a → ∀ c : UInt64, c.toNat ≤ 2 ^ 19 →
      bytesAt T.mem (a + c) 32 = bytesAt t.mem (a + c) 32 := fun a ha c hc =>
    fr.bytesAt (above a ha c (by omega)).1 (by have := (above a ha c (by omega)).2; omega) nil
  have m1b : ∀ (a : UInt64), AboveStack t.stackSp a → ∀ c : UInt64, c.toNat ≤ 2 ^ 19 → T.mem (a + c) = t.mem (a + c) :=
    fun a ha c hc => fr.mem (above a ha c (by omega)).1 nil
  have w64 : ∀ (a : UInt64), AboveStack t.stackSp a → ∀ c : UInt64, c.toNat ≤ 2 ^ 19 →
      T.readU64 (a + c) = t.readU64 (a + c) := fun a ha c hc =>
    fr.read64 (above a ha c (by omega)).1 (by have := (above a ha c (by omega)).2; omega) nil
  have w32 : ∀ (a : UInt64), AboveStack t.stackSp a → ∀ c : UInt64, c.toNat ≤ 2 ^ 19 →
      T.readU32 (a + c) = t.readU32 (a + c) := fun a ha c hc =>
    readU32_eq_of_mem fun j hj => fr.mem (by
      have := (above a ha c (by omega)); rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega) nil
  -- the four infos, as decoded
  simp only [InfoAt, e, UInt64.reduceAdd] at iS iM iD iA
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := iS
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := iM
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := iD
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := iA
  have hinfos : (decodeCpiInvocation T.mem B (B + 104) 4 (b + 88) 1).infos = decodeCpiInfos T.mem (B + 104) 4 := rfl
  simp only [decodeCpiInfos, r, e, UInt64.reduceAdd] at hinfos
  rw [s1, s2, s3, s4, s5, s6, s7, n1, n2, n3, n4, n5, n6, n7, q1, q2, q3, q4, q5, q6, q7, u1, u2, u3, u4, u5, u6, u7]
    at hinfos
  -- the seeds, as decoded
  have frTS : ∀ a : UInt64, b.toNat ≤ a.toNat → T.mem a = S1.mem a := fun a ha => frT a (Or.inr ha)
  have rT : ∀ c : UInt64, c.toNat < 4000 → T.readU64 (b + c) = S1.readU64 (b + c) := fun c hc =>
    readU64_congr fun k hk => frTS _ (by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [UInt64.toNat_add, UInt64.toNat_add]; omega)
  have r88 : S1.readU64 (b + 88) = b + 40 := by rw [hS1]; rdS1
  have r96 : S1.readU64 (b + 96) = 3 := by rw [hS1]; rdS1
  have rs : S1.readU64 (b + 40) = b + 32 ∧ S1.readU64 (b + 48) = 4 ∧ S1.readU64 (b + 56) = keySeed ∧
      S1.readU64 (b + 64) = 32 ∧ S1.readU64 (b + 72) = b + 36 ∧ S1.readU64 (b + 80) = 1 := by
    rw [hS1]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rdS1
  have hk1 : bytesAt T.mem keySeed 32 = bytesAt t.mem keySeed 32 := by
    have := above keySeed hks 0 (by decide); rw [UInt64.add_zero] at this
    exact fr.bytesAt this.1 (by omega) nil
  have hk0 : bytesAt T.mem (b + 32) 4 = tagBytes tag := by
    rw [bytesAt_four]; simp only [UInt64.add_assoc, UInt64.reduceAdd]
    have m : ∀ c : UInt64, c.toNat < 4000 → T.mem (b + c) = S1.mem (b + c) := fun c hc =>
      frTS _ (by rw [UInt64.toNat_add]; omega)
    rw [m 32 (by decide), m 33 (by decide), m 34 (by decide), m 35 (by decide), hS1]
    simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_b0, m_w32_b1, m_w32_b2, m_w32_b3]
    rfl
  have hk2 : bytesAt T.mem (b + 36) 1 = ⟨#[bump]⟩ := by
    rw [bytesAt_one, frTS _ (by rw [UInt64.toNat_add]; simp; omega), hS1]
    simp (disch := frame_disch) only [m_w64_off, mem_writeU8_self]
  have hseeds : decodeSeeds T.mem (b + 88) (1 : UInt64).toNat =
      [[tagBytes tag, bytesAt t.mem keySeed 32, ⟨#[bump]⟩]] := by
    show decodeSeeds T.mem (b + 88) 1 = _
    simp only [decodeSeeds, decodeSeedGroup.readU64m, readU64_mk, UInt64.add_assoc, UInt64.reduceAdd]
    rw [rT 88 (by decide), rT 96 (by decide), r88, r96]
    show [decodeSeedGroup T.mem (b + 40) 3] = _
    simp only [decodeSeedGroup, decodeSeedGroup.readU64m, readU64_mk, UInt64.add_assoc, UInt64.reduceAdd]
    rw [rT 40 (by decide), rT 48 (by decide), rT 56 (by decide), rT 64 (by decide), rT 72 (by decide),
      rT 80 (by decide), rs.1, rs.2.1, rs.2.2.1, rs.2.2.2.1, rs.2.2.2.2.1, rs.2.2.2.2.2]
    simp only [UInt64.reduceToNat]
    rw [show min 4 33 = 4 from rfl, show min 32 33 = 32 from rfl, show min 1 33 = 1 from rfl, hk0, hk1, hk2]
  -- the token program accepts the call
  have hrc : (T.cpiHandler T.mem (decodeCpiInvocation T.mem B (B + 104) 4 (b + 88) 1)).1 = 0 := by
    rw [hTh, hhS]
    have lenA : S1.readU64 (pda + 80) = t.readU64 (pda + 80) :=
      frS1.read64 (above _ hpda 80 (by decide)).1 (by have := (above _ hpda 80 (by decide)).2; omega) nil
    have ipb : ∀ k : UInt64, k.toNat ≤ 300 → (B + k).toNat + 24 ≤ 0x400000000 := fun k hk => by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    refine hL T.mem _ _ _ _ _ prog hpg ?_ ?_ ?_ hinfos
      (inInput_mk _ _ _ _ _ (ipb _ (by decide)) hin.1 hsrc.2 (by rw [lenS]; have := Plain.le srcTok.2.1; omega))
      (inInput_mk _ _ _ _ _ (ipb _ (by decide)) hin.2.1 hmint.2 (by rw [lenM]; exact hml))
      (inInput_mk _ _ _ _ _ (ipb _ (by decide)) hin.2.2.1 hdst.2 (by rw [lenD]; have := Plain.le dstTok.2.1; omega))
      (inInput_mk _ _ _ _ _ (ipb _ (by decide)) hin.2.2.2 hpda.2 (by rw [lenA]; exact hla))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show bytesAt T.mem (T.readU64 B) 32 = _
      rw [f0, by32 tp htp 8 (by decide)]
      exact hprog
    · show T.readU64 (B + 32) = 10
      exact f32
    · show T.mem (T.readU64 (B + 24)) = 12
      rw [f24]; exact d0
    · show (decodeMetas T.mem (T.readU64 (B + 8)) (T.readU64 (B + 16)).toNat).map _ = _
      rw [f8, f16]
      show (decodeMetas T.mem (B + 40) 4).map _ = _
      simp only [decodeMetas, decodeSeedGroup.readU64m, readU64_mk, List.map_cons, List.map_nil, e, UInt64.reduceAdd]
      rw [m0, m0w, m0s, m1, m1w, m1s, m2, m2w, m2s, m3, m3w, m3s]
      rfl
    · show (S1.mem (source + 2) != 0) = true
      rw [S1mS]; simpa using hwS
    · show (S1.mem (dest + 2) != 0) = true
      rw [S1mD]; simpa using hwD
    · refine ⟨?_, ?_, ?_, ?_⟩
      · show bytesAt T.mem (source + 40) 32 = _
        rw [by32 source hsrc 40 (by decide)]; exact srcTok.1
      · show Plain _ (fun j => T.mem (source + 88 + j)) (S1.readU64 (source + 80))
        rw [lenS]
        exact Plain.congr (fun j hj => dataT source hsrc j (by
          have := UInt64.lt_iff_toNat_lt.mp hj; have := Plain.le srcTok.2.1; omega)) srcTok.2.1
      · show T.mem (source + 88 + 108) = 1
        rw [e, m1b source hsrc _ (by decide)]; exact srcTok.2.2.1
      · show T.readU32 (source + 88 + 109) = 0
        rw [e, w32 source hsrc _ (by decide)]; exact srcTok.2.2.2
    · refine ⟨?_, ?_, ?_, ?_⟩
      · show bytesAt T.mem (dest + 40) 32 = _
        rw [by32 dest hdst 40 (by decide)]; exact dstTok.1
      · show Plain _ (fun j => T.mem (dest + 88 + j)) (S1.readU64 (dest + 80))
        rw [lenD]
        exact Plain.congr (fun j hj => dataT dest hdst j (by
          have := UInt64.lt_iff_toNat_lt.mp hj; have := Plain.le dstTok.2.1; omega)) dstTok.2.1
      · show T.mem (dest + 88 + 108) = 1
        rw [e, m1b dest hdst _ (by decide)]; exact dstTok.2.2.1
      · show T.readU32 (dest + 88 + 109) = 0
        rw [e, w32 dest hdst _ (by decide)]; exact dstTok.2.2.2
    · refine ⟨?_, ?_, ?_⟩
      · show bytesAt T.mem (mint + 40) 32 = _
        rw [by32 mint hmint 40 (by decide)]; exact mintOk.1
      · show T.mem (mint + 88 + 45) = 1
        rw [e, m1b mint hmint _ (by decide)]; exact mintOk.2.1
      · show (prog = tokenProgramId ∧ S1.readU64 (mint + 80) = 82) ∨
          (prog = token2022ProgramId ∧ MintLayout2022 (fun j => T.mem (mint + 88 + j)) (S1.readU64 (mint + 80)) ∧
            Mint2022Ok (fun j => T.mem (mint + 88 + j)) (S1.readU64 (mint + 80)))
        rw [lenM]
        have cg : ∀ j : UInt64, j < t.readU64 (mint + 80) → t.mem (mint + 88 + j) = T.mem (mint + 88 + j) :=
          fun j hj => dataT mint hmint j (by have := UInt64.lt_iff_toNat_lt.mp hj; omega)
        exact mintOk.2.2.elim Or.inl (fun h2 => Or.inr ⟨h2.1, MintLayout2022.congr cg h2.2.1, Mint2022Ok.congr cg h2.2.2⟩)
    · show bytesAt T.mem (source + 88) 32 = bytesAt T.mem (mint + 8) 32
      rw [by32 source hsrc 88 (by decide), by32 mint hmint 8 (by decide)]; exact hsm
    · show bytesAt T.mem (dest + 88) 32 = bytesAt T.mem (mint + 8) 32
      rw [by32 dest hdst 88 (by decide), by32 mint hmint 8 (by decide)]; exact hdm
    · show T.mem (mint + 88 + 44) = T.mem (T.readU64 (B + 24) + 9)
      rw [f24, e, e, m1b mint hmint _ (by decide)]
      exact hdec.trans d9.symm
    · show bytesAt T.mem (source + 88 + 32) 32 = bytesAt T.mem (pda + 8) 32
      rw [e, by32 source hsrc _ (by decide), by32 pda hpda 8 (by decide)]; exact hown
    · show bytesAt T.mem (source + 8) 32 ≠ bytesAt T.mem (dest + 8) 32
      rw [by32 source hsrc 8 (by decide), by32 dest hdst 8 (by decide)]; exact hne
    · show (T.readU64 (T.readU64 (B + 24) + 1)).toNat ≤ (T.readU64 (source + 88 + 64)).toNat
      have d1' : T.readU64 (B + (328 + 1)) = amt := d1
      rw [f24, e, e, d1', w64 source hsrc _ (by decide)]; exact hamt
    · show (T.readU64 (dest + 88 + 64)).toNat + (T.readU64 (T.readU64 (B + 24) + 1)).toNat < 2 ^ 64
      have d1' : T.readU64 (B + (328 + 1)) = amt := d1
      rw [f24, e, e, d1', w64 dest hdst _ (by decide)]; exact hov
    · refine Or.inr ⟨[tagBytes tag, bytesAt t.mem keySeed 32, ⟨#[bump]⟩], ?_, ?_⟩
      · show _ ∈ decodeSeeds T.mem (b + 88) (1 : UInt64).toNat
        rw [hseeds]; exact List.mem_singleton.mpr rfl
      · show _ = some (bytesAt T.mem (pda + 8) 32)
        rw [by32 pda hpda 8 (by decide)]; exact hderive
  -- so the invocation succeeds
  have hinvoke : ∃ T', sysInvokeSignedC B (B + 104) 4 (b + 88) 1 T = .ok 0 T' := by
    unfold sysInvokeSignedC
    have hc : (B == 0 || ((4 : UInt64) != 0 && B + 104 == 0) || decide ((4 : UInt64) > 255)) = false := by
      have h1 : (B == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj]; simp; omega
      have h2 : (B + 104 == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_add]; simp; omega
      simp [h1, h2]
    simp only [hc, Bool.false_eq_true, ite_false]
    split
    · rename_i hh
      rw [hrc] at hh
      exact absurd hh (by decide)
    · exact ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ := hinvoke
  replace h := bind_run hT' h
  exact ⟨T', by rw [← h]; rfl⟩

end LeanFarms
