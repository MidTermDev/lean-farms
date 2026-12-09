import LeanFarms.Mem

/-!
# The token transfers, told of the state an instruction began in

An instruction checks and reads (changing nothing), computes (taking some stack), stores its new records, and
last calls the token program. Kit's theorems speak of the state the call was made in; `transfer_frame` and
`transferSigned_frame` carry them back to the state `s` the instruction began in, across the stack taken and the
records stored in between (`ws`), which lie apart from the accounts the call names.
-/

namespace LeanFarms

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math

/-- What a successful `TransferChecked` of `amt` from `src` to `dst` checked and did, in terms of the state `s`
the instruction began in: both are token accounts of the mint, the source's owner is `auth`, the source held
the amount, and the two balances moved by exactly it. -/
structure Moved (s s' : SvmState) (src mint dst auth : AccountView) (amt : UInt64) : Prop where
  srcMint : bytesAt s.mem (src + 88) 32 = bytesAt s.mem (mint + 8) 32
  dstMint : bytesAt s.mem (dst + 88) 32 = bytesAt s.mem (mint + 8) 32
  srcOwner : bytesAt s.mem (src + 120) 32 = bytesAt s.mem (auth + 8) 32
  le : amt.toNat ≤ (s.readU64 (src + 152)).toNat
  src' : (s'.readU64 (src + 152)).toNat = (s.readU64 (src + 152)).toNat - amt.toNat
  dst' : (s'.readU64 (dst + 152)).toNat = (s.readU64 (dst + 152)).toNat + amt.toNat

/-- The first 256 bytes of the account at `a` (its header and the fields of a token account or a mint) lie apart
from the ranges `ws`. -/
def Clear (a : UInt64) (ws : List (UInt64 × Nat)) : Prop :=
  ∀ w ∈ ws, a.toNat + 256 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ a.toNat

theorem Clear.sub {a : UInt64} {ws : List (UInt64 × Nat)} (h : Clear a ws) {p : UInt64} {n : Nat}
    (h1 : a.toNat ≤ p.toNat) (h2 : p.toNat + n ≤ a.toNat + 256) :
    ∀ w ∈ ws, p.toNat + n ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ p.toNat :=
  fun w hin => by have := h w hin; omega

/-- A moved balance pair, as a frame. -/
theorem frame_of_moved {t s' : SvmState} {lo hi : UInt64} {src mint dst auth : AccountView} {amt : UInt64}
    {dec : UInt8} (hm : TokenMoved t s' lo hi src mint dst auth amt dec)
    (hs : src.toNat + 2 ^ 24 < 2 ^ 64) (hd : dst.toNat + 2 ^ 24 < 2 ^ 64) :
    Frame t s' hi [(src + 152, 8), (dst + 152, 8)] := by
  obtain ⟨-, -, -, -, -, -, -, -, fr⟩ := hm
  intro x hx hall
  have h1 : x.toNat < (src + 152).toNat ∨ (src + 152).toNat + 8 ≤ x.toNat := hall (src + 152, 8) (by simp)
  have h2 : x.toNat < (dst + 152).toNat ∨ (dst + 152).toNat + 8 ≤ x.toNat := hall (dst + 152, 8) (by simp)
  exact fr x (Or.inr hx) (by unfold Outside; revert h1; addr) (by unfold Outside; revert h2; addr)

section
variable {s t s' : SvmState} {ws : List (UInt64 × Nat)} {tp src mint dst auth : AccountView} {amt : UInt64}
  {dec : UInt8} {u : Unit}

/-- The facts of a `TokenMoved` in the state `t` the call was made in, as `Moved` of the state `s` before. -/
theorem moved_back {lo hi : UInt64} (hf : Frame s t s.stackSp ws)
    (hsrc : AboveStack s.stackSp src) (hmint : AboveStack s.stackSp mint) (hdst : AboveStack s.stackSp dst)
    (hauth : AboveStack s.stackSp auth)
    (csrc : Clear src ws) (cmint : Clear mint ws) (cdst : Clear dst ws) (cauth : Clear auth ws)
    (hm : TokenMoved t s' lo hi src mint dst auth amt dec) : Moved s s' src mint dst auth amt := by
  obtain ⟨c1, c2, c3, -, b1, b2, b3, -, -⟩ := hm
  obtain ⟨hs1, hs2⟩ := hsrc; obtain ⟨hm1, hm2⟩ := hmint; obtain ⟨hd1, hd2⟩ := hdst; obtain ⟨ha1, ha2⟩ := hauth
  have es : (src + 88).toNat = src.toNat + 88 := by addr
  have es2 : (src + 120).toNat = src.toNat + 120 := by addr
  have es3 : (src + 152).toNat = src.toNat + 152 := by addr
  have ed : (dst + 88).toNat = dst.toNat + 88 := by addr
  have ed3 : (dst + 152).toNat = dst.toNat + 152 := by addr
  have em : (mint + 8).toNat = mint.toNat + 8 := by addr
  have ea : (auth + 8).toNat = auth.toNat + 8 := by addr
  rw [hf.bytesAt (by omega) (by omega) (csrc.sub (by omega) (by omega)),
    hf.bytesAt (by omega) (by omega) (cmint.sub (by omega) (by omega))] at c1
  rw [hf.bytesAt (by omega) (by omega) (cdst.sub (by omega) (by omega)),
    hf.bytesAt (by omega) (by omega) (cmint.sub (by omega) (by omega))] at c2
  rw [hf.bytesAt (by omega) (by omega) (csrc.sub (by omega) (by omega)),
    hf.bytesAt (by omega) (by omega) (cauth.sub (by omega) (by omega))] at c3
  rw [hf.read64 (by omega) (by omega) (csrc.sub (by omega) (by omega))] at b1 b2
  rw [hf.read64 (by omega) (by omega) (cdst.sub (by omega) (by omega))] at b3
  exact ⟨c1, c2, c3, b2, b1, b3⟩

/-- `transferTokens` made in a state `t` that differs from `s` by stack taken and the ranges `ws` stored. -/
theorem transfer_frame
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hh : t.cpiHandler = s.cpiHandler) (hsp : 376 ≤ t.stackSp.toNat) (hsp' : t.stackSp.toNat ≤ s.stackSp.toNat)
    (hf : Frame s t s.stackSp ws)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp src) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dst) (hauth : AboveStack s.stackSp auth)
    (hap : src.toNat + 10336 ≤ dst.toNat ∨ dst.toNat + 10336 ≤ src.toNat)
    (hmax : s.readU64 (src + 80) ≤ 10485760 ∧ s.readU64 (dst + 80) ≤ 10485760)
    (csrc : Clear src ws) (cmint : Clear mint ws) (cdst : Clear dst ws) (cauth : Clear auth ws)
    (h : transferTokens tp src mint dst auth amt dec t = .ok u s') :
    Moved s s' src mint dst auth amt ∧ Frame t s' s.stackSp [(src + 152, 8), (dst + 152, 8)] ∧
    s'.stackSp.toNat + 376 = t.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler := by
  have hs1 := hsrc.1; have hs2 := hsrc.2; have hd1 := hdst.1; have hd2 := hdst.2
  have e80 : (src + 80).toNat = src.toNat + 80 := by addr
  have e80' : (dst + 80).toNat = dst.toNat + 80 := by addr
  obtain ⟨hmv, hsp2, hh2⟩ := transferTokens_ok (P := fun _ _ _ => True) hsp (htp.mono hsp') (hsrc.mono hsp')
    (hmint.mono hsp') (hdst.mono hsp') (hauth.mono hsp') (hh ▸ hT) (by unfold Apart; refine ⟨?_, ?_, ?_⟩ <;> addr)
    (by rw [hf.read64 (by omega) (by omega) (csrc.sub (by omega) (by omega)),
          hf.read64 (by omega) (by omega) (cdst.sub (by omega) (by omega))]; exact hmax)
    (fun _ _ => trivial) h
  refine ⟨moved_back hf hsrc hmint hdst hauth csrc cmint cdst cauth hmv,
    (frame_of_moved hmv hs2 hd2).weaken hsp' (fun _ hw => hw), ?_, hh2.trans hh⟩
  rw [hsp2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
  simp; omega

/-- `transferTokensSigned`, the same; and, under Agave's signer rule, unless the caller holds the authority's
signature, the authority is the address the seeds `[tag, key at keySeed, bump]` derive with the program's id. -/
theorem transferSigned_frame {tag : UInt32} {keySeed : Ptr} {bump : UInt8}
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hh : t.cpiHandler = s.cpiHandler) (hsp : 448 ≤ t.stackSp.toNat) (hsp' : t.stackSp.toNat ≤ s.stackSp.toNat)
    (hf : Frame s t s.stackSp ws)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp src) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dst) (hauth : AboveStack s.stackSp auth) (hks : AboveStack s.stackSp keySeed)
    (hap : src.toNat + 10336 ≤ dst.toNat ∨ dst.toNat + 10336 ≤ src.toNat)
    (hmax : s.readU64 (src + 80) ≤ 10485760 ∧ s.readU64 (dst + 80) ≤ 10485760)
    (csrc : Clear src ws) (cmint : Clear mint ws) (cdst : Clear dst ws) (cauth : Clear auth ws)
    (cks : ∀ w ∈ ws, keySeed.toNat + 32 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ keySeed.toNat)
    (h : transferTokensSigned tp src mint dst auth amt dec tag keySeed bump t = .ok u s') :
    Moved s s' src mint dst auth amt ∧ Frame t s' s.stackSp [(src + 152, 8), (dst + 152, 8)] ∧
    (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
      ¬ cs (bytesAt s.mem (auth + 8) 32) →
      createProgramAddress [tagBytes tag, bytesAt s.mem keySeed 32, ⟨#[bump]⟩] pid =
        some (bytesAt s.mem (auth + 8) 32)) ∧
    s'.stackSp.toNat + 448 = t.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler := by
  have hs1 := hsrc.1; have hs2 := hsrc.2; have hd1 := hdst.1; have hd2 := hdst.2
  have ha1 := hauth.1; have ha2 := hauth.2; have hk1 := hks.1; have hk2 := hks.2
  have e80 : (src + 80).toNat = src.toNat + 80 := by addr
  have e80' : (dst + 80).toNat = dst.toNat + 80 := by addr
  have ea : (auth + 8).toNat = auth.toNat + 8 := by addr
  obtain ⟨hmv, hpda, hsp2, hh2⟩ := transferTokensSigned_ok (P := fun _ _ _ => True) hsp (htp.mono hsp')
    (hsrc.mono hsp') (hmint.mono hsp') (hdst.mono hsp') (hauth.mono hsp') (hks.mono hsp') (hh ▸ hT)
    (by unfold Apart; refine ⟨?_, ?_, ?_⟩ <;> addr)
    (by rw [hf.read64 (by omega) (by omega) (csrc.sub (by omega) (by omega)),
          hf.read64 (by omega) (by omega) (cdst.sub (by omega) (by omega))]; exact hmax)
    (fun _ _ => trivial) h
  refine ⟨moved_back hf hsrc hmint hdst hauth csrc cmint cdst cauth hmv,
    (frame_of_moved hmv hs2 hd2).weaken hsp' (fun _ hw => hw), fun cs pid hA hns => ?_, ?_, hh2.trans hh⟩
  · have eb : bytesAt t.mem (auth + 8) 32 = bytesAt s.mem (auth + 8) 32 :=
      hf.bytesAt (by omega) (by omega) (cauth.sub (by omega) (by omega))
    have ek : bytesAt t.mem keySeed 32 = bytesAt s.mem keySeed 32 := hf.bytesAt (by omega) (by omega) cks
    have := hpda cs pid (hh ▸ hA) (eb ▸ hns)
    rwa [eb, ek] at this
  · rw [hsp2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
    simp; omega

end

end LeanFarms
