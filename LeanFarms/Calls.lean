import LeanFarms.Mem
import FarmSafety.Chain

/-!
# The token transfers, told of the state an instruction began in

An instruction checks and reads (changing nothing), computes (taking some stack), stores its new records, and
last calls the token program. Kit's theorems speak of the state the call was made in; `transfer_frame` and
`transferSigned_frame` carry them back to the state `s` the instruction began in, across the stack taken and the
records stored in between (`ws`), which lie apart from the accounts the call names.
-/

namespace LeanFarms

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math FarmSafety

/-! ## The allow-list, read from memory -/

theorem u16At_view (s : SvmState) (d o : UInt64) : u16At (fun i => s.mem (d + i)) o = s.readU16 (d + o) := by
  unfold u16At SvmState.readU16; simp only [UInt64.add_assoc]

theorem u16_toUInt64_le (x : UInt16) : x.toUInt64.toNat ≤ 65535 := by
  have := x.toNat_lt; simp only [UInt16.toNat_toUInt64]; omega

/-- The allow-list reads only the bytes from where it starts to the length. -/
theorem extsAllowed_congr_from {d d' : UInt64 → UInt8} {len : UInt64} {lo : Nat}
    (h : ∀ i : UInt64, lo ≤ i.toNat → i < len → d i = d' i) :
    ∀ (n : Nat) (off : UInt64), lo ≤ off.toNat → off.toNat + n * 65539 < 2 ^ 63 →
      extsAllowed d len n off = extsAllowed d' len n off := by
  intro n
  induction n with
  | zero => intro off _ _; rfl
  | succ n ih =>
    intro off hlo hb
    unfold extsAllowed
    by_cases hlt : len < off + 4
    · simp only [hlt, ite_true]
    · have e4 : (off + 4).toNat = off.toNat + 4 := by rw [UInt64.toNat_add]; simp; omega
      have hle : off.toNat + 4 ≤ len.toNat := by
        have := (Nat.not_lt.mp (fun hh => hlt (UInt64.lt_iff_toNat_lt.mpr hh))); omega
      have b : ∀ k : UInt64, k.toNat < 4 → d (off + k) = d' (off + k) := fun k hk =>
        h _ (by rw [UInt64.toNat_add]; omega) (UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_add]; omega))
      have u0 : u16At d off = u16At d' off := by
        unfold u16At SvmState.readU16
        have b0 := b 0 (by decide); rw [UInt64.add_zero] at b0
        simp only [b0, b 1 (by decide)]
      have u2 : u16At d (off + 2) = u16At d' (off + 2) := by
        unfold u16At SvmState.readU16
        have b3 := b 3 (by decide)
        simp only [UInt64.add_assoc, UInt64.reduceAdd, b 2 (by decide), b3]
      have hl := u16_toUInt64_le (u16At d' (off + 2))
      rw [u0, u2, ih _ (by rw [UInt64.toNat_add, e4]; omega) (by rw [UInt64.toNat_add, e4]; omega)]

/-- The allow-list reads only the bytes below the length. -/
theorem extsAllowed_congr {d d' : UInt64 → UInt8} {len : UInt64} (h : ∀ i : UInt64, i < len → d i = d' i) :
    ∀ (n : Nat) (off : UInt64), off.toNat + n * 65539 < 2 ^ 63 →
      extsAllowed d len n off = extsAllowed d' len n off :=
  fun n off hb => extsAllowed_congr_from (lo := 0) (fun i _ hi => h i hi) n off (Nat.zero_le _) hb

/-- An account shorter than 170 bytes lists no extension: it is allowed. -/
theorem Mint2022Ok.short {d : UInt64 → UInt8} {len : UInt64} (h : len.toNat < 170) : Mint2022Ok d len := by
  unfold Mint2022Ok extsAllowed
  have : len < 166 + 4 := UInt64.lt_iff_toNat_lt.mpr h
  simp only [this, ite_true]

/-- The allow-list reads only the bytes from 166 on. -/
theorem Mint2022Ok.congr_from {d d' : UInt64 → UInt8} {len : UInt64}
    (h : ∀ i : UInt64, 166 ≤ i.toNat → i < len → d i = d' i) (hp : Mint2022Ok d len) : Mint2022Ok d' len := by
  unfold Mint2022Ok at hp ⊢
  rw [← extsAllowed_congr_from h 8 166 (by decide) (by decide)]; exact hp

theorem Mint2022Ok.congr {d d' : UInt64 → UInt8} {len : UInt64} (h : ∀ i : UInt64, i < len → d i = d' i)
    (hp : Mint2022Ok d len) : Mint2022Ok d' len := by
  unfold Mint2022Ok at hp ⊢; rw [← extsAllowed_congr h 8 166 (by decide)]; exact hp

theorem MintLayout2022.congr {d d' : UInt64 → UInt8} {len : UInt64} (h : ∀ i : UInt64, i < len → d i = d' i)
    (hp : MintLayout2022 d len) : MintLayout2022 d' len := by
  rcases hp with e | ⟨e1, e2, e3, e4⟩
  · exact Or.inl e
  · refine Or.inr ⟨e1, e2, fun k h1 h2 => ?_, ?_⟩
    · have hk : k.toUInt64 < len := UInt64.lt_iff_toNat_lt.mpr (by
        have := UInt64.lt_iff_toNat_lt.mp e1
        rw [show k.toUInt64.toNat = k from by rw [UInt64.toNat_ofNat']; omega]
        exact Nat.lt_trans h1 this)
      rw [← h _ hk]; exact e3 k h1 h2
    · rw [← h 165 e1]; exact e4

theorem Plain.congr {p : Prop} {d d' : UInt64 → UInt8} {len : UInt64} (h : ∀ i : UInt64, i < len → d i = d' i)
    (hp : Plain p d len) : Plain p d' len := by
  rcases hp with e | ⟨e0, e1, e2, e3⟩
  · exact Or.inl e
  · have h' : ∀ i : UInt64, i < 170 → d i = d' i := fun i hi => h i (e1 ▸ hi)
    refine Or.inr ⟨e0, e1, ?_, ?_⟩
    · rw [← h' 165 (by decide)]; exact e2
    · rw [← e3]
      unfold SvmState.readU32
      simp only [UInt64.reduceAdd, h' 166 (by decide), h' 167 (by decide), h' 168 (by decide), h' 169 (by decide)]

theorem Plain.le {p : Prop} {d : UInt64 → UInt8} {len : UInt64} (hp : Plain p d len) :
    165 ≤ len.toNat ∧ len.toNat ≤ 170 := by
  rcases hp with e | ⟨-, e, -⟩ <;> rw [e] <;> decide

/-- The token program at `tp` and the mint a transfer names: SPL Token or Token-2022, and a mint whose extensions
are all allowed (an SPL Token mint lists none). What `checkToken` establishes. -/
def TokOk (s : SvmState) (tp mint : AccountView) : Prop :=
  (key s (tp + 8) = tokenProgramKey ∨ key s (tp + 8) = token2022Key) ∧
  Mint2022Ok (fun i => s.mem (mint + 88 + i)) (s.readU64 (mint + 80))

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

/-- What `checkToken` established in the state `s`, at the state `t` the call is made in: the token program's key,
and under Token-2022 the allow-list of the mint's data in every memory that agrees with `t` above the stack. -/
theorem tokOk_at_call (hf : Frame s t s.stackSp ws) (hsp' : t.stackSp.toNat ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint)
    (ctp : Clear tp ws) (cmint : Clear mint ws)
    (hlen : (s.readU64 (mint + 80)).toNat ≤ 10485760)
    (cdata : ∀ w ∈ ws, mint.toNat + 88 + (s.readU64 (mint + 80)).toNat ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ mint.toNat)
    (hok : TokOk s tp mint) :
    (key t (tp + 8) = tokenProgramKey ∨ key t (tp + 8) = token2022Key) ∧
    (∀ m : Mem, (∀ x : UInt64, t.stackSp.toNat ≤ x.toNat → m x = t.mem x) →
      Mint2022Ok (fun i => m (mint + 88 + i)) (t.readU64 (mint + 80))) := by
  obtain ⟨ht1, ht2⟩ := htp; obtain ⟨hm1, hm2⟩ := hmint
  have et : (tp + 8).toNat = tp.toNat + 8 := by addr
  have em : (mint + 80).toNat = mint.toNat + 80 := by addr
  have ek : key t (tp + 8) = key s (tp + 8) := hf.key (by omega) (by omega) (ctp.sub (by omega) (by omega))
  have el : t.readU64 (mint + 80) = s.readU64 (mint + 80) := hf.read64 (by omega) (by omega) (cmint.sub (by omega) (by omega))
  rw [ek, el]
  refine ⟨hok.1, fun m hm => ?_⟩
  have hall := hok.2
  unfold Mint2022Ok at hall ⊢
  rw [← hall]
  refine extsAllowed_congr (fun i hi => ?_) 8 166 (by decide)
  have hi' : i.toNat < (s.readU64 (mint + 80)).toNat := UInt64.lt_iff_toNat_lt.mp hi
  have ex : (mint + 88 + i).toNat = mint.toNat + 88 + i.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  rw [hm _ (by omega)]
  exact hf _ (by omega) (fun w hw => by have := cdata w hw; omega)

/-- What `checkToken` established holds on in a state that differs by stack taken and ranges stored elsewhere. -/
theorem TokOk.frame (hf : Frame s t s.stackSp ws) (hsp' : t.stackSp.toNat ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint)
    (ctp : Clear tp ws) (cmint : Clear mint ws)
    (hlen : (s.readU64 (mint + 80)).toNat ≤ 10485760)
    (cdata : ∀ w ∈ ws, mint.toNat + 88 + (s.readU64 (mint + 80)).toNat ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ mint.toNat)
    (hok : TokOk s tp mint) : TokOk t tp mint := by
  obtain ⟨hk, hP⟩ := tokOk_at_call hf hsp' htp hmint ctp cmint hlen cdata hok
  exact ⟨hk, hP t.mem (fun _ _ => rfl)⟩

/-- `tokenTransferChecked`, after `checkToken`, made in a state `t` that differs from `s` by stack taken and the
ranges `ws` stored. -/
theorem transfer_frame
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey) (hT2 : TransferChecked2022Spec s.cpiHandler)
    (hok : TokOk s tp mint)
    (hh : t.cpiHandler = s.cpiHandler) (hsp : 376 ≤ t.stackSp.toNat) (hsp' : t.stackSp.toNat ≤ s.stackSp.toNat)
    (hf : Frame s t s.stackSp ws)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp src) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dst) (hauth : AboveStack s.stackSp auth)
    (hap : src.toNat + 10336 ≤ dst.toNat ∨ dst.toNat + 10336 ≤ src.toNat)
    (hmax : s.readU64 (src + 80) ≤ 10485760 ∧ s.readU64 (dst + 80) ≤ 10485760)
    (csrc : Clear src ws) (cmint : Clear mint ws) (cdst : Clear dst ws) (cauth : Clear auth ws) (ctp : Clear tp ws)
    (hlen : (s.readU64 (mint + 80)).toNat ≤ 10485760)
    (cdata : ∀ w ∈ ws, mint.toNat + 88 + (s.readU64 (mint + 80)).toNat ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ mint.toNat)
    (h : tokenTransferChecked tp src mint dst auth amt dec t = .ok u s') :
    Moved s s' src mint dst auth amt ∧ Frame t s' s.stackSp [(src + 152, 8), (dst + 152, 8)] ∧
    s'.stackSp.toNat + 376 = t.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler := by
  have hs1 := hsrc.1; have hs2 := hsrc.2; have hd1 := hdst.1; have hd2 := hdst.2
  have e80 : (src + 80).toNat = src.toNat + 80 := by addr
  have e80' : (dst + 80).toNat = dst.toNat + 80 := by addr
  obtain ⟨hk, hP2⟩ := tokOk_at_call hf hsp' htp hmint ctp cmint hlen cdata hok
  have hap' : Apart (src + 152) (dst + 152) := by unfold Apart; refine ⟨?_, ?_, ?_⟩ <;> addr
  have hmax' : t.readU64 (src + 80) ≤ 10485760 ∧ t.readU64 (dst + 80) ≤ 10485760 := by
    rw [hf.read64 (by omega) (by omega) (csrc.sub (by omega) (by omega)),
      hf.read64 (by omega) (by omega) (cdst.sub (by omega) (by omega))]; exact hmax
  have key : TokenMoved t s' (t.stackSp - 376) t.stackSp src mint dst auth amt dec ∧
      s'.stackSp = t.stackSp - 376 ∧ s'.cpiHandler = t.cpiHandler := by
    rcases hk with hk | hk
    · exact tokenTransferChecked_ok (P := fun _ _ _ => True) hsp (htp.mono hsp') (hsrc.mono hsp')
        (hmint.mono hsp') (hdst.mono hsp') (hauth.mono hsp') (hh ▸ hT) hk hap' hmax' (fun _ _ => trivial) h
    · exact tokenTransferChecked_ok hsp (htp.mono hsp') (hsrc.mono hsp') (hmint.mono hsp') (hdst.mono hsp')
        (hauth.mono hsp') (hh ▸ hT2) hk hap' hmax' hP2 h
  obtain ⟨hmv, hsp2, hh2⟩ := key
  refine ⟨moved_back hf hsrc hmint hdst hauth csrc cmint cdst cauth hmv,
    (frame_of_moved hmv hs2 hd2).weaken hsp' (fun _ hw => hw), ?_, hh2.trans hh⟩
  rw [hsp2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
  simp; omega

/-- `tokenTransferCheckedSigned`, the same; and, under Agave's signer rule, unless the caller holds the authority's
signature, the authority is the address the seeds `[tag, key at keySeed, bump]` derive with the program's id. -/
theorem transferSigned_frame {tag : UInt32} {keySeed : Ptr} {bump : UInt8}
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey) (hT2 : TransferChecked2022Spec s.cpiHandler)
    (hok : TokOk s tp mint)
    (hh : t.cpiHandler = s.cpiHandler) (hsp : 448 ≤ t.stackSp.toNat) (hsp' : t.stackSp.toNat ≤ s.stackSp.toNat)
    (hf : Frame s t s.stackSp ws)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp src) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dst) (hauth : AboveStack s.stackSp auth) (hks : AboveStack s.stackSp keySeed)
    (hap : src.toNat + 10336 ≤ dst.toNat ∨ dst.toNat + 10336 ≤ src.toNat)
    (hmax : s.readU64 (src + 80) ≤ 10485760 ∧ s.readU64 (dst + 80) ≤ 10485760)
    (csrc : Clear src ws) (cmint : Clear mint ws) (cdst : Clear dst ws) (cauth : Clear auth ws) (ctp : Clear tp ws)
    (cks : ∀ w ∈ ws, keySeed.toNat + 32 ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ keySeed.toNat)
    (hlen : (s.readU64 (mint + 80)).toNat ≤ 10485760)
    (cdata : ∀ w ∈ ws, mint.toNat + 88 + (s.readU64 (mint + 80)).toNat ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ mint.toNat)
    (h : tokenTransferCheckedSigned tp src mint dst auth amt dec tag keySeed bump t = .ok u s') :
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
  obtain ⟨hk, hP2⟩ := tokOk_at_call hf hsp' htp hmint ctp cmint hlen cdata hok
  have hap' : Apart (src + 152) (dst + 152) := by unfold Apart; refine ⟨?_, ?_, ?_⟩ <;> addr
  have hmax' : t.readU64 (src + 80) ≤ 10485760 ∧ t.readU64 (dst + 80) ≤ 10485760 := by
    rw [hf.read64 (by omega) (by omega) (csrc.sub (by omega) (by omega)),
      hf.read64 (by omega) (by omega) (cdst.sub (by omega) (by omega))]; exact hmax
  have key : TokenMoved t s' (t.stackSp - 448) t.stackSp src mint dst auth amt dec ∧
      (∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners t.cpiHandler cs progId →
        ¬ cs (bytesAt t.mem (auth + 8) 32) →
        createProgramAddress [tagBytes tag, bytesAt t.mem keySeed 32, ⟨#[bump]⟩] progId =
          some (bytesAt t.mem (auth + 8) 32)) ∧
      s'.stackSp = t.stackSp - 448 ∧ s'.cpiHandler = t.cpiHandler := by
    rcases hk with hk | hk
    · exact tokenTransferCheckedSigned_ok (P := fun _ _ _ => True) hsp (htp.mono hsp') (hsrc.mono hsp')
        (hmint.mono hsp') (hdst.mono hsp') (hauth.mono hsp') (hks.mono hsp') (hh ▸ hT) hk hap' hmax'
        (fun _ _ => trivial) h
    · exact tokenTransferCheckedSigned_ok hsp (htp.mono hsp') (hsrc.mono hsp') (hmint.mono hsp')
        (hdst.mono hsp') (hauth.mono hsp') (hks.mono hsp') (hh ▸ hT2) hk hap' hmax' hP2 h
  obtain ⟨hmv, hpda, hsp2, hh2⟩ := key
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
