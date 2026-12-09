import FarmSafety
import LeanFarms.Entry

/-!
# From the machine to the chain

The instruction theorems speak of a machine's memory: words (`readU64`) and keys as four words (`Kit.key`). The
standard speaks of a chain's accounts: byte strings (`bytesAt`). This file relates the two, and reads an account's
fields through `Loads` and `Stores`.
-/

namespace LeanFarms

open LeanSVM Kit FarmSafety

/-! ## Words and bytes -/

theorem bytesAt_eq_iff {m m' : Mem} {a a' : UInt64} {n : Nat} :
    bytesAt m a n = bytesAt m' a' n ↔ ∀ i < n, m (a + i.toUInt64) = m' (a' + i.toUInt64) := by
  unfold bytesAt
  constructor
  · intro h i hi
    have h1 : ((List.range n).map fun i => m (a + i.toUInt64)) = ((List.range n).map fun i => m' (a' + i.toUInt64)) := by
      have := congrArg (fun b : ByteArray => b.data.toList) h
      simpa using this
    exact List.map_inj_left.mp h1 i (List.mem_range.mpr hi)
  · intro h
    congr 2
    exact List.map_inj_left.mpr fun i hi => h i (List.mem_range.mp hi)

/-- Two equal words have equal bytes. -/
theorem mem_of_readU64_eq {s t : SvmState} {p q : UInt64} (h : s.readU64 p = t.readU64 q) (j : Nat) (hj : j < 8) :
    s.mem (p + j.toUInt64) = t.mem (q + j.toUInt64) := by
  have hN := congrArg UInt64.toNat h
  rw [readU64_toNat, readU32_toNat, readU32_toNat, readU64_toNat, readU32_toNat, readU32_toNat] at hN
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at hN
  have a0 := (s.mem p).toNat_lt; have a1 := (s.mem (p + 1)).toNat_lt; have a2 := (s.mem (p + 2)).toNat_lt
  have a3 := (s.mem (p + 3)).toNat_lt; have a4 := (s.mem (p + 4)).toNat_lt; have a5 := (s.mem (p + 5)).toNat_lt
  have a6 := (s.mem (p + 6)).toNat_lt; have a7 := (s.mem (p + 7)).toNat_lt
  have b0 := (t.mem q).toNat_lt; have b1 := (t.mem (q + 1)).toNat_lt; have b2 := (t.mem (q + 2)).toNat_lt
  have b3 := (t.mem (q + 3)).toNat_lt; have b4 := (t.mem (q + 4)).toNat_lt; have b5 := (t.mem (q + 5)).toNat_lt
  have b6 := (t.mem (q + 6)).toNat_lt; have b7 := (t.mem (q + 7)).toNat_lt
  match j, hj with
  | 0, _ => show s.mem (p + 0) = t.mem (q + 0); rw [UInt64.add_zero, UInt64.add_zero]; exact UInt8.toNat_inj.mp (by omega)
  | 1, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 1)).toNat = (t.mem (q + 1)).toNat; omega)
  | 2, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 2)).toNat = (t.mem (q + 2)).toNat; omega)
  | 3, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 3)).toNat = (t.mem (q + 3)).toNat; omega)
  | 4, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 4)).toNat = (t.mem (q + 4)).toNat; omega)
  | 5, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 5)).toNat = (t.mem (q + 5)).toNat; omega)
  | 6, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 6)).toNat = (t.mem (q + 6)).toNat; omega)
  | 7, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 7)).toNat = (t.mem (q + 7)).toNat; omega)

/-- A word that is a byte widened has that byte first. -/
theorem mem_of_readU64_byte {s : SvmState} {p : UInt64} {b : UInt8} (h : s.readU64 p = b.toUInt64) : s.mem p = b := by
  have hN := congrArg UInt64.toNat h
  rw [readU64_toNat, readU32_toNat, readU32_toNat, UInt8.toNat_toUInt64] at hN
  have a0 := (s.mem p).toNat_lt; have hb := b.toNat_lt
  exact UInt8.toNat_inj.mp (by omega)

/-- Two words with equal bytes are equal. -/
theorem readU64_eq_of_mem {s t : SvmState} {p q : UInt64}
    (h : ∀ j < 8, s.mem (p + j.toUInt64) = t.mem (q + j.toUInt64)) : s.readU64 p = t.readU64 q := by
  unfold SvmState.readU64 SvmState.readU32
  have e0 := h 0 (by decide); have e1 := h 1 (by decide); have e2 := h 2 (by decide); have e3 := h 3 (by decide)
  have e4 := h 4 (by decide); have e5 := h 5 (by decide); have e6 := h 6 (by decide); have e7 := h 7 (by decide)
  have z : (0 : Nat).toUInt64 = 0 := rfl
  rw [z, UInt64.add_zero, UInt64.add_zero] at e0
  have c1 : (1 : Nat).toUInt64 = 1 := rfl; have c2 : (2 : Nat).toUInt64 = 2 := rfl
  have c3 : (3 : Nat).toUInt64 = 3 := rfl; have c4 : (4 : Nat).toUInt64 = 4 := rfl
  have c5 : (5 : Nat).toUInt64 = 5 := rfl; have c6 : (6 : Nat).toUInt64 = 6 := rfl
  have c7 : (7 : Nat).toUInt64 = 7 := rfl
  rw [c1] at e1; rw [c2] at e2; rw [c3] at e3; rw [c4] at e4; rw [c5] at e5; rw [c6] at e6; rw [c7] at e7
  simp only [UInt64.add_assoc, UInt64.reduceAdd, e0, e1, e2, e3, e4, e5, e6, e7]

theorem readU32_eq_of_mem {s t : SvmState} {p q : UInt64}
    (h : ∀ j < 4, s.mem (p + j.toUInt64) = t.mem (q + j.toUInt64)) : s.readU32 p = t.readU32 q := by
  unfold SvmState.readU32
  have e0 := h 0 (by decide); have e1 := h 1 (by decide); have e2 := h 2 (by decide); have e3 := h 3 (by decide)
  have z : (0 : Nat).toUInt64 = 0 := rfl
  rw [z, UInt64.add_zero, UInt64.add_zero] at e0
  have c1 : (1 : Nat).toUInt64 = 1 := rfl; have c2 : (2 : Nat).toUInt64 = 2 := rfl
  have c3 : (3 : Nat).toUInt64 = 3 := rfl
  rw [c1] at e1; rw [c2] at e2; rw [c3] at e3
  simp only [e0, e1, e2, e3]

/-- A key as four words is the same information as its 32 bytes. -/
theorem key_eq_iff {s t : SvmState} {p q : UInt64} : Kit.key s p = Kit.key t q ↔ bytesAt s.mem p 32 = bytesAt t.mem q 32 := by
  rw [bytesAt_eq_iff]
  have split : ∀ (x : UInt64) (w r : Nat), x + (8 * w + r).toUInt64 = x + (8 * w).toUInt64 + r.toUInt64 := fun x w r => by
    show x + UInt64.ofNat (8 * w + r) = x + UInt64.ofNat (8 * w) + UInt64.ofNat r
    rw [UInt64.ofNat_add, UInt64.add_assoc]
  constructor
  · intro h i hi
    unfold Kit.key at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    have hi' : i = 8 * (i / 8) + i % 8 := by omega
    rw [hi', split, split]
    have hr : i % 8 < 8 := by omega
    have c0 : (8 * 0 : Nat).toUInt64 = 0 := rfl
    have c1 : (8 * 1 : Nat).toUInt64 = 8 := rfl
    have c2 : (8 * 2 : Nat).toUInt64 = 16 := rfl
    have c3 : (8 * 3 : Nat).toUInt64 = 24 := rfl
    rcases (show i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 from by omega) with e | e | e | e
    · rw [e, c0, UInt64.add_zero, UInt64.add_zero]; exact mem_of_readU64_eq h0 _ hr
    · rw [e, c1]; exact mem_of_readU64_eq h1 _ hr
    · rw [e, c2]; exact mem_of_readU64_eq h2 _ hr
    · rw [e, c3]; exact mem_of_readU64_eq h3 _ hr
  · intro h
    have w : ∀ k < 4, s.readU64 (p + (8 * k).toUInt64) = t.readU64 (q + (8 * k).toUInt64) := fun k hk =>
      readU64_eq_of_mem fun j hj => by rw [← split, ← split]; exact h _ (by omega)
    have w0 := w 0 (by decide); have w1 := w 1 (by decide); have w2 := w 2 (by decide); have w3 := w 3 (by decide)
    have c0 : (8 * 0 : Nat).toUInt64 = 0 := rfl
    have c1 : (8 * 1 : Nat).toUInt64 = 8 := rfl
    have c2 : (8 * 2 : Nat).toUInt64 = 16 := rfl
    have c3 : (8 * 3 : Nat).toUInt64 = 24 := rfl
    rw [c0, UInt64.add_zero, UInt64.add_zero] at w0
    rw [c1] at w1; rw [c2] at w2; rw [c3] at w3
    unfold Kit.key
    simp only [Prod.mk.injEq]
    exact ⟨w0, w1, w2, w3⟩

/-- The SPL Token program's id, as the four words lean-svm compares with, is `tokenProgramId`. -/
theorem tokenProgram_key_iff {s : SvmState} {p : UInt64} :
    Kit.key s p = tokenProgramKey ↔ bytesAt s.mem p 32 = tokenProgramId := by
  let t : SvmState := { mem := fun a => tokenProgramId.data[a.toNat]! }
  have hk : Kit.key t 0 = tokenProgramKey := by decide
  have hb : bytesAt t.mem 0 32 = tokenProgramId := by decide
  rw [← hk, ← hb]
  exact key_eq_iff

/-- The Token-2022 program's id, as the four words lean-svm compares with, is `token2022ProgramId`. -/
theorem token2022_key_iff {s : SvmState} {p : UInt64} :
    Kit.key s p = token2022Key ↔ bytesAt s.mem p 32 = token2022ProgramId := by
  let t : SvmState := { mem := fun a => token2022ProgramId.data[a.toNat]! }
  have hk : Kit.key t 0 = token2022Key := by decide
  have hb : bytesAt t.mem 0 32 = token2022ProgramId := by decide
  rw [← hk, ← hb]
  exact key_eq_iff

/-! ## Reading an account -/

theorem _root_.FarmSafety.Account.Same.symm {a b : Account} (h : a.Same b) : b.Same a :=
  ⟨h.1.symm, h.2.1.symm, fun i hi => (h.2.2 i (h.2.1 ▸ hi)).symm⟩

theorem _root_.FarmSafety.Account.Same.trans {a b c : Account} (h1 : a.Same b) (h2 : b.Same c) : a.Same c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun i hi => (h1.2.2 i hi).trans (h2.2.2 i (h1.2.1 ▸ hi))⟩

theorem _root_.FarmSafety.Account.Same.refl (a : Account) : a.Same a := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem _root_.FarmSafety.Account.Same.byte {a b : Account} (h : a.Same b) {o : UInt64} {j n : Nat} (ho : o.toNat + n ≤ a.len.toNat)
    (hj : j < n) : a.data (o + j.toUInt64) = b.data (o + j.toUInt64) :=
  h.2.2 _ (UInt64.lt_iff_toNat_lt.mpr (by
    have := a.len.toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega))

theorem _root_.FarmSafety.Account.Same.u64 {a b : Account} (h : a.Same b) {o : UInt64} (ho : o.toNat + 8 ≤ a.len.toNat) : a.u64 o = b.u64 o :=
  readU64_eq_of_mem (s := { mem := a.data }) (t := { mem := b.data }) fun _ hj => h.byte ho hj

theorem _root_.FarmSafety.Account.Same.u32 {a b : Account} (h : a.Same b) {o : UInt64} (ho : o.toNat + 4 ≤ a.len.toNat) : a.u32 o = b.u32 o :=
  readU32_eq_of_mem (s := { mem := a.data }) (t := { mem := b.data }) fun _ hj => h.byte ho hj

theorem _root_.FarmSafety.Account.Same.u8 {a b : Account} (h : a.Same b) {o : UInt64} (ho : o.toNat + 1 ≤ a.len.toNat) : a.u8 o = b.u8 o := by
  have := h.byte (j := 0) ho (by decide)
  have z : (0 : Nat).toUInt64 = 0 := rfl
  rwa [z, UInt64.add_zero] at this

theorem _root_.FarmSafety.Account.Same.key {a b : Account} (h : a.Same b) {o : UInt64} (ho : o.toNat + 32 ≤ a.len.toNat) : a.key o = b.key o :=
  bytesAt_eq_iff.mpr fun _ hj => h.byte ho hj

theorem view_u64 (s : SvmState) (a o : UInt64) : (view s a).u64 o = s.readU64 (a + 88 + o) :=
  readU64_eq_of_mem (s := { mem := (view s a).data }) fun j _ => by
    show s.mem (a + 88 + (o + j.toUInt64)) = _; rw [UInt64.add_assoc (a + 88)]

theorem view_u32 (s : SvmState) (a o : UInt64) : (view s a).u32 o = s.readU32 (a + 88 + o) :=
  readU32_eq_of_mem (s := { mem := (view s a).data }) fun j _ => by
    show s.mem (a + 88 + (o + j.toUInt64)) = _; rw [UInt64.add_assoc (a + 88)]

theorem view_u8 (s : SvmState) (a o : UInt64) : (view s a).u8 o = s.mem (a + 88 + o) := rfl

theorem view_key (s : SvmState) (a o : UInt64) : (view s a).key o = bytesAt s.mem (a + 88 + o) 32 :=
  bytesAt_eq_iff.mpr fun j _ => by
    show s.mem (a + 88 + (o + j.toUInt64)) = _; rw [UInt64.add_assoc (a + 88)]

/-! ## Where the runtime puts the accounts -/

theorem entry_zero (s : SvmState) : entry s 0 = 0x400000008 := rfl

theorem entry_succ (s : SvmState) (i : Nat) : entry s (i + 1) = Spec.nextAcc s (entry s i) := Spec.skipV_succ' s i _

theorem entry_region {s : SvmState} (hl : Spec.InputLaidOut s) {i : Nat} (hi : i ≤ count s) :
    0x400000000 ≤ (entry s i).toNat ∧ (entry s i).toNat + 2 ^ 24 < 2 ^ 64 := (hl.2 i hi).1

theorem entry_len {s : SvmState} (hl : Spec.InputLaidOut s) {i : Nat} (hi : Full s i) :
    (s.readU64 (entry s i + 80)).toNat ≤ 10485760 := (hl.2 i (Nat.le_of_lt hi.1)).2 hi.1 hi.2

/-- An account in full ends, with the room the runtime leaves after it, before the next entry. -/
theorem entry_gap {s : SvmState} (hl : Spec.InputLaidOut s) {i : Nat} (hi : Full s i) :
    (entry s i).toNat + (s.readU64 (entry s i + 80)).toNat + 10336 ≤ (entry s (i + 1)).toNat := by
  rw [entry_succ]
  exact Spec.next_gap (hl.2 i (Nat.le_of_lt hi.1)).1 hi.2 (entry_len hl hi)

theorem entry_step {s : SvmState} (hl : Spec.InputLaidOut s) {i : Nat} (hi : i < count s) :
    (entry s i).toNat + 8 ≤ (entry s (i + 1)).toNat := by
  rw [entry_succ]
  exact Spec.next_ge (hl.2 i (Nat.le_of_lt hi)).1 ((hl.2 i (Nat.le_of_lt hi)).2 hi)

theorem entry_mono {s : SvmState} (hl : Spec.InputLaidOut s) {i : Nat} :
    ∀ j, i ≤ j → j ≤ count s → (entry s i).toNat ≤ (entry s j).toNat := by
  intro j
  induction j with
  | zero => intro h _; have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    intro h hj
    rcases Nat.eq_or_lt_of_le h with e | hlt
    · subst e; exact Nat.le_refl _
    · have := ih (by omega) (by omega)
      have := entry_step hl (i := j) (by omega)
      omega

/-- Two accounts in full: the later entry begins after the earlier account's data and the room after it. -/
theorem entry_apart {s : SvmState} (hl : Spec.InputLaidOut s) {i j : Nat} (hij : i < j) (hj : j ≤ count s)
    (hi : Full s i) :
    (entry s i).toNat + (s.readU64 (entry s i + 80)).toNat + 10336 ≤ (entry s j).toNat := by
  have h1 := entry_gap hl hi
  have h2 := entry_mono hl (i := i + 1) j (by omega) hj
  omega

/-- `Layout` holds of the first eight accounts of a machine the runtime set up, when they are accounts in full. -/
theorem layout_of_machine {s : SvmState} {pid : Key} (hm : Machine s pid) (hf : ∀ i < 8, Full s i) :
    Layout s (entry s 0) (entry s 1) (entry s 2) (entry s 3) (entry s 4) (entry s 5) (entry s 6) (entry s 7) := by
  have hl := hm.laid
  have h8 : 8 ≤ count s := (hf 7 (by decide)).1
  have g := fun i (hi : i < 8) => entry_gap hl (hf i hi)
  have r7 := entry_region hl (i := 7) (by omega)
  have l := fun i (hi : i < 8) => entry_len hl (hf i hi)
  refine ⟨by rw [hm.stack]; decide, by rw [hm.stack, entry_zero]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r7.2, ?_, ?_, ?_, ?_⟩
  · have : (entry s 0).toNat + _ + 10336 ≤ (entry s 1).toNat := g 0 (by decide)
    omega
  · have : (entry s 1).toNat + _ + 10336 ≤ (entry s 2).toNat := g 1 (by decide)
    omega
  · have : (entry s 2).toNat + _ + 10336 ≤ (entry s 3).toNat := g 2 (by decide)
    omega
  · have : (entry s 3).toNat + _ + 10336 ≤ (entry s 4).toNat := g 3 (by decide)
    omega
  · have : (entry s 4).toNat + _ + 10336 ≤ (entry s 5).toNat := g 4 (by decide)
    omega
  · have : (entry s 5).toNat + _ + 10336 ≤ (entry s 6).toNat := g 5 (by decide)
    omega
  · have : (entry s 6).toNat + _ + 10336 ≤ (entry s 7).toNat := g 6 (by decide)
    omega
  · exact UInt64.le_iff_toNat_le.mpr (l 2 (by decide))
  · exact UInt64.le_iff_toNat_le.mpr (l 3 (by decide))
  · exact UInt64.le_iff_toNat_le.mpr (l 4 (by decide))
  · exact UInt64.le_iff_toNat_le.mpr (l 5 (by decide))

/-- What `parseStrict8` returns on the runtime's input: the first eight entries, all accounts in full, the
instruction data, and where the program id is. -/
theorem parse8_entries {s s' : SvmState} {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (h : Input.parseStrict8 Spec.inputStart Err.invalidAccountData s = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ix, pid) s') :
    (∀ i < 8, Full s i) ∧ a0 = entry s 0 ∧ a1 = entry s 1 ∧ a2 = entry s 2 ∧ a3 = entry s 3 ∧ a4 = entry s 4 ∧
    a5 = entry s 5 ∧ a6 = entry s 6 ∧ a7 = entry s 7 ∧ ix.ptr = dataPtr s ∧ ix.len = dataLen s ∧
    pid = dataPtr s + dataLen s := by
  obtain ⟨-, hn, m0, m1, m2, m3, m4, m5, m6, m7⟩ := Input.parseStrict8_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have hn' : 8 ≤ count s := by
    have := UInt64.le_iff_toNat_le.mp hn; exact this
  unfold Input.parseStrict8 at h
  obtain ⟨⟨b0, b1, b2, b3, b4, b5, b6, b7, ix', pid'⟩, s1, hp, h⟩ := bind_ok h
  unfold Input.parse8 Input.numAccounts Input.firstAccount at hp
  replace hp := load64_ok hp
  obtain ⟨_, s2, h2, hp⟩ := bind_ok hp; obtain ⟨-, hs⟩ := require_ok h2; rw [hs] at hp
  simp only [bind_apply, Spec.nextCursor_eq, Spec.skipAccounts_eq', rawLoadU64_apply, pure_apply,
    SvmStep.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := hp
  have hd : ∀ {β : Type} {acc : AccountView} {f : Unit → SolanaM β} {t t' : SvmState} {b : β},
      (AccountView.requireNonDup acc Err.invalidAccountData >>= f) t = .ok b t' → f () t = .ok b t' := by
    intro β acc f t t' b hh
    obtain ⟨_, t1, e1, e2⟩ := bind_ok hh
    obtain ⟨-, rfl⟩ := (AccountView.requireNonDup_ok_iff acc _ t t1).mp e1
    exact e2
  simp only at h
  replace h := hd h; replace h := hd h; replace h := hd h; replace h := hd h
  replace h := hd h; replace h := hd h; replace h := hd h; replace h := hd h
  obtain ⟨he, -⟩ := pure_ok h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  have e8 : (s.readU64 Spec.inputStart - 8).toNat = count s - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ hn]; rfl
  have eEnd : Spec.skipV s (Spec.nextAcc s (entry s 7)) (s.readU64 Spec.inputStart - 8).toNat = entry s (count s) := by
    rw [← entry_succ, e8]
    show Spec.skipV s (Spec.skipV s 0x400000008 8) (count s - 8) = Spec.skipV s 0x400000008 (count s)
    rw [Spec.skipV_add]; congr 1; omega
  refine ⟨fun i hi => ⟨by omega, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · have c : ∀ a : UInt64, s.mem a = ABI.nonDupMarker → s.readU8 a = 0xFF := fun _ h => h
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 from by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c _ m0
    · exact c _ m1
    · exact c _ m2
    · exact c _ m3
    · exact c _ m4
    · exact c _ m5
    · exact c _ m6
    · exact c _ m7
  · exact congrArg (fun x => x + 8) eEnd
  · exact congrArg (fun x => s.readU64 x) eEnd
  · exact congrArg (fun x => x + 8 + s.readU64 x) eEnd

/-! ## The same account but for some byte ranges -/

/-- `a` is `b` but for the data bytes in the ranges `rs` (offset, length). -/
def SameExcept (a b : Account) (rs : List (Nat × Nat)) : Prop :=
  a.owner = b.owner ∧ a.len = b.len ∧
  ∀ i : UInt64, i < a.len → (∀ r ∈ rs, i.toNat < r.1 ∨ r.1 + r.2 ≤ i.toNat) → a.data i = b.data i

theorem SameExcept.of_same {a b : Account} (h : a.Same b) (rs : List (Nat × Nat)) : SameExcept a b rs :=
  ⟨h.1, h.2.1, fun i hi _ => h.2.2 i hi⟩

theorem SameExcept.same {a b : Account} (h : SameExcept a b []) : a.Same b :=
  ⟨h.1, h.2.1, fun i hi => h.2.2 i hi (fun _ hr => nomatch hr)⟩

theorem SameExcept.byte {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs) {o : UInt64} {j n : Nat}
    (ho : o.toNat + n ≤ a.len.toNat) (hr : ∀ r ∈ rs, o.toNat + n ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat) (hj : j < n) :
    a.data (o + j.toUInt64) = b.data (o + j.toUInt64) := by
  have hl := a.len.toNat_lt
  have e : (o + j.toUInt64).toNat = o.toNat + j := by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  exact h.2.2 _ (UInt64.lt_iff_toNat_lt.mpr (by omega)) fun r hin => by have := hr r hin; omega

theorem SameExcept.u64 {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs) {o : UInt64}
    (ho : o.toNat + 8 ≤ a.len.toNat) (hr : ∀ r ∈ rs, o.toNat + 8 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat) : a.u64 o = b.u64 o :=
  readU64_eq_of_mem (s := { mem := a.data }) (t := { mem := b.data }) fun _ hj => h.byte ho hr hj

theorem SameExcept.u32 {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs) {o : UInt64}
    (ho : o.toNat + 4 ≤ a.len.toNat) (hr : ∀ r ∈ rs, o.toNat + 4 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat) : a.u32 o = b.u32 o :=
  readU32_eq_of_mem (s := { mem := a.data }) (t := { mem := b.data }) fun _ hj => h.byte ho hr hj

theorem SameExcept.u8 {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs) {o : UInt64}
    (ho : o.toNat + 1 ≤ a.len.toNat) (hr : ∀ r ∈ rs, o.toNat + 1 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat) : a.u8 o = b.u8 o := by
  have := h.byte (j := 0) ho hr (by decide)
  have z : (0 : Nat).toUInt64 = 0 := rfl
  rwa [z, UInt64.add_zero] at this

theorem SameExcept.key {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs) {o : UInt64}
    (ho : o.toNat + 32 ≤ a.len.toNat) (hr : ∀ r ∈ rs, o.toNat + 32 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat) : a.key o = b.key o :=
  bytesAt_eq_iff.mpr fun _ hj => h.byte ho hr hj

/-- A written range `w`, seen from the `i`-th account: it is one of the ranges `rs` of that account's data, or it
lies apart from the account. -/
def Hw (s : SvmState) (i : Nat) (rs : List (Nat × Nat)) (w : UInt64 × Nat) : Prop :=
  (∃ r ∈ rs, w.1.toNat = (entry s i).toNat + 88 + r.1 ∧ w.2 = r.2) ∨
  w.1.toNat + w.2 ≤ (entry s i).toNat ∨
  (entry s i).toNat + 88 + (s.readU64 (entry s i + 80)).toNat ≤ w.1.toNat

/-- An account of the input after a run that left every byte outside `ws` as it was: the chain's account after
is the chain's account before, but for the ranges `rs` of its data that `ws` covers. -/
theorem sameExcept_of_frame {c c' : Chain} {s s' : SvmState} {sp : UInt64} {ws : List (UInt64 × Nat)}
    {rs : List (Nat × Nat)} {i : Nat} (hl : Spec.InputLaidOut s) (hsp : sp.toNat ≤ 0x400000000)
    (hf : Frame s s' sp ws) (hload : Loads c s) (hstore : Stores c s s' c') (hi : Full s i)
    (hw : ∀ w ∈ ws, Hw s i rs w) :
    SameExcept (c' (keyAt s (entry s i))) (c (keyAt s (entry s i))) rs := by
  unfold Hw at hw
  obtain ⟨r1, r2⟩ := entry_region hl (Nat.le_of_lt hi.1)
  have hlen := entry_len hl hi
  obtain ⟨a1, a2, a3⟩ := hload i hi
  obtain ⟨-, b1, b2, b3⟩ := hstore.1 i hi
  generalize entry s i = e at *
  have e40 : (e + 40).toNat = e.toNat + 40 := by addr
  have e80 : (e + 80).toNat = e.toNat + 80 := by addr
  have out : ∀ (p : UInt64) (n : Nat), e.toNat + 40 ≤ p.toNat → p.toNat + n ≤ e.toNat + 88 →
      ∀ w ∈ ws, p.toNat + n ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ p.toNat := fun p n h1 h2 w hin => by
    rcases hw w hin with ⟨r, -, h3, -⟩ | h3 | h3 <;> omega
  have eo : bytesAt s'.mem (e + 40) 32 = bytesAt s.mem (e + 40) 32 :=
    hf.bytesAt (by omega) (by omega) (out _ _ (by omega) (by omega))
  have el : s'.readU64 (e + 80) = s.readU64 (e + 80) := hf.read64 (by omega) (by omega) (out _ _ (by omega) (by omega))
  refine ⟨b1.trans (eo.trans a1.symm), b2.trans (el.trans a2.symm), fun j hj hr => ?_⟩
  have hj1 : j < (view s' e).len := b2 ▸ hj
  have hj2 : j.toNat < (s.readU64 (e + 80)).toNat := by
    have := UInt64.lt_iff_toNat_lt.mp hj1; rw [show (view s' e).len = s'.readU64 (e + 80) from rfl, el] at this; exact this
  rw [b3 j hj, a3 j (a2 ▸ UInt64.lt_iff_toNat_lt.mpr hj2)]
  show s'.mem (e + 88 + j) = s.mem (e + 88 + j)
  have ej : (e + 88 + j).toNat = e.toNat + 88 + j.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  refine hf _ (by omega) fun w hin => ?_
  rcases hw w hin with ⟨r, hrin, h3, h4⟩ | h3 | h3
  · have := hr r hrin; omega
  · omega
  · omega

/-- A range inside another account in full (within the 10,336 bytes its entry spans beside its data) lies apart
from this account. -/
theorem range_apart {s : SvmState} (hl : Spec.InputLaidOut s) {i j : Nat} (hi : Full s i) (hj : Full s j)
    (hne : i ≠ j) {off n : Nat} (hoff : off + n ≤ 10336) :
    (entry s j).toNat + off + n ≤ (entry s i).toNat ∨
      (entry s i).toNat + 88 + (s.readU64 (entry s i + 80)).toNat ≤ (entry s j).toNat + off := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := entry_apart hl h (Nat.le_of_lt hj.1) hi; omega
  · have := entry_apart hl h (Nat.le_of_lt hi.1) hj; omega

/-- A range in another account in full. -/
theorem hw_other {s : SvmState} (hl : Spec.InputLaidOut s) {i j : Nat} (hi : Full s i) (hj : Full s j) (hne : i ≠ j)
    (off : UInt64) (n : Nat) (h : off.toNat + n ≤ 10336) (rs : List (Nat × Nat)) : Hw s i rs (entry s j + off, n) := by
  have r := entry_region hl (Nat.le_of_lt hj.1)
  have e : (entry s j + off).toNat = (entry s j).toNat + off.toNat := by rw [UInt64.toNat_add]; omega
  have := range_apart hl hi hj hne (off := off.toNat) (n := n) h
  unfold Hw; simp only [e]; omega

/-- A range of this account's data that `rs` lists. -/
theorem hw_here {s : SvmState} (hl : Spec.InputLaidOut s) {i : Nat} (hi : Full s i) (off : UInt64) (n : Nat)
    (rs : List (Nat × Nat)) (hr : (off.toNat - 88, n) ∈ rs) (ho : 88 ≤ off.toNat) (hb : off.toNat ≤ 10336) :
    Hw s i rs (entry s i + off, n) := by
  have r := entry_region hl (Nat.le_of_lt hi.1)
  have e : (entry s i + off).toNat = (entry s i).toNat + off.toNat := by rw [UInt64.toNat_add]; omega
  exact Or.inl ⟨(off.toNat - 88, n), hr, by simp only [e]; omega, rfl⟩

set_option hygiene false in
/-- Every written range, seen from one account: `hl` is the input's layout and `hF` says the first eight accounts
are in full. -/
macro "hw_tac" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact hw_other hl (by first | assumption | exact hF _ (by decide)) (hF _ (by decide)) (by omega) _ _ (by decide) _
    | exact hw_here hl (by first | assumption | exact hF _ (by decide)) _ _ _ (by decide) (by decide) (by decide)))

/-! ## Fields of a loaded account -/

section
variable {c c' : Chain} {s s' : SvmState} {i : Nat}

theorem ld_owner (hload : Loads c s) (hi : Full s i) :
    (c (keyAt s (entry s i))).owner = bytesAt s.mem (entry s i + 40) 32 := (hload i hi).1

theorem ld_len (hload : Loads c s) (hi : Full s i) : (c (keyAt s (entry s i))).len = s.readU64 (entry s i + 80) :=
  (hload i hi).2.1

theorem ld_u64 (hload : Loads c s) (hi : Full s i) (o : UInt64)
    (h : o.toNat + 8 ≤ (s.readU64 (entry s i + 80)).toNat) :
    (c (keyAt s (entry s i))).u64 o = s.readU64 (entry s i + 88 + o) :=
  ((hload i hi).u64 (by rw [ld_len hload hi]; exact h)).trans (view_u64 _ _ _)

theorem ld_u32 (hload : Loads c s) (hi : Full s i) (o : UInt64)
    (h : o.toNat + 4 ≤ (s.readU64 (entry s i + 80)).toNat) :
    (c (keyAt s (entry s i))).u32 o = s.readU32 (entry s i + 88 + o) :=
  ((hload i hi).u32 (by rw [ld_len hload hi]; exact h)).trans (view_u32 _ _ _)

theorem ld_u8 (hload : Loads c s) (hi : Full s i) (o : UInt64)
    (h : o.toNat + 1 ≤ (s.readU64 (entry s i + 80)).toNat) :
    (c (keyAt s (entry s i))).u8 o = s.mem (entry s i + 88 + o) :=
  ((hload i hi).u8 (by rw [ld_len hload hi]; exact h)).trans (view_u8 _ _ _)

theorem ld_key (hload : Loads c s) (hi : Full s i) (o : UInt64)
    (h : o.toNat + 32 ≤ (s.readU64 (entry s i + 80)).toNat) :
    (c (keyAt s (entry s i))).key o = bytesAt s.mem (entry s i + 88 + o) 32 :=
  ((hload i hi).key (by rw [ld_len hload hi]; exact h)).trans (view_key _ _ _)

theorem st_len (hstore : Stores c s s' c') (hi : Full s i) :
    (c' (keyAt s (entry s i))).len = s'.readU64 (entry s i + 80) := (hstore.1 i hi).2.2.1

theorem st_owner (hstore : Stores c s s' c') (hi : Full s i) :
    (c' (keyAt s (entry s i))).owner = bytesAt s'.mem (entry s i + 40) 32 := (hstore.1 i hi).2.1

theorem st_u64 (hstore : Stores c s s' c') (hi : Full s i) (o : UInt64)
    (h : o.toNat + 8 ≤ (s'.readU64 (entry s i + 80)).toNat) :
    (c' (keyAt s (entry s i))).u64 o = s'.readU64 (entry s i + 88 + o) :=
  ((hstore.1 i hi).2.u64 (by rw [st_len hstore hi]; exact h)).trans (view_u64 _ _ _)

theorem st_u8 (hstore : Stores c s s' c') (hi : Full s i) (o : UInt64)
    (h : o.toNat + 1 ≤ (s'.readU64 (entry s i + 80)).toNat) :
    (c' (keyAt s (entry s i))).u8 o = s'.mem (entry s i + 88 + o) :=
  ((hstore.1 i hi).2.u8 (by rw [st_len hstore hi]; exact h)).trans (view_u8 _ _ _)

theorem st_key (hstore : Stores c s s' c') (hi : Full s i) (o : UInt64)
    (h : o.toNat + 32 ≤ (s'.readU64 (entry s i + 80)).toNat) :
    (c' (keyAt s (entry s i))).key o = bytesAt s'.mem (entry s i + 88 + o) 32 :=
  ((hstore.1 i hi).2.key (by rw [st_len hstore hi]; exact h)).trans (view_key _ _ _)

end

end LeanFarms
