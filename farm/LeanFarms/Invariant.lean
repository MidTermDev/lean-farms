import LeanFarms.Model

/-!
# The farm's invariant

`Inv pid c`: what holds of every chain that can come about. For every farm: its two vaults are two different token
accounts the program holds, under the address the farm's seeds derive; its schedule is sane; its positions' stakes
are within its total; its positions' exact reward claims, with what it has paid and what it carries, are within
what the schedule has released. And for every token account: the stakes of the positions whose farm keeps its
stakes there, plus what the farms that keep their rewards there have left of their budgets, are within its balance.
-/

namespace LeanFarms

open LeanSVM Kit FarmSafety

/-! ## Sums over lists -/

theorem sum_map_congr {α : Type} {g g' : α → Nat} {ps : List α} (h : ∀ q ∈ ps, g' q = g q) :
    (ps.map g').sum = (ps.map g).sum := by rw [List.map_congr_left h]

theorem sum_map_le {α : Type} {g g' : α → Nat} : ∀ {ps : List α}, (∀ q ∈ ps, g' q ≤ g q) →
    (ps.map g').sum ≤ (ps.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (sum_map_le fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- A sum in which one element's term changed. -/
theorem sum_map_update {α : Type} {g g' : α → Nat} {p0 : α} : ∀ {ps : List α}, ps.Nodup → p0 ∈ ps →
    (∀ q ∈ ps, q ≠ p0 → g' q = g q) → (ps.map g').sum + g p0 = (ps.map g).sum + g' p0
  | [], _, h, _ => nomatch h
  | a :: l, hn, hin, h => by
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨hal, hl⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hin with rfl | hin'
    · have : (l.map g').sum = (l.map g).sum :=
        sum_map_congr fun q hq => h q (List.mem_cons_of_mem _ hq) (fun e => hal (e ▸ hq))
      omega
    · have ha : g' a = g a := h a (List.mem_cons_self ..) (fun e => hal (e ▸ hin'))
      have := sum_map_update hl hin' fun q hq => h q (List.mem_cons_of_mem _ hq)
      omega

theorem sum_filter_add {α : Type} (P : α → Bool) (g : α → Nat) : ∀ ps : List α,
    (ps.map g).sum = ((ps.filter P).map g).sum + ((ps.filter fun x => !P x).map g).sum
  | [] => rfl
  | a :: l => by
    have ih := sum_filter_add P g l
    cases hP : P a <;> simp [hP] <;> omega

/-! ## The records' fields -/

def aRate (a : Account) : Nat := (a.u64 80).toNat
def aStart (a : Account) : Nat := (a.u64 88).toNat
def aEnd (a : Account) : Nat := (a.u64 96).toNat
/-- The accumulator's scale: the same for every farm. -/
def aScale (_ : Account) : Nat := accS
def aLast (a : Account) : Nat := (a.u64 112).toNat
def aAcc (a : Account) : Nat := accN a
/-- The program keeps no carry. -/
def aCarry (_ : Account) : Nat := 0
def aTotal (a : Account) : Nat := (a.u64 136).toNat
def aPaid (a : Account) : Nat := (a.u64 144).toNat
def qAmt (a : Account) : Nat := (a.u64 72).toNat
def qMark (a : Account) : Nat := markN a
def qRew (a : Account) : Nat := (a.u64 96).toNat

/-- The budget: `rate * (end - start)`. -/
def aFunded (a : Account) : Nat := aRate a * (aEnd a - aStart a)

/-- A position as `(amount, mark, rewards)`. -/
def tri (a : Account) : Nat × Nat × Nat := (qAmt a, qMark a, qRew a)

/-- A position record of the farm `f`. -/
def PosOf (pid : Key) (c : Chain) (f p : Key) : Prop := IsPosRec pid c p ∧ (c p).key 8 = f

theorem farmMagic_ne : farmMagic ≠ 0 := by decide
theorem posMagic_ne : posMagic ≠ 0 := by decide

/-- What holds of a farm. -/
structure FarmInv (pid : Key) (c : Chain) (f : Key) : Prop where
  vaultsNe : (c f).key 16 ≠ (c f).key 48
  svHeld : Sealed pid (c ((c f).key 16))
  rvHeld : Sealed pid (c ((c f).key 48))
  auth : ∃ A : Key, createProgramAddress [tagBytes tagAuth, f, ⟨#[(c f).u8 8]⟩] pid = some A ∧
    tokenOwner (c ((c f).key 16)) = A ∧ tokenOwner (c ((c f).key 48)) = A
  scale : 0 < aScale (c f)
  start_le : aStart (c f) ≤ aLast (c f)
  le_end : aLast (c f) ≤ aEnd (c f)
  staked : ∀ ps : List Key, ps.Nodup → (∀ p ∈ ps, PosOf pid c f p) →
    (ps.map fun p => qAmt (c p)).sum ≤ aTotal (c f)
  rewards : ∀ ps : List Key, ps.Nodup → (∀ p ∈ ps, PosOf pid c f p) →
    claims (aScale (c f)) (aAcc (c f)) (ps.map fun p => tri (c p)) + aScale (c f) * (aPaid (c f) + aCarry (c f)) ≤
      aScale (c f) * (aRate (c f) * (aLast (c f) - aStart (c f)))
  /-- The reward vault's mint lists only allowed extensions (Open looked), and so does the stake vault's once
  anything is staked (Stake looked): what `Env.kept` asks before it lets a balance stand. -/
  rvMint : MintAllowed c ((c f).key 48)
  svMint : aTotal (c f) = 0 ∨ MintAllowed c ((c f).key 16)

/-- What holds of every chain that can come about. -/
structure Inv (pid : Key) (c : Chain) : Prop where
  posFarm : ∀ p, IsPosRec pid c p → IsFarm adapter pid c ((c p).key 8)
  farm : ∀ f, IsFarm adapter pid c f → FarmInv pid c f
  vault : ∀ (v : Key) (ps fs : List Key), ps.Nodup → fs.Nodup →
    (∀ p ∈ ps, IsPosRec pid c p ∧ (c ((c p).key 8)).key 16 = v) →
    (∀ f ∈ fs, IsFarm adapter pid c f ∧ (c f).key 48 = v) →
    (ps.map fun p => qAmt (c p)).sum + (fs.map fun f => aFunded (c f) - aPaid (c f)).sum ≤ tokenAmount (c v)

/-! ## At the start, and under everything else -/

theorem zero_u64 {a : Account} (h : a.Zero) (hl : 8 ≤ a.len.toNat) : a.u64 0 = 0 := by
  have : a.u64 0 = ({ mem := fun _ => 0 } : SvmState).readU64 0 :=
    readU64_eq_of_mem (s := { mem := a.data }) fun j hj => h _ (UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp; omega))
  rw [this]; rfl

theorem inv_init {pid : Key} {c : Chain} (h : ∀ k, (c k).owner = pid → (c k).Zero) : Inv pid c := by
  have nof : ∀ f, ¬ IsFarm adapter pid c f := fun f ⟨ho, hl, ht⟩ =>
    farmMagic_ne (ht.symm.trans (zero_u64 (h f ho) (by rw [hl]; decide)))
  have nop : ∀ p, ¬ IsPosRec pid c p := fun p ⟨ho, hl, ht⟩ =>
    posMagic_ne (ht.symm.trans (zero_u64 (h p ho) (by rw [hl]; decide)))
  refine ⟨fun p hp => absurd hp (nop p), fun f hf => absurd hf (nof f), fun v ps fs _ _ hps hfs => ?_⟩
  have e1 : ps = [] := by
    cases ps with
    | nil => rfl
    | cons a l => exact absurd (hps a (List.mem_cons_self ..)).1 (nop a)
  have e2 : fs = [] := by
    cases fs with
    | nil => rfl
    | cons a l => exact absurd (hfs a (List.mem_cons_self ..)).1 (nof a)
  subst e1 e2
  exact Nat.zero_le _

/-! ## Reading fields of an account that is another but for some bytes -/

section
variable {a b : Account} {rs : List (Nat × Nat)}

theorem SameExcept.f64 (h : SameExcept a b rs) {L : UInt64} (hl : a.len = L) (o : UInt64)
    (ho : o.toNat + 8 ≤ L.toNat := by decide)
    (hr : ∀ r ∈ rs, o.toNat + 8 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat := by decide) : a.u64 o = b.u64 o :=
  h.u64 (by rw [hl]; exact ho) hr

theorem SameExcept.f32 (h : SameExcept a b rs) {L : UInt64} (hl : a.len = L) (o : UInt64)
    (ho : o.toNat + 4 ≤ L.toNat := by decide)
    (hr : ∀ r ∈ rs, o.toNat + 4 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat := by decide) : a.u32 o = b.u32 o :=
  h.u32 (by rw [hl]; exact ho) hr

theorem SameExcept.f8 (h : SameExcept a b rs) {L : UInt64} (hl : a.len = L) (o : UInt64)
    (ho : o.toNat + 1 ≤ L.toNat := by decide)
    (hr : ∀ r ∈ rs, o.toNat + 1 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat := by decide) : a.u8 o = b.u8 o :=
  h.u8 (by rw [hl]; exact ho) hr

theorem SameExcept.fkey (h : SameExcept a b rs) {L : UInt64} (hl : a.len = L) (o : UInt64)
    (ho : o.toNat + 32 ≤ L.toNat := by decide)
    (hr : ∀ r ∈ rs, o.toNat + 32 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat := by decide) : a.key o = b.key o :=
  h.key (by rw [hl]; exact ho) hr

theorem SameExcept.symm (h : SameExcept a b rs) : SameExcept b a rs :=
  ⟨h.1.symm, h.2.1.symm, fun i hi hr => (h.2.2 i (h.2.1 ▸ hi) hr).symm⟩

end

/-- A farm account: the program's, 152 bytes, tagged. `IsFarm adapter pid c f` is `FarmAcc pid (c f)`. -/
def FarmAcc (pid : Key) (a : Account) : Prop := a.owner = pid ∧ a.len = 152 ∧ a.u64 0 = farmMagic

/-- A position account: the program's, 96 bytes, tagged. `IsPosRec pid c p` is `PosAcc pid (c p)`. -/
def PosAcc (pid : Key) (a : Account) : Prop := a.owner = pid ∧ a.len = 104 ∧ a.u64 0 = posMagic

theorem farmAcc_iff {pid : Key} {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs)
    (hr : ∀ r ∈ rs, (0 : UInt64).toNat + 8 ≤ r.1 ∨ r.1 + r.2 ≤ (0 : UInt64).toNat := by decide) :
    FarmAcc pid a ↔ FarmAcc pid b :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h.1 ▸ h1, h.2.1 ▸ h2, (h.f64 h2 0 (by decide) hr) ▸ h3⟩,
   fun ⟨h1, h2, h3⟩ => ⟨h.1.symm ▸ h1, h.2.1.symm ▸ h2, (h.symm.f64 h2 0 (by decide) hr) ▸ h3⟩⟩

theorem posAcc_iff {pid : Key} {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs)
    (hr : ∀ r ∈ rs, (0 : UInt64).toNat + 8 ≤ r.1 ∨ r.1 + r.2 ≤ (0 : UInt64).toNat := by decide) :
    PosAcc pid a ↔ PosAcc pid b :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h.1 ▸ h1, h.2.1 ▸ h2, (h.f64 h2 0 (by decide) hr) ▸ h3⟩,
   fun ⟨h1, h2, h3⟩ => ⟨h.1.symm ▸ h1, h.2.1.symm ▸ h2, (h.symm.f64 h2 0 (by decide) hr) ▸ h3⟩⟩

/-- Every field of a farm record read from the same bytes. -/
structure FarmEq (a b : Account) : Prop where
  bump : a.u8 8 = b.u8 8
  sv : a.key 16 = b.key 16
  rv : a.key 48 = b.key 48
  rate : aRate a = aRate b
  start : aStart a = aStart b
  end_ : aEnd a = aEnd b
  scale : aScale a = aScale b
  last : aLast a = aLast b
  acc : aAcc a = aAcc b
  carry : aCarry a = aCarry b
  total : aTotal a = aTotal b
  paid : aPaid a = aPaid b

theorem farmEq_of_same {a b : Account} (h : a.Same b) (hl : a.len = 152) : FarmEq a b := by
  have h' := SameExcept.of_same h []
  refine ⟨h'.f8 hl 8, h'.fkey hl 16, h'.fkey hl 48, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold aRate; rw [h'.f64 hl 80]
  · unfold aStart; rw [h'.f64 hl 88]
  · unfold aEnd; rw [h'.f64 hl 96]
  · rfl
  · unfold aLast; rw [h'.f64 hl 112]
  · unfold aAcc accN; rw [h'.f64 hl 120, h'.f64 hl 128]
  · rfl
  · unfold aTotal; rw [h'.f64 hl 136]
  · unfold aPaid; rw [h'.f64 hl 144]

theorem FarmEq.funded {a b : Account} (h : FarmEq a b) : aFunded a = aFunded b := by
  unfold aFunded; rw [h.rate, h.end_, h.start]

/-- Every field of a position record read from the same bytes. -/
structure PosEq (a b : Account) : Prop where
  farm : a.key 8 = b.key 8
  owner : a.key 40 = b.key 40
  amt : qAmt a = qAmt b
  mark : qMark a = qMark b
  rew : qRew a = qRew b

theorem posEq_of_same {a b : Account} (h : a.Same b) (hl : a.len = 104) : PosEq a b := by
  have h' := SameExcept.of_same h []
  refine ⟨h'.fkey hl 8, h'.fkey hl 40, ?_, ?_, ?_⟩
  · unfold qAmt; rw [h'.f64 hl 72]
  · unfold qMark markN; rw [h'.f64 hl 80, h'.f64 hl 88]
  · unfold qRew; rw [h'.f64 hl 96]

theorem PosEq.tri {a b : Account} (h : PosEq a b) : tri a = tri b := by
  unfold LeanFarms.tri; rw [h.amt, h.mark, h.rew]

theorem SameExcept.t64 (h : SameExcept a b rs) (hl : 165 ≤ a.len) (o : UInt64) (ho : o.toNat + 8 ≤ 165 := by decide)
    (hr : ∀ r ∈ rs, o.toNat + 8 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat := by decide) : a.u64 o = b.u64 o :=
  h.u64 (Nat.le_trans ho (UInt64.le_iff_toNat_le.mp hl)) hr

theorem SameExcept.t32 (h : SameExcept a b rs) (hl : 165 ≤ a.len) (o : UInt64) (ho : o.toNat + 4 ≤ 165 := by decide)
    (hr : ∀ r ∈ rs, o.toNat + 4 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat := by decide) : a.u32 o = b.u32 o :=
  h.u32 (Nat.le_trans ho (UInt64.le_iff_toNat_le.mp hl)) hr

theorem SameExcept.t8 (h : SameExcept a b rs) (hl : 165 ≤ a.len) (o : UInt64) (ho : o.toNat + 1 ≤ 165 := by decide)
    (hr : ∀ r ∈ rs, o.toNat + 1 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat := by decide) : a.u8 o = b.u8 o :=
  h.u8 (Nat.le_trans ho (UInt64.le_iff_toNat_le.mp hl)) hr

theorem SameExcept.tkey (h : SameExcept a b rs) (hl : 165 ≤ a.len) (o : UInt64) (ho : o.toNat + 32 ≤ 165 := by decide)
    (hr : ∀ r ∈ rs, o.toNat + 32 ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat := by decide) : a.key o = b.key o :=
  h.key (Nat.le_trans ho (UInt64.le_iff_toNat_le.mp hl)) hr

/-- A token account that is the same but for its balance is a token account as before: the same program, the same
layout, the same state. -/
theorem isToken_of_same {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs)
    (hr : ∀ r ∈ rs, r = (64, 8)) (hb : IsToken b) : IsToken a := by
  have hl' : 165 ≤ a.len := h.2.1.symm ▸ hb.le
  obtain ⟨ho, hl, hs⟩ := hb
  have r : ∀ (o : UInt64) (n : Nat), (o.toNat + n ≤ 64 ∨ 72 ≤ o.toNat) → ∀ r ∈ rs, o.toNat + n ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat :=
    fun o n hh r' hin => by rw [hr r' hin]; exact hh
  refine ⟨h.1.symm ▸ ho, ?_, ?_⟩
  · rcases hl with e | ⟨e1, e2, e3⟩
    · exact Or.inl (h.2.1.trans e)
    · have e1' : 165 < a.len := h.2.1.symm ▸ e1
      refine Or.inr ⟨e1', h.2.1.symm ▸ e2, ?_⟩
      rw [h.u8 (o := 165) (Nat.succ_le_of_lt (UInt64.lt_iff_toNat_lt.mp e1')) (r 165 1 (by decide))]; exact e3
  · rw [h.t8 hl' 108 (by decide) (r _ _ (by decide))]; exact hs

/-- A token account that is the same: held as before, with the same owner, mint and balance. -/
theorem held_of_same {pid : Key} {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs)
    (hr : ∀ r ∈ rs, r = (64, 8)) (hb : Sealed pid b) :
    Sealed pid a ∧ tokenOwner a = tokenOwner b ∧ tokenMint a = tokenMint b := by
  obtain ⟨hb1, hp, hd, hc⟩ := hb
  have ht := isToken_of_same h hr hb1
  have hl' : 165 ≤ a.len := ht.le
  have r : ∀ (o : UInt64) (n : Nat), (o.toNat + n ≤ 64 ∨ 72 ≤ o.toNat) → ∀ r ∈ rs, o.toNat + n ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat :=
    fun o n hh r' hin => by rw [hr r' hin]; exact hh
  have e1 : tokenOwner a = tokenOwner b := h.tkey hl' 32 (by decide) (r _ _ (by decide))
  have e2 : tokenMint a = tokenMint b := h.tkey hl' 0 (by decide) (r _ _ (by decide))
  refine ⟨⟨ht, e1 ▸ hp, ?_, ?_⟩, e1, e2⟩
  · rw [h.t32 hl' 72 (by decide) (r _ _ (by decide))]; exact hd
  · rw [h.t32 hl' 129 (by decide) (r _ _ (by decide))]; exact hc

/-- The same for any token account the program holds, with or without a delegate. -/
theorem heldW_of_same {pid : Key} {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs)
    (hr : ∀ r ∈ rs, r = (64, 8)) (hb : Held pid b) : Held pid a ∧ tokenMint a = tokenMint b := by
  obtain ⟨hb1, hp⟩ := hb
  have ht := isToken_of_same h hr hb1
  have hl' : 165 ≤ a.len := ht.le
  have r : ∀ (o : UInt64) (n : Nat), (o.toNat + n ≤ 64 ∨ 72 ≤ o.toNat) → ∀ r ∈ rs, o.toNat + n ≤ r.1 ∨ r.1 + r.2 ≤ o.toNat :=
    fun o n hh r' hin => by rw [hr r' hin]; exact hh
  have e1 : tokenOwner a = tokenOwner b := h.tkey hl' 32 (by decide) (r _ _ (by decide))
  have e2 : tokenMint a = tokenMint b := h.tkey hl' 0 (by decide) (r _ _ (by decide))
  exact ⟨⟨ht, e1 ▸ hp⟩, e2⟩

theorem amount_of_same {a b : Account} (h : a.Same b) (hl : 165 ≤ b.len) : tokenAmount a = tokenAmount b := by
  unfold tokenAmount; rw [(SameExcept.of_same h []).t64 (h.2.1.symm ▸ hl) 64]

/-- An account that is the same but for a balance lists the same extensions. -/
theorem allowed_of_same {a b : Account} {rs : List (Nat × Nat)} (h : SameExcept a b rs)
    (hr : ∀ r ∈ rs, r = (64, 8)) (hb : Mint2022Ok b.data b.len) : Mint2022Ok a.data a.len := by
  rw [h.2.1]
  refine Mint2022Ok.congr_from (fun i hi hl => ?_) hb
  exact (h.2.2 i (h.2.1 ▸ hl) (fun r hin => by rw [hr r hin]; exact Or.inr (by omega))).symm

/-! ## Everything else keeps the invariant -/

section
variable {pid : Key} {c c' : Chain}

theorem env_same (he : Env pid c c') {k : Key} (ho : (c' k).owner = pid) (hl : 8 ≤ (c' k).len.toNat)
    (ht : (c' k).u64 0 ≠ 0) : (c' k).Same (c k) := by
  by_cases h : (c k).owner = pid
  · exact he.owned k h
  · exact absurd (zero_u64 (he.fresh k h ho) hl) ht

theorem env_farm (he : Env pid c c') {f : Key} : FarmAcc pid (c' f) ↔ FarmAcc pid (c f) := by
  constructor
  · intro h
    have hs := env_same he h.1 (by rw [h.2.1]; decide) (by rw [h.2.2]; exact farmMagic_ne)
    exact (farmAcc_iff (SameExcept.of_same hs [])).mp h
  · intro h
    exact (farmAcc_iff (SameExcept.of_same (he.owned f h.1) [])).mpr h

theorem env_pos (he : Env pid c c') {p : Key} : PosAcc pid (c' p) ↔ PosAcc pid (c p) := by
  constructor
  · intro h
    have hs := env_same he h.1 (by rw [h.2.1]; decide) (by rw [h.2.2]; exact posMagic_ne)
    exact (posAcc_iff (SameExcept.of_same hs [])).mp h
  · intro h
    exact (posAcc_iff (SameExcept.of_same (he.owned p h.1) [])).mpr h

theorem sum_map_zero {α : Type} (ps : List α) : (ps.map fun _ => 0).sum = 0 := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]

theorem inv_env (hi : Inv pid c) (he : Env pid c c') : Inv pid c' := by
  have fe : ∀ f, FarmAcc pid (c f) → FarmEq (c' f) (c f) := fun f h =>
    farmEq_of_same (he.owned f h.1) ((he.owned f h.1).2.1.trans h.2.1)
  have pe : ∀ p, PosAcc pid (c p) → PosEq (c' p) (c p) := fun p h =>
    posEq_of_same (he.owned p h.1) ((he.owned p h.1).2.1.trans h.2.1)
  have posOf : ∀ f p, PosOf pid c' f p → PosOf pid c f p := fun f p ⟨h1, h2⟩ =>
    ⟨env_pos he |>.mp h1, (pe p (env_pos he |>.mp h1)).farm ▸ h2⟩
  refine ⟨fun p hp => ?_, fun f hf => ?_, fun v ps fs hps hfs h1 h2 => ?_⟩
  · have hp' := (env_pos he).mp hp
    rw [(pe p hp').farm]
    exact (env_farm he).mpr (hi.posFarm p hp')
  · have hf' := (env_farm he).mp hf
    have I := hi.farm f hf'
    have E := fe f hf'
    obtain ⟨A, hA, o1, o2⟩ := I.auth
    obtain ⟨hs1, -, hs3⟩ := he.held _ I.svHeld
    obtain ⟨hr1, -, hr3⟩ := he.held _ I.rvHeld
    refine ⟨by rw [E.sv, E.rv]; exact I.vaultsNe, by rw [E.sv]; exact hs1, by rw [E.rv]; exact hr1,
      ⟨A, by rw [E.bump]; exact hA, by rw [E.sv, hs3]; exact o1, by rw [E.rv, hr3]; exact o2⟩,
      by rw [E.scale]; exact I.scale, by rw [E.start, E.last]; exact I.start_le,
      by rw [E.last, E.end_]; exact I.le_end, fun ps hn hps => ?_, fun ps hn hps => ?_,
      by rw [E.rv]; exact (he.kept _ I.rvHeld I.rvMint).1,
      I.svMint.elim (fun z => Or.inl (by rw [E.total]; exact z))
        (fun m => Or.inr (by rw [E.sv]; exact (he.kept _ I.svHeld m).1))⟩
    · rw [E.total, sum_map_congr (g := fun p => qAmt (c p)) fun q hq => (pe q (posOf f q (hps q hq)).1).amt]
      exact I.staked ps hn fun q hq => posOf f q (hps q hq)
    · rw [E.scale, E.acc, E.paid, E.carry, E.rate, E.last, E.start,
        List.map_congr_left (g := fun p => tri (c p)) fun q hq => (pe q (posOf f q (hps q hq)).1).tri]
      exact I.rewards ps hn fun q hq => posOf f q (hps q hq)
  · have h1' : ∀ p ∈ ps, IsPosRec pid c p ∧ (c ((c p).key 8)).key 16 = v := fun p hp => by
      obtain ⟨a, b⟩ := h1 p hp
      have a' := (env_pos he).mp a
      rw [(pe p a').farm, (fe _ (hi.posFarm p a')).sv] at b
      exact ⟨a', b⟩
    have h2' : ∀ f ∈ fs, IsFarm adapter pid c f ∧ (c f).key 48 = v := fun f hf => by
      obtain ⟨a, b⟩ := h2 f hf
      have a' := (env_farm he).mp a
      rw [(fe f a').rv] at b
      exact ⟨a', b⟩
    have := hi.vault v ps fs hps hfs h1' h2'
    have e1 : (ps.map fun p => qAmt (c' p)).sum = (ps.map fun p => qAmt (c p)).sum :=
      sum_map_congr fun q hq => (pe q (h1' q hq).1).amt
    have e2 : (fs.map fun f => aFunded (c' f) - aPaid (c' f)).sum = (fs.map fun f => aFunded (c f) - aPaid (c f)).sum :=
      sum_map_congr fun f hf => by rw [(fe f (h2' f hf).1).funded, (fe f (h2' f hf).1).paid]
    rw [e1, e2]
    -- the balance does not go down where the vault's mint is allowed; where it is not, nothing is claimed of it
    by_cases hk : MintAllowed c v
    · rcases ps with _ | ⟨p, ps'⟩
      · rcases fs with _ | ⟨f, fs'⟩
        · exact Nat.zero_le _
        · obtain ⟨a, b⟩ := h2' f (List.mem_cons_self ..)
          have := (he.kept v (b ▸ (hi.farm f a).rvHeld) hk).2
          omega
      · obtain ⟨a, b⟩ := h1' p (List.mem_cons_self ..)
        have := (he.kept v (b ▸ (hi.farm _ (hi.posFarm p a)).svHeld) hk).2
        omega
    · have z1 : (ps.map fun p => qAmt (c p)).sum = 0 := by
        rw [sum_map_congr (g := fun _ => 0) fun q hq => ?_]
        · exact sum_map_zero ps
        · obtain ⟨a, b⟩ := h1' q hq
          have If := hi.farm _ (hi.posFarm q a)
          have z : aTotal (c ((c q).key 8)) = 0 := If.svMint.resolve_right (fun m => hk (b ▸ m))
          have := If.staked [q] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) (fun r hr => by
            rw [List.mem_singleton.mp hr]; exact ⟨a, rfl⟩)
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at this
          omega
      have z2 : (fs.map fun f => aFunded (c f) - aPaid (c f)).sum = 0 := by
        rcases fs with _ | ⟨f, fs'⟩
        · rfl
        · obtain ⟨a, b⟩ := h2' f (List.mem_cons_self ..)
          exact absurd (b ▸ (hi.farm f a).rvMint) hk
      omega

end

/-! ## What a step leaves alone -/

/-- What a Stake, a Claim or an Exit on the farm `f`, the position `p` and the token accounts `t`, `v` leaves of
every other record and token account. -/
structure Touch (pid : Key) (c c' : Chain) (f p t v : Key) : Prop where
  farmAcc : ∀ k, k ≠ f → (FarmAcc pid (c' k) ↔ FarmAcc pid (c k))
  posAcc : ∀ k, k ≠ p → (PosAcc pid (c' k) ↔ PosAcc pid (c k))
  farmEq : ∀ g, FarmAcc pid (c g) → g ≠ f → FarmEq (c' g) (c g)
  posEq : ∀ q, PosAcc pid (c q) → q ≠ p → PosEq (c' q) (c q)
  farmSame : ∀ g, FarmAcc pid (c g) → g ≠ f → (c' g).Same (c g)
  posSame : ∀ q, PosAcc pid (c q) → q ≠ p → (c' q).Same (c q)
  held : ∀ k, Sealed pid (c k) → Sealed pid (c' k) ∧ tokenOwner (c' k) = tokenOwner (c k) ∧ tokenMint (c' k) = tokenMint (c k)
  heldW : ∀ k, Held pid (c k) → Held pid (c' k) ∧ tokenMint (c' k) = tokenMint (c k)
  amount : ∀ k, k ≠ t → k ≠ v → 165 ≤ (c k).len → tokenAmount (c' k) = tokenAmount (c k)
  allowed : ∀ k, Sealed pid (c k) → MintAllowed c k → MintAllowed c' k

theorem touch_of {pid : Key} {c c' : Chain} {f p t v A : Key} {amt : Nat} {rsF : List (Nat × Nat)}
    (hf : (c f).len = 152) (hf' : SameExcept (c' f) (c f) rsF)
    (hp : (c p).len = 104) (hp' : (c' p).len = 104) (ht : 165 ≤ (c t).len) (hv : 165 ≤ (c v).len)
    (mv : TokMove c c' t v A amt ∨ TokMove c c' v t A amt)
    (rest : ∀ k, k ≠ f → k ≠ p → k ≠ t → k ≠ v → (c' k).Same (c k)) : Touch pid c c' f p t v := by
  have st : SameExcept (c' t) (c t) [(64, 8)] := mv.elim (fun m => m.src) (fun m => m.dst)
  have sv : SameExcept (c' v) (c v) [(64, 8)] := mv.elim (fun m => m.dst) (fun m => m.src)
  have nf : ∀ {a : Account} {L : UInt64}, a.len = L → L ≠ 152 → ¬ FarmAcc pid a := fun h1 h2 h => h2 (h1 ▸ h.2.1)
  have np : ∀ {a : Account} {L : UInt64}, a.len = L → L ≠ 104 → ¬ PosAcc pid a := fun h1 h2 h => h2 (h1 ▸ h.2.1)
  have nfT : ∀ {a : Account}, 165 ≤ a.len → ¬ FarmAcc pid a := fun h1 h => by
    rw [h.2.1] at h1; exact absurd h1 (by decide)
  have npT : ∀ {a : Account}, 165 ≤ a.len → ¬ PosAcc pid a := fun h1 h => by
    rw [h.2.1] at h1; exact absurd h1 (by decide)
  have nh : ∀ {a : Account} {L : UInt64}, a.len = L → L < 165 → ¬ Sealed pid a := fun h1 h2 h =>
    absurd (h1 ▸ h.1.le) (UInt64.not_le.mpr h2)
  have fS : ∀ g, FarmAcc pid (c g) → g ≠ f → (c' g).Same (c g) := fun g hg hgf =>
    rest g hgf (fun e => nf hp (by decide) (e ▸ hg)) (fun e => nfT ht (e ▸ hg))
      (fun e => nfT hv (e ▸ hg))
  have pS : ∀ q, PosAcc pid (c q) → q ≠ p → (c' q).Same (c q) := fun q hq hqp =>
    rest q (fun e => np hf (by decide) (e ▸ hq)) hqp (fun e => npT ht (e ▸ hq))
      (fun e => npT hv (e ▸ hq))
  have hW : ∀ k, Held pid (c k) → Held pid (c' k) ∧ tokenMint (c' k) = tokenMint (c k) := fun k hk => by
    have l : 165 ≤ (c k).len := hk.1.le
    by_cases e3 : k = t
    · subst e3; exact heldW_of_same st (by simp) hk
    by_cases e4 : k = v
    · subst e4; exact heldW_of_same sv (by simp) hk
    have e1 : k ≠ f := fun e => by rw [e, hf] at l; exact absurd l (by decide)
    have e2 : k ≠ p := fun e => by rw [e, hp] at l; exact absurd l (by decide)
    exact heldW_of_same (SameExcept.of_same (rest k e1 e2 e3 e4) []) (by simp) hk
  have hH : ∀ k, Sealed pid (c k) → Sealed pid (c' k) ∧ tokenOwner (c' k) = tokenOwner (c k) ∧
      tokenMint (c' k) = tokenMint (c k) := fun k hk => by
    by_cases e3 : k = t
    · subst e3; exact held_of_same st (by simp) hk
    by_cases e4 : k = v
    · subst e4; exact held_of_same sv (by simp) hk
    have e1 : k ≠ f := fun e => nh hf (by decide) (e ▸ hk)
    have e2 : k ≠ p := fun e => nh hp (by decide) (e ▸ hk)
    exact held_of_same (SameExcept.of_same (rest k e1 e2 e3 e4) []) (by simp) hk
  -- an account's extension list is not changed: records are too short to hold one, a balance is not part of one
  have mOk : ∀ M, Mint2022Ok (c M).data (c M).len → Mint2022Ok (c' M).data (c' M).len := fun M h => by
    by_cases e1 : M = f
    · subst e1; exact Mint2022Ok.short (by rw [hf'.2.1, hf]; decide)
    by_cases e2 : M = p
    · subst e2; exact Mint2022Ok.short (by rw [hp']; decide)
    by_cases e3 : M = t
    · subst e3; exact allowed_of_same st (by simp) h
    by_cases e4 : M = v
    · subst e4; exact allowed_of_same sv (by simp) h
    exact allowed_of_same (SameExcept.of_same (rest M e1 e2 e3 e4) []) (by simp) h
  refine ⟨fun k e1 => ?_, fun k hk => ?_, fun g hg hgf => ?_, fun q hq hqp => ?_, fS, pS, hH, hW,
    fun k h1 h2 hl => ?_, fun k hk hm => by
      unfold MintAllowed at hm ⊢
      have e : (c' k).key 0 = (c k).key 0 := (hH k hk).2.2
      rw [e]; exact mOk _ hm⟩
  · by_cases e2 : k = p
    · subst e2; exact ⟨fun h => absurd h (nf hp' (by decide)), fun h => absurd h (nf hp (by decide))⟩
    by_cases e3 : k = t
    · subst e3; exact ⟨fun h => absurd h (nfT (st.2.1.symm ▸ ht)), fun h => absurd h (nfT ht)⟩
    by_cases e4 : k = v
    · subst e4; exact ⟨fun h => absurd h (nfT (sv.2.1.symm ▸ hv)), fun h => absurd h (nfT hv)⟩
    exact farmAcc_iff (SameExcept.of_same (rest k e1 e2 e3 e4) [])
  · by_cases e1 : k = f
    · subst e1; exact ⟨fun h => absurd h (np (hf'.2.1.trans hf) (by decide)), fun h => absurd h (np hf (by decide))⟩
    by_cases e3 : k = t
    · subst e3; exact ⟨fun h => absurd h (npT (st.2.1.symm ▸ ht)), fun h => absurd h (npT ht)⟩
    by_cases e4 : k = v
    · subst e4; exact ⟨fun h => absurd h (npT (sv.2.1.symm ▸ hv)), fun h => absurd h (npT hv)⟩
    exact posAcc_iff (SameExcept.of_same (rest k e1 hk e3 e4) [])
  · have e2 : g ≠ p := fun e => nf hp (by decide) (e ▸ hg)
    have e3 : g ≠ t := fun e => nfT ht (e ▸ hg)
    have e4 : g ≠ v := fun e => nfT hv (e ▸ hg)
    exact farmEq_of_same (rest g hgf e2 e3 e4) ((rest g hgf e2 e3 e4).2.1.trans hg.2.1)
  · have e1 : q ≠ f := fun e => np hf (by decide) (e ▸ hq)
    have e3 : q ≠ t := fun e => npT ht (e ▸ hq)
    have e4 : q ≠ v := fun e => npT hv (e ▸ hq)
    exact posEq_of_same (rest q e1 hqp e3 e4) ((rest q e1 hqp e3 e4).2.1.trans hq.2.1)
  · have e1 : k ≠ f := fun e => by rw [e, hf] at hl; exact absurd hl (by decide)
    have e2 : k ≠ p := fun e => by rw [e, hp] at hl; exact absurd hl (by decide)
    exact amount_of_same (rest k e1 e2 h1 h2) hl

theorem claims_map_le {α : Type} {S acc : Nat} {g g' : α → Nat × Nat × Nat} {ps : List α}
    (h : ∀ q ∈ ps, S * (g' q).2.2 + (g' q).1 * (acc - (g' q).2.1) ≤ S * (g q).2.2 + (g q).1 * (acc - (g q).2.1)) :
    claims S acc (ps.map g') ≤ claims S acc (ps.map g) := by
  unfold claims
  rw [List.map_map, List.map_map]
  exact sum_map_le h

section
variable {pid : Key} {c c' : Chain} {f p t v : Key}

/-- A farm other than the one the step is about keeps its invariant. -/
theorem farmInv_other (T : Touch pid c c' f p t v) (hpf : ∀ g, g ≠ f → ¬ PosOf pid c' g p) {g : Key}
    (hg : FarmAcc pid (c g)) (hgf : g ≠ f) (I : FarmInv pid c g) : FarmInv pid c' g := by
  have E := T.farmEq g hg hgf
  have posOf : ∀ q, PosOf pid c' g q → PosOf pid c g q ∧ PosEq (c' q) (c q) := fun q ⟨h1, h2⟩ => by
    have hq : q ≠ p := fun e => hpf g hgf (e ▸ ⟨h1, h2⟩)
    have h1' := (T.posAcc q hq).mp h1
    have e := T.posEq q h1' hq
    exact ⟨⟨h1', e.farm ▸ h2⟩, e⟩
  obtain ⟨A, hA, o1, o2⟩ := I.auth
  obtain ⟨hs1, hs2, -⟩ := T.held _ I.svHeld
  obtain ⟨hr1, hr2, -⟩ := T.held _ I.rvHeld
  refine ⟨by rw [E.sv, E.rv]; exact I.vaultsNe, by rw [E.sv]; exact hs1, by rw [E.rv]; exact hr1,
    ⟨A, by rw [E.bump]; exact hA, by rw [E.sv, hs2]; exact o1, by rw [E.rv, hr2]; exact o2⟩,
    by rw [E.scale]; exact I.scale, by rw [E.start, E.last]; exact I.start_le,
    by rw [E.last, E.end_]; exact I.le_end, fun ps hn hps => ?_, fun ps hn hps => ?_,
    by rw [E.rv]; exact T.allowed _ I.rvHeld I.rvMint,
    I.svMint.elim (fun z => Or.inl (by rw [E.total]; exact z))
      (fun m => Or.inr (by rw [E.sv]; exact T.allowed _ I.svHeld m))⟩
  · rw [E.total, sum_map_congr (g := fun q => qAmt (c q)) fun q hq => (posOf q (hps q hq)).2.amt]
    exact I.staked ps hn fun q hq => (posOf q (hps q hq)).1
  · rw [E.scale, E.acc, E.paid, E.carry, E.rate, E.last, E.start,
      List.map_congr_left (g := fun q => tri (c q)) fun q hq => (posOf q (hps q hq)).2.tri]
    exact I.rewards ps hn fun q hq => (posOf q (hps q hq)).1

end

/-! ## More sums, and the schedule under the invariant -/

/-- The list without `p`. -/
def others {α : Type} [DecidableEq α] (p : α) (ps : List α) : List α := ps.filter fun q => decide (q ≠ p)

theorem mem_others {α : Type} [DecidableEq α] {p q : α} {ps : List α} : q ∈ others p ps ↔ q ∈ ps ∧ q ≠ p := by
  simp [others, List.mem_filter]

theorem nodup_others {α : Type} [DecidableEq α] (p : α) {ps : List α} (h : ps.Nodup) : (others p ps).Nodup :=
  h.sublist List.filter_sublist

theorem not_mem_others {α : Type} [DecidableEq α] (p : α) (ps : List α) : p ∉ others p ps :=
  fun h => (mem_others.mp h).2 rfl

theorem sum_map_others {α : Type} [DecidableEq α] {g : α → Nat} {p : α} : ∀ {ps : List α}, ps.Nodup → p ∈ ps →
    (ps.map g).sum = g p + ((others p ps).map g).sum
  | [], _, h => nomatch h
  | a :: l, hn, h => by
    obtain ⟨hal, hl⟩ := List.nodup_cons.mp hn
    by_cases e : a = p
    · subst e
      have : others a (a :: l) = l := by
        unfold others
        rw [List.filter_cons_of_neg (by simp)]
        exact List.filter_eq_self.mpr fun q hq => by simpa using fun e : q = a => hal (e ▸ hq)
      rw [this]; simp
    · have hin : p ∈ l := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm e
        · exact h'
      have ih := sum_map_others (g := g) hl hin
      have : others p (a :: l) = a :: others p l := by
        unfold others
        rw [List.filter_cons_of_pos (by simpa using e)]
      rw [this]
      simp only [List.map_cons, List.sum_cons]
      omega

theorem claims_map {α : Type} (S acc : Nat) (g : α → Nat × Nat × Nat) (ps : List α) :
    claims S acc (ps.map g) = (ps.map fun q => S * (g q).2.2 + (g q).1 * (acc - (g q).2.1)).sum := by
  unfold claims; rw [List.map_map]; rfl

theorem weight_map {α : Type} (g : α → Nat × Nat × Nat) (ps : List α) :
    weight (ps.map g) = (ps.map fun q => (g q).1).sum := by
  unfold weight; rw [List.map_map]; rfl

section
variable {pid : Key} {c : Chain} {f : Key}

/-- The reward invariant, with the schedule brought up to any slot. -/
theorem FarmInv.accrued (I : FarmInv pid c f) (slot : UInt64) {L : List Key} (hn : L.Nodup)
    (hL : ∀ q ∈ L, PosOf pid c f q) :
    claims (aScale (c f)) (sched (c f) slot).2.1 (L.map fun q => tri (c q)) +
        aScale (c f) * (aPaid (c f) + (sched (c f) slot).2.2) ≤
      aScale (c f) * (aRate (c f) * ((sched (c f) slot).1 - aStart (c f))) := by
  have hw : weight (L.map fun q => tri (c q)) ≤ aTotal (c f) := by
    rw [weight_map]; exact I.staked L hn hL
  exact claims_accrue (rate := aRate (c f)) (endSlot := aEnd (c f)) (last := aLast (c f)) (carry := aCarry (c f))
    (total := aTotal (c f)) (now := slot.toNat) I.scale hw I.start_le (I.rewards L hn hL)

/-- The schedule never runs past the end. -/
theorem FarmInv.sched_le (I : FarmInv pid c f) (slot : UInt64) :
    aStart (c f) ≤ (sched (c f) slot).1 ∧ (sched (c f) slot).1 ≤ aEnd (c f) := by
  have e : (sched (c f) slot).1 = max (aLast (c f)) (min slot.toNat (aEnd (c f))) := accrueSpec_last ..
  have := I.start_le; have := I.le_end
  rw [e]; omega

/-- What a farm has paid is within its budget. -/
theorem FarmInv.paid_le (I : FarmInv pid c f) : aPaid (c f) ≤ aFunded (c f) := by
  have h := I.rewards [] List.nodup_nil (fun _ hq => nomatch hq)
  have h2 : aScale (c f) * (aRate (c f) * (aLast (c f) - aStart (c f))) ≤ aScale (c f) * aFunded (c f) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by have := I.le_end; omega))
  have h3 : aScale (c f) * aPaid (c f) ≤ aScale (c f) * aFunded (c f) := by
    have : claims (aScale (c f)) (aAcc (c f)) ([].map fun p => tri (c p)) = 0 := rfl
    rw [this, Nat.mul_add] at h
    omega
  exact Nat.le_of_mul_le_mul_left h3 I.scale

end

end LeanFarms
