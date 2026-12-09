import LeanFarms.Bridge

/-!
# The farm on the chain

The adapter that tells the standard where the farm keeps its records, and each instruction as a change of the
chain's accounts (`OpenStep`, `StakeStep`, `ClaimStep`, `ExitStep`): `lift` shows that every step of the program,
on any input, is one of the four.
-/

namespace LeanFarms

open LeanSVM Kit FarmSafety

/-- A farm's `acc` from its record, in units of `1 / (2^64 - 1)`: whole units and fraction. -/
def accN (f : Account) : Nat := (f.u64 128).toNat * accS + (f.u64 120).toNat

/-- A position's mark from its record, likewise. -/
def markN (p : Account) : Nat := (p.u64 88).toNat * accS + (p.u64 80).toNat

/-- The farm's records, for the standard: a farm is a 152-byte account tagged "LFARM001" with its stake vault at
16 and its reward vault at 48; a position a 96-byte account tagged "LFPOS001" with its farm at 8, its owner at 40
and its amount at 72. A farm's parameters are bytes 8 to 112 (the bump, the two vaults, rate, start, end, an unused word).
The exit is instruction 3 with the eight accounts in the program's order; the reward state an exit does not depend
on is a farm's bytes 48 to 136 (the reward vault, the schedule and its state) and 144 to 152 (paid), and a
position's bytes 80 to 104 (mark, rewards).
What a position is owed at a slot is its settled rewards plus `amount * (acc - mark) / (2^64 - 1)`, with `acc` (its
whole units times `2^64 - 1`, plus its fraction) as the
schedule brings it up to that slot; a farm was funded with `rate * (end - start)` and has paid its `paid`. -/
def adapter : Adapter where
  farmTag := farmMagic
  farmLen := 152
  stakeVaultAt := 16
  rewardVaultAt := 48
  posTag := posMagic
  posLen := 104
  posFarmAt := 8
  posOwnerAt := 40
  posAmountAt := 72
  params := [(8, 104)]
  owed := fun f p slot => (p.u64 96).toNat + earnedSpec (p.u64 72).toNat (markN p)
    (accrueSpec (f.u64 80).toNat (f.u64 96).toNat accS (f.u64 112).toNat (accN f) 0 (f.u64 136).toNat
      slot.toNat).2.1 accS
  funded := fun f => (f.u64 80).toNat * ((f.u64 96).toNat - (f.u64 88).toNat)
  paid := fun f => (f.u64 144).toNat
  settled := fun p => (p.u64 96).toNat
  mark := markN
  perUnit := fun f slot => (accrueSpec (f.u64 80).toNat (f.u64 96).toNat accS (f.u64 112).toNat (accN f) 0
    (f.u64 136).toNat slot.toNat).2.1
  scale := fun _ => accS
  exitData := [3]
  exitCount := 8
  xFarm := 0
  xPos := 1
  xOwner := 2
  xDest := 3
  xVault := 4
  xMint := 5
  xAuth := 6
  xToken := 7
  farmRewards := [(48, 88), (144, 8)]
  posRewards := [(80, 24)]

/-- The farm's schedule brought up to `slot`, from its record: `(last, acc, 0)`. -/
def sched (f : Account) (slot : UInt64) : Nat × Nat × Nat :=
  accrueSpec (f.u64 80).toNat (f.u64 96).toNat accS (f.u64 112).toNat (accN f) 0 (f.u64 136).toNat slot.toNat

/-- The schedule keeps no carry. -/
theorem sched_carry (f : Account) (slot : UInt64) : (sched f slot).2.2 = 0 := by
  unfold sched accrueSpec; split
  · rfl
  · split <;> rfl

/-! ## A token transfer, on the chain -/

/-- `amt` moved from the token account `t` to `v`, on the authority `auth`: nothing else of the two accounts
changed; where an account is long enough to hold a balance, the balance moved by exactly `amt`, the two are of
one mint, and the source's token owner is `auth`. -/
structure TokMove (c c' : Chain) (t v auth : Key) (amt : Nat) : Prop where
  ne : t ≠ v
  src : SameExcept (c' t) (c t) [(64, 8)]
  dst : SameExcept (c' v) (c v) [(64, 8)]
  took : 72 ≤ (c t).len.toNat → amt ≤ tokenAmount (c t) ∧ tokenAmount (c' t) = tokenAmount (c t) - amt
  gave : 72 ≤ (c v).len.toNat → tokenAmount (c' v) = tokenAmount (c v) + amt
  mint : 72 ≤ (c t).len.toNat → 72 ≤ (c v).len.toNat → tokenMint (c t) = tokenMint (c v)
  owner : 72 ≤ (c t).len.toNat → tokenOwner (c t) = auth

section
variable {c c' : Chain} {s s' : SvmState} {pid : Key}

theorem tokMove_of_moved {sp : UInt64} {ws : List (UInt64 × Nat)} (hm : Machine s pid) (hsp : sp.toNat ≤ 0x400000000)
    (hf : Frame s s' sp ws) (hload : Loads c s) (hstore : Stores c s s' c') {i j m a : Nat} (hi : Full s i)
    (hj : Full s j) (ha : Full s a) (hij : i ≠ j) {amt : UInt64}
    (hmv : Moved s s' (entry s i) (entry s m) (entry s j) (entry s a) amt)
    (hwi : ∀ w ∈ ws, Hw s i [(64, 8)] w) (hwj : ∀ w ∈ ws, Hw s j [(64, 8)] w) :
    TokMove c c' (keyAt s (entry s i)) (keyAt s (entry s j)) (keyAt s (entry s a)) amt.toNat := by
  have hl := hm.laid
  have si := sameExcept_of_frame hl hsp hf hload hstore hi hwi
  have sj := sameExcept_of_frame hl hsp hf hload hstore hj hwj
  have ri := entry_region hl (Nat.le_of_lt hi.1)
  have rj := entry_region hl (Nat.le_of_lt hj.1)
  have e152 : ∀ e : UInt64, e + 88 + 64 = e + 152 := fun e => by rw [UInt64.add_assoc]; rfl
  have e88 : ∀ e : UInt64, e + 88 + 0 = e + 88 := fun e => UInt64.add_zero _
  have e120 : ∀ e : UInt64, e + 88 + 32 = e + 120 := fun e => by rw [UInt64.add_assoc]; rfl
  -- balances, where the account is long enough
  have bi : 72 ≤ (c (keyAt s (entry s i))).len.toNat →
      tokenAmount (c (keyAt s (entry s i))) = (s.readU64 (entry s i + 152)).toNat ∧
      tokenAmount (c' (keyAt s (entry s i))) = (s'.readU64 (entry s i + 152)).toNat := fun h => by
    have h1 : 72 ≤ (s.readU64 (entry s i + 80)).toNat := by rw [← ld_len hload hi]; exact h
    have h2 : 72 ≤ (s'.readU64 (entry s i + 80)).toNat := by rw [← st_len hstore hi, si.2.1]; exact h
    unfold tokenAmount
    rw [ld_u64 hload hi 64 (by simpa using h1), st_u64 hstore hi 64 (by simpa using h2), e152]
    exact ⟨rfl, rfl⟩
  have bj : 72 ≤ (c (keyAt s (entry s j))).len.toNat →
      tokenAmount (c (keyAt s (entry s j))) = (s.readU64 (entry s j + 152)).toNat ∧
      tokenAmount (c' (keyAt s (entry s j))) = (s'.readU64 (entry s j + 152)).toNat := fun h => by
    have h1 : 72 ≤ (s.readU64 (entry s j + 80)).toNat := by rw [← ld_len hload hj]; exact h
    have h2 : 72 ≤ (s'.readU64 (entry s j + 80)).toNat := by rw [← st_len hstore hj, sj.2.1]; exact h
    unfold tokenAmount
    rw [ld_u64 hload hj 64 (by simpa using h1), st_u64 hstore hj 64 (by simpa using h2), e152]
    exact ⟨rfl, rfl⟩
  refine ⟨fun e => hij (hm.distinct i j hi hj e), si, sj, fun h => ?_, fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · obtain ⟨b1, b2⟩ := bi h
    rw [b1, b2]; exact ⟨hmv.le, hmv.src'⟩
  · obtain ⟨b1, b2⟩ := bj h
    rw [b1, b2]; exact hmv.dst'
  · have h1' : 72 ≤ (s.readU64 (entry s i + 80)).toNat := by rw [← ld_len hload hi]; exact h1
    have h2' : 72 ≤ (s.readU64 (entry s j + 80)).toNat := by rw [← ld_len hload hj]; exact h2
    unfold tokenMint
    rw [ld_key hload hi 0 (by simpa using Nat.le_trans (by decide : 32 ≤ 72) h1'),
      ld_key hload hj 0 (by simpa using Nat.le_trans (by decide : 32 ≤ 72) h2'), e88, e88, hmv.srcMint, hmv.dstMint]
  · have h1' : 72 ≤ (s.readU64 (entry s i + 80)).toNat := by rw [← ld_len hload hi]; exact h
    unfold tokenOwner
    rw [ld_key hload hi 32 (by have : (32 : UInt64).toNat = 32 := rfl; omega), e120, hmv.srcOwner]
    rfl

end

/-- The mint a successful transfer named is the mint of the account `v` it moved to or from: if its data, as the
machine shows it, lists only allowed extensions, the chain's account `v` has an allowed mint. -/
theorem mintAllowed_of_tok {c : Chain} {s : SvmState} (hload : Loads c s) {v m : Nat} (hv : Full s v) (hm : Full s m)
    (hmint : bytesAt s.mem (entry s v + 88) 32 = bytesAt s.mem (entry s m + 8) 32)
    (hok : Mint2022Ok (fun i => s.mem (entry s m + 88 + i)) (s.readU64 (entry s m + 80)))
    (hl : 72 ≤ (c (keyAt s (entry s v))).len.toNat) : MintAllowed c (keyAt s (entry s v)) := by
  have e : (c (keyAt s (entry s v))).key 0 = keyAt s (entry s m) := by
    rw [ld_key hload hv 0 (by rw [← ld_len hload hv]; exact Nat.le_trans (by decide) hl), UInt64.add_zero, hmint]; rfl
  unfold MintAllowed
  rw [e, ld_len hload hm]
  exact Mint2022Ok.congr (fun i hi => ((hload m hm).2.2 i (by rw [ld_len hload hm]; exact hi)).symm) hok

/-! ## What the checks say of the chain -/

section
variable {c c' : Chain} {s s' : SvmState} {pid : Key}

theorem key_ne (hm : Machine s pid) {i j : Nat} (hi : Full s i) (hj : Full s j) (hij : i ≠ j) :
    keyAt s (entry s i) ≠ keyAt s (entry s j) := fun e => hij (hm.distinct i j hi hj e)

theorem owner_pid (hm : Machine s pid) (hload : Loads c s) {i : Nat} (hi : Full s i)
    (h : Kit.key s (entry s i + 40) = Kit.key s (dataPtr s + dataLen s)) :
    (c (keyAt s (entry s i))).owner = pid := by
  rw [ld_owner hload hi, key_eq_iff.mp h]; exact hm.program

theorem isFarm_of_ok (hm : Machine s pid) (hload : Loads c s) {i : Nat} (hi : Full s i)
    (h : FarmOk s (entry s i) (dataPtr s + dataLen s)) : IsFarm adapter pid c (keyAt s (entry s i)) := by
  obtain ⟨-, ho, hlen, hmag⟩ := h
  have hl8 : (s.readU64 (entry s i + 80)).toNat = 152 := by rw [hlen]; rfl
  refine ⟨owner_pid hm hload hi ho, (ld_len hload hi).trans hlen, ?_⟩
  rw [ld_u64 hload hi 0 (by rw [hl8]; decide), UInt64.add_zero]; exact hmag

/-- A position record: an account of the program, 104 bytes, tagged. -/
def IsPosRec (pid : Key) (c : Chain) (p : Key) : Prop :=
  (c p).owner = pid ∧ (c p).len = 104 ∧ (c p).u64 0 = posMagic

theorem pos_of_ok (hm : Machine s pid) (hload : Loads c s) {i j u : Nat} (hj : Full s j) (hu : Full s u)
    (h : PosOk s (entry s j) (entry s i) (entry s u) (dataPtr s + dataLen s)) :
    IsPosRec pid c (keyAt s (entry s j)) ∧ (c (keyAt s (entry s j))).key 8 = keyAt s (entry s i) ∧
    (c (keyAt s (entry s j))).key 40 = keyAt s (entry s u) ∧ Signed s (keyAt s (entry s u)) := by
  obtain ⟨⟨-, ho, hlen⟩, hmag, hf, hown, hsig⟩ := h
  have hl8 : (s.readU64 (entry s j + 80)).toNat = 104 := by rw [hlen]; rfl
  have e96 : entry s j + 88 + 8 = entry s j + 96 := by rw [UInt64.add_assoc]; rfl
  have e128 : entry s j + 88 + 40 = entry s j + 128 := by rw [UInt64.add_assoc]; rfl
  refine ⟨⟨owner_pid hm hload hj ho, (ld_len hload hj).trans hlen, ?_⟩, ?_, ?_, ⟨u, hu, hsig, rfl⟩⟩
  · rw [ld_u64 hload hj 0 (by rw [hl8]; decide), UInt64.add_zero]; exact hmag
  · rw [ld_key hload hj 8 (by rw [hl8]; decide), e96]; exact (key_eq_iff.mp hf).symm
  · rw [ld_key hload hj 40 (by rw [hl8]; decide), e128]; exact (key_eq_iff.mp hown).symm

end

/-! ## Exit -/

/-- An Exit on the chain: the position `p` of the farm `f`, owned by the signer `u`, gives its whole amount back
from the farm's stake vault `v` to the token account `t`; the farm's total goes down by it; the transfer is on the
authority `A`, which, unless it signed, the farm's seeds derive. Nothing else changes. -/
structure ExitStep (pid : Key) (sg : Key → Prop) (c c' : Chain) (f p u t v A : Key) : Prop where
  farm : IsFarm adapter pid c f
  pos : IsPosRec pid c p
  posFarm : (c p).key 8 = f
  posOwner : (c p).key 40 = u
  signed : sg u
  vault : v = (c f).key 16
  keys : f ≠ p ∧ f ≠ t ∧ f ≠ v ∧ p ≠ t ∧ p ≠ v
  tokLen : 165 ≤ (c t).len
  le : ((c p).u64 72).toNat ≤ ((c f).u64 136).toNat
  farm' : SameExcept (c' f) (c f) [(136, 8)]
  total' : ((c' f).u64 136).toNat = ((c f).u64 136).toNat - ((c p).u64 72).toNat
  pos' : SameExcept (c' p) (c p) [(72, 8)]
  amount' : (c' p).u64 72 = 0
  move : TokMove c c' v t A ((c p).u64 72).toNat
  pda : ¬ sg A → createProgramAddress [tagBytes tagAuth, f, ⟨#[(c f).u8 8]⟩] pid = some A
  rest : ∀ k, k ≠ f → k ≠ p → k ≠ t → k ≠ v → (c' k).Same (c k)

section
variable {c c' : Chain} {s s' : SvmState} {pid : Key} {sg : Key → Prop}

theorem lift_exit (hm : Machine s pid) (hsg : ∀ k, sg k ↔ Signed s k) (hload : Loads c s) (hstore : Stores c s s' c')
    (hF : ∀ i < 8, Full s i)
    (hd : ExitDone (entry s 0) (entry s 1) (entry s 2) (entry s 3) (entry s 4) (entry s 5) (entry s 6)
      (dataPtr s + dataLen s) s s') :
    ExitStep pid sg c c' (keyAt s (entry s 0)) (keyAt s (entry s 1)) (keyAt s (entry s 2)) (keyAt s (entry s 3))
      (keyAt s (entry s 4)) (keyAt s (entry s 6)) := by
  have hl := hm.laid
  have hsp : s.stackSp.toNat ≤ 0x400000000 := by rw [hm.stack]; decide
  have hfarm := isFarm_of_ok hm hload (hF 0 (by decide)) hd.farmOk
  obtain ⟨hpos, hpf, hpo, hsig⟩ := pos_of_ok hm hload (hF 1 (by decide)) (hF 2 (by decide)) hd.posOk
  have hf := hd.frame
  have f' : SameExcept (c' (keyAt s (entry s 0))) (c (keyAt s (entry s 0))) [(136, 8)] :=
    sameExcept_of_frame hl hsp hf hload hstore (hF 0 (by decide)) (by hw_tac)
  have p' : SameExcept (c' (keyAt s (entry s 1))) (c (keyAt s (entry s 1))) [(72, 8)] :=
    sameExcept_of_frame hl hsp hf hload hstore (hF 1 (by decide)) (by hw_tac)
  have lf : (s.readU64 (entry s 0 + 80)).toNat = 152 := by rw [← ld_len hload (hF 0 (by decide)), hfarm.2.1]; rfl
  have lf' : (s'.readU64 (entry s 0 + 80)).toNat = 152 := by
    rw [← st_len hstore (hF 0 (by decide)), f'.2.1, hfarm.2.1]; rfl
  have lp : (s.readU64 (entry s 1 + 80)).toNat = 104 := by rw [← ld_len hload (hF 1 (by decide)), hpos.2.1]; rfl
  have lp' : (s'.readU64 (entry s 1 + 80)).toNat = 104 := by
    rw [← st_len hstore (hF 1 (by decide)), p'.2.1, hpos.2.1]; rfl
  have a224 : entry s 0 + 88 + 136 = entry s 0 + 224 := by rw [UInt64.add_assoc]; rfl
  have a160 : entry s 1 + 88 + 72 = entry s 1 + 160 := by rw [UInt64.add_assoc]; rfl
  have a104 : entry s 0 + 88 + 16 = entry s 0 + 104 := by rw [UInt64.add_assoc]; rfl
  have a96 : entry s 0 + 88 + 8 = entry s 0 + 96 := by rw [UInt64.add_assoc]; rfl
  have tot : (c (keyAt s (entry s 0))).u64 136 = s.readU64 (entry s 0 + 224) := by
    rw [ld_u64 hload (hF 0 (by decide)) 136 (by rw [lf]; decide), a224]
  have amt : (c (keyAt s (entry s 1))).u64 72 = s.readU64 (entry s 1 + 160) := by
    rw [ld_u64 hload (hF 1 (by decide)) 72 (by rw [lp]; decide), a160]
  refine ⟨hfarm, hpos, hpf, hpo, (hsg _).mpr hsig, ?_,
    ⟨key_ne hm (hF 0 (by decide)) (hF 1 (by decide)) (by decide), key_ne hm (hF 0 (by decide)) (hF 3 (by decide)) (by decide),
      key_ne hm (hF 0 (by decide)) (hF 4 (by decide)) (by decide), key_ne hm (hF 1 (by decide)) (hF 3 (by decide)) (by decide),
      key_ne hm (hF 1 (by decide)) (hF 4 (by decide)) (by decide)⟩, (ld_len hload (hF 3 (by decide))).symm ▸ hd.tokLen,
    ?_, f', ?_, p', ?_, ?_, fun hns => ?_, fun k h1 h2 h3 h4 => ?_⟩
  · rw [ld_key hload (hF 0 (by decide)) 16 (by rw [lf]; decide), a104]; exact key_eq_iff.mp hd.vaultKey
  · rw [tot, amt]; exact hd.le
  · rw [st_u64 hstore (hF 0 (by decide)) 136 (by rw [lf']; decide), a224, tot, amt]; exact hd.total'
  · rw [st_u64 hstore (hF 1 (by decide)) 72 (by rw [lp']; decide), a160]; exact hd.amount'
  · rw [amt]
    exact tokMove_of_moved hm hsp hf hload hstore (hF 4 (by decide)) (hF 3 (by decide)) (hF 6 (by decide)) (by decide)
      hd.moved (by hw_tac) (by hw_tac)
  · have := hd.pda (Signed s) pid hm.signers (fun h => hns ((hsg _).mpr h))
    rw [ld_u8 hload (hF 0 (by decide)) 8 (by rw [lf]; decide), a96]
    exact this
  · by_cases hk : ∃ i, Full s i ∧ keyAt s (entry s i) = k
    · obtain ⟨i, hi, rfl⟩ := hk
      have n0 : i ≠ 0 := fun e => h1 (e ▸ rfl)
      have n1 : i ≠ 1 := fun e => h2 (e ▸ rfl)
      have n3 : i ≠ 3 := fun e => h3 (e ▸ rfl)
      have n4 : i ≠ 4 := fun e => h4 (e ▸ rfl)
      exact (sameExcept_of_frame hl hsp hf hload hstore hi (rs := []) (by hw_tac)).same
    · rw [hstore.2 k (fun i hi e => hk ⟨i, hi, e⟩)]; exact Account.Same.refl _

end

/-! ## Claim -/

section
variable {c : Chain} {s : SvmState}

theorem sched_eq (hload : Loads c s) {i : Nat} (hi : Full s i) (hlen : (s.readU64 (entry s i + 80)).toNat = 152)
    (slot : UInt64) : sched (c (keyAt s (entry s i))) slot = accrued s (entry s i) slot.toNat := by
  have a : ∀ o : UInt64, o.toNat + 8 ≤ 152 → (c (keyAt s (entry s i))).u64 o = s.readU64 (entry s i + (88 + o)) :=
    fun o ho => by rw [ld_u64 hload hi o (by rw [hlen]; exact ho), UInt64.add_assoc]
  unfold sched accrued accN accOf
  rw [a 80 (by decide), a 96 (by decide), a 112 (by decide), a 120 (by decide), a 128 (by decide),
    a 136 (by decide)]
  rfl

theorem owed_eq (hload : Loads c s) {i j : Nat} (hi : Full s i) (hj : Full s j)
    (hlen : (s.readU64 (entry s i + 80)).toNat = 152) (hlen' : (s.readU64 (entry s j + 80)).toNat = 104)
    (slot : UInt64) :
    adapter.owed (c (keyAt s (entry s i))) (c (keyAt s (entry s j))) slot = dueAt s (entry s i) (entry s j) slot.toNat := by
  have a : ∀ o : UInt64, o.toNat + 8 ≤ 104 → (c (keyAt s (entry s j))).u64 o = s.readU64 (entry s j + (88 + o)) :=
    fun o ho => by rw [ld_u64 hload hj o (by rw [hlen']; exact ho), UInt64.add_assoc]
  have := sched_eq hload hi hlen slot
  unfold sched at this
  show (_ : Nat) + earnedSpec _ (markN _) (accrueSpec _ _ _ _ _ _ _ _).2.1 _ = _
  unfold markN
  rw [this, a 96 (by decide), a 72 (by decide), a 80 (by decide), a 88 (by decide)]
  rfl

end

/-- A Claim on the chain: the farm `f`'s schedule is brought up to the slot; the position `p` of `f`, owned by the
signer `u`, is paid what it is owed at that slot from the farm's reward vault `v` into the token account `t`, and
the farm's `paid` goes up by the same; the position's rewards are 0 and its mark the new `acc`. -/
structure ClaimStep (pid : Key) (sg : Key → Prop) (slot : UInt64) (c c' : Chain) (f p u t v A : Key) : Prop where
  farm : IsFarm adapter pid c f
  pos : IsPosRec pid c p
  posFarm : (c p).key 8 = f
  posOwner : (c p).key 40 = u
  signed : sg u
  vault : v = (c f).key 48
  keys : f ≠ p ∧ f ≠ t ∧ f ≠ v ∧ p ≠ t ∧ p ≠ v
  tokLen : 165 ≤ (c t).len
  farm' : SameExcept (c' f) (c f) [(144, 8), (128, 8), (120, 8), (112, 8)]
  last' : ((c' f).u64 112).toNat = (sched (c f) slot).1
  acc' : accN (c' f) = (sched (c f) slot).2.1
  carry' : (0 : Nat) = (sched (c f) slot).2.2
  paid' : ((c' f).u64 144).toNat = ((c f).u64 144).toNat + adapter.owed (c f) (c p) slot
  pos' : SameExcept (c' p) (c p) [(96, 8), (88, 8), (80, 8)]
  mark' : markN (c' p) = (sched (c f) slot).2.1
  rewards' : (c' p).u64 96 = 0
  move : TokMove c c' v t A (adapter.owed (c f) (c p) slot)
  pda : ¬ sg A → createProgramAddress [tagBytes tagAuth, f, ⟨#[(c f).u8 8]⟩] pid = some A
  rest : ∀ k, k ≠ f → k ≠ p → k ≠ t → k ≠ v → (c' k).Same (c k)

section
variable {c c' : Chain} {s s' : SvmState} {pid : Key} {sg : Key → Prop}

theorem lift_claim (hm : Machine s pid) (hsg : ∀ k, sg k ↔ Signed s k) (hload : Loads c s) (hstore : Stores c s s' c')
    (hF : ∀ i < 8, Full s i)
    (hd : ClaimDone (entry s 0) (entry s 1) (entry s 2) (entry s 3) (entry s 4) (entry s 5) (entry s 6)
      (dataPtr s + dataLen s) s s') :
    ClaimStep pid sg s.slot c c' (keyAt s (entry s 0)) (keyAt s (entry s 1)) (keyAt s (entry s 2))
      (keyAt s (entry s 3)) (keyAt s (entry s 4)) (keyAt s (entry s 6)) := by
  have hl := hm.laid
  have hsp : s.stackSp.toNat ≤ 0x400000000 := by rw [hm.stack]; decide
  have F0 := hF 0 (by decide); have F1 := hF 1 (by decide); have F3 := hF 3 (by decide); have F4 := hF 4 (by decide)
  have hfarm := isFarm_of_ok hm hload F0 hd.farmOk
  obtain ⟨hpos, hpf, hpo, hsig⟩ := pos_of_ok hm hload F1 (hF 2 (by decide)) hd.posOk
  have hf := hd.frame
  have f' : SameExcept (c' (keyAt s (entry s 0))) (c (keyAt s (entry s 0))) [(144, 8), (128, 8), (120, 8), (112, 8)] :=
    sameExcept_of_frame hl hsp hf hload hstore F0 (by hw_tac)
  have p' : SameExcept (c' (keyAt s (entry s 1))) (c (keyAt s (entry s 1))) [(96, 8), (88, 8), (80, 8)] :=
    sameExcept_of_frame hl hsp hf hload hstore F1 (by hw_tac)
  have lf : (s.readU64 (entry s 0 + 80)).toNat = 152 := by rw [← ld_len hload F0, hfarm.2.1]; rfl
  have lf' : (s'.readU64 (entry s 0 + 80)).toNat = 152 := by rw [← st_len hstore F0, f'.2.1, hfarm.2.1]; rfl
  have lp : (s.readU64 (entry s 1 + 80)).toNat = 104 := by rw [← ld_len hload F1, hpos.2.1]; rfl
  have lp' : (s'.readU64 (entry s 1 + 80)).toNat = 104 := by rw [← st_len hstore F1, p'.2.1, hpos.2.1]; rfl
  have rf' : ∀ o : UInt64, o.toNat + 8 ≤ 152 →
      (c' (keyAt s (entry s 0))).u64 o = s'.readU64 (entry s 0 + (88 + o)) := fun o ho => by
    rw [st_u64 hstore F0 o (by rw [lf']; exact ho), UInt64.add_assoc]
  have rp' : ∀ o : UInt64, o.toNat + 8 ≤ 104 →
      (c' (keyAt s (entry s 1))).u64 o = s'.readU64 (entry s 1 + (88 + o)) := fun o ho => by
    rw [st_u64 hstore F1 o (by rw [lp']; exact ho), UInt64.add_assoc]
  have hs := sched_eq hload F0 lf s.slot
  have ho := owed_eq hload F0 F1 lf lp s.slot
  have a136 : entry s 0 + 88 + 48 = entry s 0 + 136 := by rw [UInt64.add_assoc]; rfl
  have a96 : entry s 0 + 88 + 8 = entry s 0 + 96 := by rw [UInt64.add_assoc]; rfl
  have pd : (c (keyAt s (entry s 0))).u64 144 = s.readU64 (entry s 0 + 232) := by
    rw [ld_u64 hload F0 144 (by rw [lf]; decide), UInt64.add_assoc]; rfl
  obtain ⟨due, hdue, hmv⟩ := hd.moved
  refine ⟨hfarm, hpos, hpf, hpo, (hsg _).mpr hsig, ?_,
    ⟨key_ne hm F0 F1 (by decide), key_ne hm F0 F3 (by decide), key_ne hm F0 F4 (by decide), key_ne hm F1 F3 (by decide),
      key_ne hm F1 F4 (by decide)⟩, (ld_len hload F3).symm ▸ hd.tokLen, f', ?_, ?_, ?_, ?_, p', ?_, ?_, ?_,
    fun hns => ?_, fun k h1 h2 h3 h4 => ?_⟩
  · rw [ld_key hload F0 48 (by rw [lf]; decide), a136]; exact key_eq_iff.mp hd.vaultKey
  · rw [rf' 112 (by decide), hs]; exact hd.last'
  · unfold accN; rw [rf' 120 (by decide), rf' 128 (by decide), hs]; exact hd.acc'
  · exact (sched_carry _ _).symm
  · rw [rf' 144 (by decide), pd, ho]; exact hd.paid'
  · unfold markN; rw [rp' 80 (by decide), rp' 88 (by decide), hs]; exact hd.mark'
  · rw [rp' 96 (by decide)]; exact hd.rewards'
  · rw [ho, ← hdue]
    exact tokMove_of_moved hm hsp hf hload hstore F4 F3 (hF 6 (by decide)) (by decide) hmv (by hw_tac) (by hw_tac)
  · have := hd.pda (Signed s) pid hm.signers (fun h => hns ((hsg _).mpr h))
    rw [ld_u8 hload F0 8 (by rw [lf]; decide), a96]
    exact this
  · by_cases hk : ∃ i, Full s i ∧ keyAt s (entry s i) = k
    · obtain ⟨i, hi, rfl⟩ := hk
      have n0 : i ≠ 0 := fun e => h1 (e ▸ rfl)
      have n1 : i ≠ 1 := fun e => h2 (e ▸ rfl)
      have n3 : i ≠ 3 := fun e => h3 (e ▸ rfl)
      have n4 : i ≠ 4 := fun e => h4 (e ▸ rfl)
      exact (sameExcept_of_frame hl hsp hf hload hstore hi (rs := []) (by hw_tac)).same
    · rw [hstore.2 k (fun i hi e => hk ⟨i, hi, e⟩)]; exact Account.Same.refl _

end

/-! ## Stake -/

/-- A position's amount, mark and rewards before a Stake: nothing for an account not yet tagged. -/
def priorOf (a : Account) : Nat × Nat × Nat :=
  if a.u64 0 = 0 then (0, 0, 0) else ((a.u64 72).toNat, markN a, (a.u64 96).toNat)

/-- A Stake on the chain: the farm `f`'s schedule is brought up to the slot; the account `p` of the program, new
(first word 0) or already a position of `f` owned by `u`, is settled and becomes a position of `f` owned by the
signer `u` with `amt` more; `amt` moves from the token account `t`, on `u`'s authority, into the farm's stake vault
`v`; the farm's total goes up by `amt`. -/
structure StakeStep (pid : Key) (sg : Key → Prop) (slot : UInt64) (c c' : Chain) (f p u t v : Key) (amt : Nat) :
    Prop where
  farm : IsFarm adapter pid c f
  vault : v = (c f).key 16
  signed : sg u
  userKey : ¬ IsPda pid u
  posAcc : (c p).owner = pid ∧ (c p).len = 104
  posCase : (c p).u64 0 = 0 ∨ ((c p).u64 0 = posMagic ∧ (c p).key 8 = f ∧ (c p).key 40 = u)
  keys : f ≠ p ∧ f ≠ t ∧ f ≠ v ∧ p ≠ t ∧ p ≠ v
  tokLen : 165 ≤ (c t).len
  farm' : SameExcept (c' f) (c f) [(136, 8), (128, 8), (120, 8), (112, 8)]
  last' : ((c' f).u64 112).toNat = (sched (c f) slot).1
  acc' : accN (c' f) = (sched (c f) slot).2.1
  carry' : (0 : Nat) = (sched (c f) slot).2.2
  total' : ((c' f).u64 136).toNat = ((c f).u64 136).toNat + amt
  pos' : IsPosRec pid c' p ∧ (c' p).key 8 = f ∧ (c' p).key 40 = u
  amount' : ((c' p).u64 72).toNat = (priorOf (c p)).1 + amt
  mark' : markN (c' p) = (sched (c f) slot).2.1
  rewards' : ((c' p).u64 96).toNat = (priorOf (c p)).2.2 +
    earnedSpec (priorOf (c p)).1 (priorOf (c p)).2.1 (sched (c f) slot).2.1 accS
  move : TokMove c c' t v u amt
  mintOk : 72 ≤ (c v).len.toNat → MintAllowed c v
  rest : ∀ k, k ≠ f → k ≠ p → k ≠ t → k ≠ v → (c' k).Same (c k)

section
variable {c c' : Chain} {s s' : SvmState} {pid : Key} {sg : Key → Prop}

theorem lift_stake (hm : Machine s pid) (hsg : ∀ k, sg k ↔ Signed s k) (hload : Loads c s) (hstore : Stores c s s' c')
    (hF : ∀ i < 8, Full s i) {amount : UInt64}
    (hd : StakeDone (entry s 0) (entry s 1) (entry s 2) (entry s 3) (entry s 4) (entry s 5)
      (dataPtr s + dataLen s) amount s s') :
    StakeStep pid sg s.slot c c' (keyAt s (entry s 0)) (keyAt s (entry s 1)) (keyAt s (entry s 2))
      (keyAt s (entry s 3)) (keyAt s (entry s 4)) amount.toNat := by
  have hl := hm.laid
  have hsp : s.stackSp.toNat ≤ 0x400000000 := by rw [hm.stack]; decide
  have F0 := hF 0 (by decide); have F1 := hF 1 (by decide); have F2 := hF 2 (by decide)
  have F3 := hF 3 (by decide); have F4 := hF 4 (by decide)
  have hfarm := isFarm_of_ok hm hload F0 hd.farmOk
  have hf := hd.frame
  have f' : SameExcept (c' (keyAt s (entry s 0))) (c (keyAt s (entry s 0))) [(136, 8), (128, 8), (120, 8), (112, 8)] :=
    sameExcept_of_frame hl hsp hf hload hstore F0 (by hw_tac)
  have p' : SameExcept (c' (keyAt s (entry s 1))) (c (keyAt s (entry s 1)))
      [(0, 8), (8, 32), (40, 32), (72, 8), (80, 8), (88, 8), (96, 8)] :=
    sameExcept_of_frame hl hsp hf hload hstore F1 (by hw_tac)
  obtain ⟨-, po, plen⟩ := hd.posAccount
  have hpo : (c (keyAt s (entry s 1))).owner = pid := owner_pid hm hload F1 po
  have hpl : (c (keyAt s (entry s 1))).len = 104 := (ld_len hload F1).trans plen
  have lf : (s.readU64 (entry s 0 + 80)).toNat = 152 := by rw [← ld_len hload F0, hfarm.2.1]; rfl
  have lf' : (s'.readU64 (entry s 0 + 80)).toNat = 152 := by rw [← st_len hstore F0, f'.2.1, hfarm.2.1]; rfl
  have lp : (s.readU64 (entry s 1 + 80)).toNat = 104 := by rw [plen]; rfl
  have lp' : (s'.readU64 (entry s 1 + 80)).toNat = 104 := by rw [← st_len hstore F1, p'.2.1, hpl]; rfl
  have rf : ∀ o : UInt64, o.toNat + 8 ≤ 152 →
      (c (keyAt s (entry s 0))).u64 o = s.readU64 (entry s 0 + (88 + o)) := fun o ho => by
    rw [ld_u64 hload F0 o (by rw [lf]; exact ho), UInt64.add_assoc]
  have rf' : ∀ o : UInt64, o.toNat + 8 ≤ 152 →
      (c' (keyAt s (entry s 0))).u64 o = s'.readU64 (entry s 0 + (88 + o)) := fun o ho => by
    rw [st_u64 hstore F0 o (by rw [lf']; exact ho), UInt64.add_assoc]
  have rp : ∀ o : UInt64, o.toNat + 8 ≤ 104 →
      (c (keyAt s (entry s 1))).u64 o = s.readU64 (entry s 1 + (88 + o)) := fun o ho => by
    rw [ld_u64 hload F1 o (by rw [lp]; exact ho), UInt64.add_assoc]
  have rp' : ∀ o : UInt64, o.toNat + 8 ≤ 104 →
      (c' (keyAt s (entry s 1))).u64 o = s'.readU64 (entry s 1 + (88 + o)) := fun o ho => by
    rw [st_u64 hstore F1 o (by rw [lp']; exact ho), UInt64.add_assoc]
  have hs := sched_eq hload F0 lf s.slot
  have a104 : entry s 0 + 88 + 16 = entry s 0 + 104 := by rw [UInt64.add_assoc]; rfl
  have a96 : entry s 1 + 88 + 8 = entry s 1 + 96 := by rw [UInt64.add_assoc]; rfl
  have a128 : entry s 1 + 88 + 40 = entry s 1 + 128 := by rw [UInt64.add_assoc]; rfl
  have m0 : (c (keyAt s (entry s 1))).u64 0 = s.readU64 (entry s 1 + 88) := rp 0 (by decide)
  have hprior : priorOf (c (keyAt s (entry s 1))) = prior s (entry s 1) := by
    unfold priorOf prior markN markOf
    rw [m0]
    split
    · rfl
    · rw [rp 72 (by decide), rp 80 (by decide), rp 88 (by decide), rp 96 (by decide)]; rfl
  refine ⟨hfarm, ?_, (hsg _).mpr ⟨2, F2, hd.userSigned, rfl⟩, hm.keysHeld _ ⟨2, F2, hd.userSigned, rfl⟩, ⟨hpo, hpl⟩, ?_,
    ⟨key_ne hm F0 F1 (by decide), key_ne hm F0 F3 (by decide), key_ne hm F0 F4 (by decide), key_ne hm F1 F3 (by decide),
      key_ne hm F1 F4 (by decide)⟩, (ld_len hload F3).symm ▸ hd.tokLen, f', ?_, ?_, ?_, ?_,
    ⟨⟨p'.1.trans hpo, p'.2.1.trans hpl, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    mintAllowed_of_tok hload F4 (hF 5 (by decide)) hd.moved.dstMint hd.mintOk, fun k h1 h2 h3 h4 => ?_⟩
  · rw [ld_key hload F0 16 (by rw [lf]; decide), a104]; exact key_eq_iff.mp hd.vaultKey
  · rcases hd.posCase with ⟨h0, -⟩ | hok
    · exact Or.inl (m0.trans h0)
    · obtain ⟨hp, hpf, hpo', -⟩ := pos_of_ok hm hload F1 F2 hok
      exact Or.inr ⟨hp.2.2, hpf, hpo'⟩
  · rw [rf' 112 (by decide), hs]; exact hd.last'
  · unfold accN; rw [rf' 120 (by decide), rf' 128 (by decide), hs]; exact hd.acc'
  · exact (sched_carry _ _).symm
  · rw [rf' 136 (by decide), rf 136 (by decide)]; exact hd.total'
  · rw [rp' 0 (by decide)]; exact hd.magic'
  · rw [st_key hstore F1 8 (by rw [lp']; decide), a96]; exact key_eq_iff.mp hd.farm'
  · rw [st_key hstore F1 40 (by rw [lp']; decide), a128]; exact key_eq_iff.mp hd.owner'
  · rw [rp' 72 (by decide), hprior]; exact hd.amount'
  · unfold markN; rw [rp' 80 (by decide), rp' 88 (by decide), hs]; exact hd.mark'
  · rw [rp' 96 (by decide), hprior, hs]; exact hd.rewards'
  · exact tokMove_of_moved hm hsp hf hload hstore F3 F4 F2 (by decide) hd.moved (by hw_tac) (by hw_tac)
  · by_cases hk : ∃ i, Full s i ∧ keyAt s (entry s i) = k
    · obtain ⟨i, hi, rfl⟩ := hk
      have n0 : i ≠ 0 := fun e => h1 (e ▸ rfl)
      have n1 : i ≠ 1 := fun e => h2 (e ▸ rfl)
      have n3 : i ≠ 3 := fun e => h3 (e ▸ rfl)
      have n4 : i ≠ 4 := fun e => h4 (e ▸ rfl)
      exact (sameExcept_of_frame hl hsp hf hload hstore hi (rs := []) (by hw_tac)).same
    · rw [hstore.2 k (fun i hi e => hk ⟨i, hi, e⟩)]; exact Account.Same.refl _

end

/-! ## Open -/

/-- A vault as Open accepts it: a token account of SPL Token or of Token-2022, of 165 bytes or of 170 with the
immutable-owner extension alone, whose token owner is `A`, with no delegate, initialized and not frozen, not
native, with no close authority. -/
def IsVault (a : Account) (A : Key) : Prop :=
  IsTokenProgram a.owner ∧ (a.len = 165 ∨ (a.len = 170 ∧ a.u8 165 = 2 ∧ a.u32 166 = 7)) ∧ tokenOwner a = A ∧
  a.u32 72 = 0 ∧ a.u8 108 = 1 ∧ a.u32 109 = 0 ∧ a.u32 129 = 0

theorem IsVault.le {a : Account} {A : Key} (h : IsVault a A) : 165 ≤ a.len :=
  h.2.1.elim (fun e => e ▸ UInt64.le_refl _) (fun e => e.1 ▸ (by decide))

theorem le72 {L : UInt64} (h : 165 ≤ L) : 72 ≤ L.toNat := Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp h)

/-- A vault is a token account. -/
theorem IsVault.token {a : Account} {A : Key} (h : IsVault a A) : IsToken a :=
  ⟨h.1, h.2.1.elim Or.inl (fun e => Or.inr ⟨e.1 ▸ (by decide), e.1 ▸ (by decide), e.2.1⟩),
    by rw [h.2.2.2.2.1]; decide⟩

section
variable {c : Chain} {s : SvmState}

theorem vault_of_ok (hload : Loads c s) {i a : Nat} (hi : Full s i) (h : VaultOk s (entry s i) (entry s a)) :
    IsVault (c (keyAt s (entry s i))) (keyAt s (entry s a)) := by
  obtain ⟨ho, hlen, hk, hd, hst, hn, hc⟩ := h
  have l : 165 ≤ (s.readU64 (entry s i + 80)).toNat := by
    rcases hlen with e | ⟨e, -⟩ <;> rw [e] <;> decide
  have e : ∀ o v : UInt64, 88 + o = v → entry s i + 88 + o = entry s i + v := fun o v h => by
    rw [UInt64.add_assoc, h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ld_owner hload hi]
    exact ho.elim (fun h1 => Or.inl (tokenProgram_key_iff.mp h1)) (fun h2 => Or.inr (token2022_key_iff.mp h2))
  · rcases hlen with e1 | ⟨e1, e2, e3⟩
    · exact Or.inl ((ld_len hload hi).trans e1)
    · have l' : (s.readU64 (entry s i + 80)).toNat = 170 := by rw [e1]; rfl
      refine Or.inr ⟨(ld_len hload hi).trans e1, ?_, ?_⟩
      · rw [ld_u8 hload hi 165 (by rw [l']; decide), e 165 253 rfl]; exact e2
      · rw [ld_u32 hload hi 166 (by rw [l']; decide), e 166 254 rfl]; exact e3
  · unfold tokenOwner
    rw [ld_key hload hi 32 (Nat.le_trans (by decide) l), e 32 120 rfl]; exact (key_eq_iff.mp hk).symm
  · rw [ld_u32 hload hi 72 (Nat.le_trans (by decide) l), e 72 160 rfl]; exact hd
  · rw [ld_u8 hload hi 108 (Nat.le_trans (by decide) l), e 108 196 rfl]; exact hst
  · rw [ld_u32 hload hi 109 (Nat.le_trans (by decide) l), e 109 197 rfl]; exact hn
  · rw [ld_u32 hload hi 129 (Nat.le_trans (by decide) l), e 129 217 rfl]; exact hc

end

/-- An Open on the chain: the account `f` of the program, not yet a farm (first word 0), becomes a farm with the
stake vault `sv` and the reward vault `v`, two different token accounts that are vaults of the authority `A`; `A`
did not sign and is the address the seeds `["farm", f, bump]` derive; the schedule starts no earlier than the
slot; exactly the funded amount moves from the token account `t`, on the authority of `u`, into the reward vault;
the farm starts with nothing accrued, nothing staked and nothing paid. -/
structure OpenStep (pid : Key) (sg : Key → Prop) (slot : UInt64) (c c' : Chain) (f u t v sv A : Key) : Prop where
  wasNew : (c f).owner = pid ∧ (c f).len = 152 ∧ (c f).u64 0 = 0
  unsigned : ¬ sg A
  funder : sg u ∧ ¬ IsPda pid u
  pda : createProgramAddress [tagBytes tagAuth, f, ⟨#[(c' f).u8 8]⟩] pid = some A
  stakeVault : IsVault (c sv) A
  rewardVault : IsVault (c v) A
  keys : sv ≠ v ∧ f ≠ t ∧ f ≠ v ∧ f ≠ sv ∧ sv ≠ t
  tokLen : 165 ≤ (c t).len
  farm' : IsFarm adapter pid c' f ∧ (c' f).key 16 = sv ∧ (c' f).key 48 = v
  schedule : slot.toNat ≤ ((c' f).u64 88).toNat ∧ ((c' f).u64 88).toNat < ((c' f).u64 96).toNat
  budget : 0 < adapter.funded (c' f) ∧ adapter.funded (c' f) < 2 ^ 64
  last' : (c' f).u64 112 = (c' f).u64 88
  zero' : (c' f).u64 120 = 0 ∧ (c' f).u64 128 = 0 ∧ (c' f).u64 136 = 0 ∧ (c' f).u64 144 = 0
  move : TokMove c c' t v u (adapter.funded (c' f))
  mintOk : 72 ≤ (c v).len.toNat → MintAllowed c v
  rest : ∀ k, k ≠ f → k ≠ t → k ≠ v → (c' k).Same (c k)

section
variable {c c' : Chain} {s s' : SvmState} {pid : Key} {sg : Key → Prop}

theorem lift_open (hm : Machine s pid) (hsg : ∀ k, sg k ↔ Signed s k) (hload : Loads c s) (hstore : Stores c s s' c')
    (hF : ∀ i < 8, Full s i)
    (hd : OpenDone (entry s 0) (entry s 1) (entry s 2) (entry s 3) (entry s 4) (entry s 5) (entry s 6) (entry s 7)
      (dataPtr s + dataLen s) (dataPtr s) s s') :
    OpenStep pid sg s.slot c c' (keyAt s (entry s 0)) (keyAt s (entry s 1)) (keyAt s (entry s 2))
      (keyAt s (entry s 3)) (keyAt s (entry s 7)) (keyAt s (entry s 5)) := by
  have hl := hm.laid
  have hsp : s.stackSp.toNat ≤ 0x400000000 := by rw [hm.stack]; decide
  have F0 := hF 0 (by decide); have F1 := hF 1 (by decide); have F2 := hF 2 (by decide)
  have F3 := hF 3 (by decide); have F5 := hF 5 (by decide); have F7 := hF 7 (by decide)
  have hf := hd.frame
  have f' : SameExcept (c' (keyAt s (entry s 0))) (c (keyAt s (entry s 0)))
      [(8, 8), (0, 8), (48, 32), (16, 32), (112, 8), (104, 8), (96, 8), (88, 8), (80, 8), (144, 8), (136, 8),
        (128, 8), (120, 8)] :=
    sameExcept_of_frame hl hsp hf hload hstore F0 (by hw_tac)
  have ho : (c (keyAt s (entry s 0))).owner = pid := owner_pid hm hload F0 hd.farmOwner
  have hlen : (c (keyAt s (entry s 0))).len = 152 := (ld_len hload F0).trans hd.farmLen
  have lf : (s.readU64 (entry s 0 + 80)).toNat = 152 := by rw [hd.farmLen]; rfl
  have lf' : (s'.readU64 (entry s 0 + 80)).toNat = 152 := by rw [← st_len hstore F0, f'.2.1, hlen]; rfl
  have rf' : ∀ o : UInt64, o.toNat + 8 ≤ 152 →
      (c' (keyAt s (entry s 0))).u64 o = s'.readU64 (entry s 0 + (88 + o)) := fun o ho => by
    rw [st_u64 hstore F0 o (by rw [lf']; exact ho), UInt64.add_assoc]
  have a104 : entry s 0 + 88 + 16 = entry s 0 + 104 := by rw [UInt64.add_assoc]; rfl
  have a136 : entry s 0 + 88 + 48 = entry s 0 + 136 := by rw [UInt64.add_assoc]; rfl
  have a96 : entry s 0 + 88 + 8 = entry s 0 + 96 := by rw [UInt64.add_assoc]; rfl
  have r80 : (c' (keyAt s (entry s 0))).u64 80 = s.readU64 (dataPtr s + 2) := (rf' 80 (by decide)).trans hd.rate'
  have r88 : (c' (keyAt s (entry s 0))).u64 88 = s.readU64 (dataPtr s + 10) := (rf' 88 (by decide)).trans hd.start'
  have r96 : (c' (keyAt s (entry s 0))).u64 96 = s.readU64 (dataPtr s + 18) := (rf' 96 (by decide)).trans hd.end'
  have hfund : adapter.funded (c' (keyAt s (entry s 0))) = budgetOf s (dataPtr s) := by
    show (_ : Nat) * (_ - _) = _
    rw [r80, r88, r96]; rfl
  have huns : ¬ Signed s (keyAt s (entry s 5)) := by
    rintro ⟨i, hi, hflag, hkey⟩
    have := hm.distinct i 5 hi F5 hkey
    subst this
    exact hflag hd.authUnsigned
  obtain ⟨b, hb, hmv⟩ := hd.funded
  refine ⟨⟨ho, hlen, ?_⟩, fun h => huns ((hsg _).mp h),
    ⟨(hsg _).mpr ⟨1, F1, hd.funderSigned, rfl⟩, hm.keysHeld _ ⟨1, F1, hd.funderSigned, rfl⟩⟩, ?_,
    vault_of_ok hload F7 hd.stakeVaultOk, vault_of_ok hload F3 hd.rewardVaultOk,
    ⟨key_ne hm F7 F3 (by decide), key_ne hm F0 F2 (by decide), key_ne hm F0 F3 (by decide), key_ne hm F0 F7 (by decide),
      key_ne hm F7 F2 (by decide)⟩, (ld_len hload F2).symm ▸ hd.tokLen,
    ⟨⟨f'.1.trans ho, f'.2.1.trans hlen, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_,
    mintAllowed_of_tok hload F3 (hF 4 (by decide)) hmv.dstMint hd.tokenOk.2, fun k h1 h2 h3 => ?_⟩
  · rw [ld_u64 hload F0 0 (by rw [lf]; decide), UInt64.add_zero]; exact hd.farmNew
  · have := hd.pda (Signed s) pid hm.signers huns
    rw [st_u8 hstore F0 8 (by rw [lf']; decide), a96, mem_of_readU64_byte hd.bump']
    exact this
  · rw [rf' 0 (by decide)]; exact hd.magic'
  · rw [st_key hstore F0 16 (by rw [lf']; decide), a104]; exact key_eq_iff.mp hd.stakeVault'
  · rw [st_key hstore F0 48 (by rw [lf']; decide), a136]; exact key_eq_iff.mp hd.rewardVault'
  · rw [r88, r96]; exact hd.schedule
  · rw [hfund]; exact hd.budget
  · rw [r88, rf' 112 (by decide)]; exact hd.last'
  · rw [rf' 120 (by decide)]; exact hd.acc'
  · rw [rf' 128 (by decide)]; exact hd.carry'
  · rw [rf' 136 (by decide)]; exact hd.total'
  · rw [rf' 144 (by decide)]; exact hd.paid'
  · rw [hfund, ← hb]
    exact tokMove_of_moved hm hsp hf hload hstore F2 F3 F1 (by decide) hmv (by hw_tac) (by hw_tac)
  · by_cases hk : ∃ i, Full s i ∧ keyAt s (entry s i) = k
    · obtain ⟨i, hi, rfl⟩ := hk
      have n0 : i ≠ 0 := fun e => h1 (e ▸ rfl)
      have n2 : i ≠ 2 := fun e => h2 (e ▸ rfl)
      have n3 : i ≠ 3 := fun e => h3 (e ▸ rfl)
      exact (sameExcept_of_frame hl hsp hf hload hstore hi (rs := []) (by hw_tac)).same
    · rw [hstore.2 k (fun i hi e => hk ⟨i, hi, e⟩)]; exact Account.Same.refl _

end

/-! ## Every step is one of the four -/

inductive FarmStep (pid : Key) (sg : Key → Prop) (slot : UInt64) (c c' : Chain) : Prop
  | openFarm {f u t v sv A : Key} : OpenStep pid sg slot c c' f u t v sv A → FarmStep pid sg slot c c'
  | stake {f p u t v : Key} {amt : Nat} : StakeStep pid sg slot c c' f p u t v amt → FarmStep pid sg slot c c'
  | claim {f p u t v A : Key} : ClaimStep pid sg slot c c' f p u t v A → FarmStep pid sg slot c c'
  | exit {f p u t v A : Key} : ExitStep pid sg c c' f p u t v A → FarmStep pid sg slot c c'

/-- Every step of the program, whatever its input, is an Open, a Stake, a Claim or an Exit. -/
theorem lift {pid : Key} {sg : Key → Prop} {slot : UInt64} {c c' : Chain}
    (h : Step (ofSource entrypoint) pid sg slot c c') : FarmStep pid sg slot c c' := by
  obtain ⟨s, s', hm, hsg, rfl, hload, -, hrun, hstore, -⟩ := h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ix, progId, hparse, hout⟩ := entrypoint_ok hm.token hm.token2022 hrun
  obtain ⟨hF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hix, -, rfl⟩ := parse8_entries hparse
  rcases hout (layout_of_machine hm hF) with ⟨-, -, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩
  · rw [hix] at hd; exact .openFarm (lift_open hm hsg hload hstore hF hd)
  · exact .stake (lift_stake hm hsg hload hstore hF hd)
  · exact .claim (lift_claim hm hsg hload hstore hF hd)
  · exact .exit (lift_exit hm hsg hload hstore hF hd)

end LeanFarms
