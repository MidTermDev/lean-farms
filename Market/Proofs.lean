import Market.Program
import Spec.ZeroWords

/-!
# The market program: what each instruction does, proven of its Lean source

Theorems about the functions of `Market/Program.lean` as lean-svm runs them (`SvmState`, the semantics the program
is compiled from), stated over one successful run of a handler, after the account walk (each handler takes the
accounts the entrypoint found). Kit's blocks and their theorems are used throughout; every theorem rests on Lean's
three standard axioms alone (`make proofs` prints them).

`f8 s a o`, `f32 s a o`, `f64 s a o` and `fkey s a o` are the byte, 32-bit word, 64-bit word and 32-byte key at
offset `o` of account `a`'s data in state `s`; `akey s a` is account `a`'s address; `bal s a` its lamports.

What is proven (DESIGN.md §2.8):

* `submit_ok`, `award_ok`, `veto_ok`, `postCommon_ok`, `initConfig_ok`, `setConfig_ok`: what each checked, what
  it wrote, and that it wrote nothing outside one account's data (`WritesIn`): no lamports move.
* `releaseSol_ok`: a SOL payout happens only on an AWARDED bounty whose veto window is over, to the recorded winner,
  fee vault and sponsor; `a = lamports − base`, `⌊a/20⌋` to the fee vault, `a − ⌊a/20⌋` to the winner, `base`
  to the sponsor, the bounty left with 0, the four balances' total unchanged, and nothing else written but the
  bounty's data.
* `refundSol_ok`: a SOL refund happens only on an OPEN bounty, to its recorded sponsor, after `expiry + grace` or
  with the sponsor's signature and no submission; all its lamports go to the sponsor.
* `releaseLean_checks`, `refundLean_checks`: what a $LEAN payout or refund checked before it made any call
  (the same conditions, and the recorded vault, Token-2022, the vault's mint).
* `postLean_pda`: under Agave's signer rule (`AgaveSigners`), the vault's owner is the address of the seeds
  `["vlt1", bounty, bump]` with the market's id, so the vault belongs to this bounty alone; `model_*` show a
  model runtime that lets such calls succeed satisfies every hypothesis it takes.
* No instruction but Award sets state AWARDED: Post writes OPEN, Veto writes OPEN, Submit keeps the state, Release
  and Refund leave the account empty; InitConfig and SetConfig write only a 200-byte config.

That funds reach a payee only through an Award is the conjunction of these, argued here, not a theorem about
sequences of transactions: escrow leaves a bounty only in Release (to the `winner` that only Award writes, and
only the checker signs Award) or in Refund (to the sponsor and `refund_to` that only Post writes).

Not proven here: what the token programs do in a $LEAN payout (tested in LiteSVM, tests/), the entrypoint's walk,
and that the compiled bytes do what the source says: `make prove` (the kit's `lsk prove` steps) did NOT prove either
build (DEVIATIONS.md, "Proof status"), so the bytecode is tested, not proven.
-/

open LeanSVM Kit Market LeanSVM.CPI

namespace Market.Proofs

/-! ## Reading an account's fields -/

abbrev f8 (s : SvmState) (a : AccountView) (o : UInt64) : UInt8 := s.readU8 (a + 88 + o)
abbrev f32 (s : SvmState) (a : AccountView) (o : UInt64) : UInt32 := s.readU32 (a + 88 + o)
abbrev f64 (s : SvmState) (a : AccountView) (o : UInt64) : UInt64 := s.readU64 (a + 88 + o)
abbrev fkey (s : SvmState) (a : AccountView) (o : UInt64) := key s (a + 88 + o)
abbrev akey (s : SvmState) (a : AccountView) := key s (a + 8)

/-! ## Where a step writes

`WritesIn lo hi m`: when `m` succeeds, no byte outside `[lo, hi)` changed, and nothing else of the state but the
log. Steps compose (`WritesIn.bind`), reads write nothing, and each store is placed by `addr_omega`. -/

def WritesIn {α : Type} (lo hi : UInt64) (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → (∀ x, x < lo ∨ hi ≤ x → s'.mem x = s.mem x) ∧
    { s' with mem := s.mem, logs := s.logs } = s

theorem WritesIn.bind {α β : Type} {lo hi : UInt64} {m : SolanaM α} {f : α → SolanaM β}
    (hm : WritesIn lo hi m) (hf : ∀ a, WritesIn lo hi (f a)) : WritesIn lo hi (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  obtain ⟨m1, r1⟩ := hm s a s1 h1
  obtain ⟨m2, r2⟩ := hf a s1 b s' h2
  refine ⟨fun x hx => (m2 x hx).trans (m1 x hx), ?_⟩
  cases s; cases s1; cases s'
  simp only [SvmState.mk.injEq] at r1 r2 ⊢
  obtain ⟨-, -, a1, a2, a3, a4, a5, a6, a7⟩ := r1
  obtain ⟨-, -, b1, b2, b3, b4, b5, b6, b7⟩ := r2
  subst_vars; simp

theorem WritesIn.same {α : Type} {lo hi : UInt64} {m : SolanaM α} (h : ∀ s a s', m s = .ok a s' → s' = s) :
    WritesIn lo hi m := by
  intro s a s' e; cases h s a s' e; exact ⟨fun _ _ => rfl, rfl⟩

theorem WritesIn.ite {α : Type} {lo hi : UInt64} {c : Prop} [Decidable c] {m n : SolanaM α}
    (hm : WritesIn lo hi m) (hn : WritesIn lo hi n) : WritesIn lo hi (if c then m else n) := by
  split <;> assumption

theorem WritesIn.dite {α : Type} {lo hi : UInt64} {c : Prop} [Decidable c] {m : c → SolanaM α} {n : ¬c → SolanaM α}
    (hm : ∀ h, WritesIn lo hi (m h)) (hn : ∀ h, WritesIn lo hi (n h)) :
    WritesIn lo hi (if h : c then m h else n h) := by
  split <;> simp_all

theorem WritesIn.pure {α : Type} {lo hi : UInt64} (a : α) : WritesIn lo hi (pure a : SolanaM α) :=
  WritesIn.same fun _ _ _ h => (pure_ok h).2

theorem WritesIn.store8 {lo hi p : UInt64} {v : UInt8} (h1 : lo ≤ p) (h2 : p < hi) :
    WritesIn lo hi (rawStoreU8 p v) := by
  intro s a s' h; cases h
  refine ⟨fun x hx => mem_writeU8_ne s p x v (by intro e; subst e; rcases hx with hx | hx <;> addr_omega), rfl⟩

theorem WritesIn.store32 {lo hi p : UInt64} {v : UInt32} (h1 : lo ≤ p) (h2 : p.toNat + 4 ≤ hi.toNat) :
    WritesIn lo hi (rawStoreU32 p v) := by
  intro s a s' h; cases h
  have := hi.toNat_lt
  have hp : p ≤ 0xFFFFFFFFFFFFFFFB := by addr_omega
  refine ⟨fun x hx => mem_writeU32_outside s p x v hp (by rcases hx with hx | hx <;> addr_omega), rfl⟩

theorem WritesIn.store64 {lo hi p : UInt64} {v : UInt64} (h1 : lo ≤ p) (h2 : p.toNat + 8 ≤ hi.toNat) :
    WritesIn lo hi (rawStoreU64 p v) := by
  intro s a s' h; cases h
  have := hi.toNat_lt
  have hp : p ≤ 0xFFFFFFFFFFFFFFF7 := by addr_omega
  refine ⟨fun x hx => mem_writeU64_outside s p x v hp (by rcases hx with hx | hx <;> addr_omega), rfl⟩

theorem WritesIn.copyKey {lo hi dst src : UInt64} (h1 : lo ≤ dst) (h2 : dst.toNat + 32 ≤ hi.toNat) :
    WritesIn lo hi (Kit.copyKey dst src) := by
  intro s a s' h
  have := hi.toNat_lt
  have hb : dst ≤ 0xFFFFFFFFFFFFFFDF := by addr_omega
  obtain ⟨-, hm, hr⟩ := copyKey_ok hb h
  refine ⟨fun x hx => hm x (by unfold Outside32; rcases hx with hx | hx <;> addr_omega), ?_⟩
  rw [← hr]

theorem frame_logs {s s' : SvmState} (h : { s' with mem := s.mem } = s) :
    { s' with mem := s.mem, logs := s.logs } = s := by
  cases s; cases s'; simp only [SvmState.mk.injEq] at h ⊢; simp_all

theorem zw_frame (b : UInt64) : ∀ (n : Nat) (o : UInt64) (s : SvmState),
    { Spec.zw s b o n with mem := s.mem } = s := by
  intro n
  induction n with
  | zero => intro o s; rfl
  | succ k ih =>
    intro o s
    have h := ih (o + 8) (s.writeU64 (b + o) 0)
    simp only [Spec.zw]
    revert h
    generalize Spec.zw (s.writeU64 (b + o) 0) b (o + 8) k = z
    intro h
    cases s; cases z
    simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SvmState.mk.injEq] at h ⊢
    simp_all

theorem zw_mem (b : UInt64) : ∀ (n : Nat) (o : UInt64) (s : SvmState) (x : UInt64),
    (b + o).toNat + 8 * n < 2 ^ 64 → (x.toNat < (b + o).toNat ∨ (b + o).toNat + 8 * n ≤ x.toNat) →
    (Spec.zw s b o n).mem x = s.mem x := by
  intro n
  induction n with
  | zero => intro o s x _ _; rfl
  | succ k ih =>
    intro o s x hb hx
    have e : b + (o + 8) = b + o + 8 := by rw [UInt64.add_assoc]
    simp only [Spec.zw]
    generalize hp : b + o = p at hb hx e ⊢
    have hp8 : (p + 8).toNat = p.toNat + 8 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt] <;> simp <;> omega
    rw [ih (o + 8) _ x (by rw [e, hp8]; omega) (by rw [e, hp8]; omega)]
    refine mem_writeU64_outside s p x 0 (UInt64.le_iff_toNat_le.mpr (by simp; omega)) ?_
    rcases hx with hx | hx
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr hx)
    · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hp8]; omega))

theorem WritesIn.zeroWords {lo hi b o n : UInt64} (h1 : lo ≤ b + o) (h2 : (b + o).toNat + 8 * n.toNat ≤ hi.toNat) :
    WritesIn lo hi (CPI.zeroWords b o n) := by
  intro s a s' h
  rw [Spec.zeroWords_apply] at h; cases h
  have := hi.toNat_lt
  exact ⟨fun x hx => zw_mem b n.toNat o s x (by omega) (by rcases hx with hx | hx <;> addr_omega),
    frame_logs (zw_frame b _ o s)⟩

theorem WritesIn.log64 {lo hi : UInt64} (a b c d e : UInt64) : WritesIn lo hi (sysLog64 a b c d e) := by
  intro s u s' h; cases h; exact ⟨fun _ _ => rfl, rfl⟩

/-! Reads and checks write nothing. -/

theorem pubkeyEq_same (p q : Ptr) : ∀ s a s', pubkeyEq p q s = .ok a s' → s' = s := by
  intro s a s' h; rw [pubkeyEq_eq] at h; cases h; rfl
theorem checkedAdd64_same (a b : UInt64) : ∀ s r s', checkedAdd64 a b s = .ok r s' → s' = s :=
  fun _ _ _ h => (checkedAdd64_ok h).2.2
theorem checkedSub64_same (a b e : UInt64) : ∀ s r s', checkedSub64 a b e s = .ok r s' → s' = s :=
  fun _ _ _ h => (checkedSub64_ok h).2.2

/-! ## Small lemmas -/

theorem load32_ok {β : Type} {p : Ptr} {f : UInt32 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU32 p >>= f) s = .ok b s') : f (s.readU32 p) s = .ok b s' := h

theorem WritesIn.run {α : Type} {lo hi : UInt64} {m : SolanaM α} {s s' : SvmState} {a : α} (h : m s = .ok a s')
    (hw : WritesIn lo hi m) :
    (∀ x, x < lo ∨ hi ≤ x → s'.mem x = s.mem x) ∧ { s' with mem := s.mem, logs := s.logs } = s :=
  hw s a s' h

theorem read64_frame {s s' : SvmState} {lo hi p : UInt64} (h : ∀ x, x < lo ∨ hi ≤ x → s'.mem x = s.mem x)
    (hp : p.toNat + 8 ≤ lo.toNat ∨ hi.toNat ≤ p.toNat) (nw : p.toNat + 8 < 2 ^ 64) : s'.readU64 p = s.readU64 p :=
  readU64_congr fun k hk => h _ (by rcases hp with hp | hp <;> addr_omega)

theorem key_frame {s s' : SvmState} {lo hi p : UInt64} (h : ∀ x, x < lo ∨ hi ≤ x → s'.mem x = s.mem x)
    (hp : p.toNat + 32 ≤ lo.toNat ∨ hi.toNat ≤ p.toNat) (nw : p.toNat + 32 < 2 ^ 64) : key s' p = key s p := by
  have w : ∀ o : UInt64, o.toNat ≤ 24 → s'.readU64 (p + o) = s.readU64 (p + o) := fun o ho =>
    read64_frame h (by rcases hp with hp | hp <;> addr_omega) (by addr_omega)
  have w0 := w 0 (by decide); rw [UInt64.add_zero] at w0
  unfold key; rw [w0, w 8 (by decide), w 16 (by decide), w 24 (by decide)]

theorem readU32_writeU32_same (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).readU32 a = v := by
  apply UInt32.toNat_inj.mp
  obtain ⟨b0, b1, b2, b3⟩ := mem_writeU32_bytes s a v
  rw [readU32_toNat, b0, b1, b2, b3]
  have := v.toNat_lt
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt32.reduceToNat,
    Nat.reduceMod, Nat.reducePow]
  omega

theorem mem_writeU8_same (s : SvmState) (a : UInt64) (v : UInt8) : (s.writeU8 a v).mem a = v := by
  simp [SvmState.writeU8]

/-- A balance apart from both words a lamport move wrote reads the same after it. -/
theorem bal_frame {s s' : SvmState} {p q c : AccountView}
    (h : ∀ x, Outside x (p + ABI.accLamportsOffset) → Outside x (q + ABI.accLamportsOffset) → s'.mem x = s.mem x)
    (hp : Apart (p + 72) (c + 72)) (hq : Apart (q + 72) (c + 72)) : bal s' c = bal s c := by
  unfold bal Apart at *
  exact readU64_congr fun k hk => h _ (by unfold Outside; addr_omega) (by unfold Outside; addr_omega)

theorem Apart.symm' {a b : Ptr} (h : Apart a b) : Apart b a := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem requireNotKey_ok {acc : AccountView} {k : Ptr} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireNotKey acc k e s = .ok u s') : key s (acc + 8) ≠ key s k ∧ s' = s := by
  unfold requireNotKey AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
  obtain ⟨hn, hs⟩ := require_ok h
  exact ⟨fun e => by simp [e] at hn, hs⟩

/-! ## The checks: what each establishes, and that it writes nothing -/

theorem isToken2022_eq (p : Ptr) (s : SvmState) :
    isToken2022 p s = .ok (s.readU64 (p + 0) == TOKEN_2022_W0 && s.readU64 (p + 8) == TOKEN_2022_W1 &&
      s.readU64 (p + 16) == TOKEN_2022_W2 && s.readU64 (p + 24) == TOKEN_2022_W3) s := rfl

/-- The key at `p` is Token-2022's. -/
def IsT22 (s : SvmState) (p : Ptr) : Prop :=
  s.readU64 (p + 0) = TOKEN_2022_W0 ∧ s.readU64 (p + 8) = TOKEN_2022_W1 ∧ s.readU64 (p + 16) = TOKEN_2022_W2 ∧
    s.readU64 (p + 24) = TOKEN_2022_W3

theorem isToken2022_true {p : Ptr} {s : SvmState} (h : (s.readU64 (p + 0) == TOKEN_2022_W0 &&
    s.readU64 (p + 8) == TOKEN_2022_W1 && s.readU64 (p + 16) == TOKEN_2022_W2 &&
    s.readU64 (p + 24) == TOKEN_2022_W3) = true) : IsT22 s p := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem isToken2022_same (p : Ptr) : ∀ s a s', isToken2022 p s = .ok a s' → s' = s := by
  intro s a s' h; rw [isToken2022_eq] at h; cases h; rfl

theorem checkLeanAccount_ok {acc : AccountView} {mint : Ptr} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : checkLeanAccount acc mint e s = .ok u s') :
    IsT22 s (acc + 40) ∧ 165 ≤ s.readU64 (acc + 80) ∧ key s (acc + 88) = key s mint ∧ s.readU8 (acc + 196) = 1 ∧
    s' = s := by
  unfold checkLeanAccount AccountView.ownerPtr AccountView.dataLen AccountView.dataPtr AccountView.readDataU8 at h
  obtain ⟨b, s1, h1, h⟩ := bind_ok h; rw [isToken2022_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hl, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨b, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hm, hs⟩ := require_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨hst, hs⟩ := require_ok h
  exact ⟨isToken2022_true ho, by simpa using hl, by simpa using hm, by simpa [ABI.accDataOffset] using hst, hs⟩

theorem checkLeanAccount_same (acc : AccountView) (mint : Ptr) (e : UInt64) :
    ∀ s a s', checkLeanAccount acc mint e s = .ok a s' → s' = s := fun _ _ _ h => (checkLeanAccount_ok h).2.2.2.2

theorem checkSystemProg_ok' {sys : AccountView} {s s' : SvmState} {u : Unit} (h : checkSystemProg sys s = .ok u s') :
    key s (sys + 8) = (0, 0, 0, 0) ∧ s' = s := by
  unfold checkSystemProg loadU64 AccountView.keyPtr at h
  simp only [bind_apply, rawLoadU64_apply, require_apply] at h
  split at h
  · cases h; rename_i hc
    simp only [beq_iff_eq, UInt64.or_eq_zero_iff, UInt64.add_zero, ABI.accKeyOffset] at hc
    refine ⟨?_, rfl⟩
    simp only [key, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
  · cases h

theorem checkSystemProg_same (sys : AccountView) : ∀ s a s', checkSystemProg sys s = .ok a s' → s' = s :=
  fun _ _ _ h => (checkSystemProg_ok' h).2

theorem checkBounty_ok {b : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkBounty b progId s = .ok u s') :
    s.readU8 (b + 2) ≠ 0 ∧ key s (b + 40) = key s progId ∧ s.readU64 (b + 80) = 448 ∧
    s.readU64 (b + 88) = bountyMagic ∧ s' = s := by
  unfold checkBounty AccountView.dataLen AccountView.readDataU64 at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hw, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hl, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨hm, hs⟩ := require_ok h
  exact ⟨hw, ho, by simpa using hl, by simpa using hm, hs⟩

theorem checkBounty_same (b : AccountView) (progId : Ptr) : ∀ s a s', checkBounty b progId s = .ok a s' → s' = s :=
  fun _ _ _ h => (checkBounty_ok h).2.2.2.2

theorem checkConfig_ok {c : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkConfig c progId s = .ok u s') :
    key s (c + 40) = key s progId ∧ s.readU64 (c + 80) = 200 ∧ s.readU64 (c + 88) = configMagic ∧ s' = s := by
  unfold checkConfig AccountView.dataLen AccountView.readDataU64 at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hl, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨hm, hs⟩ := require_ok h
  exact ⟨ho, by simpa using hl, by simpa using hm, hs⟩

theorem checkConfig_same (c : AccountView) (progId : Ptr) : ∀ s a s', checkConfig c progId s = .ok a s' → s' = s :=
  fun _ _ _ h => (checkConfig_ok h).2.2.2

/-- The key Award accepts in state `s` at time `now`: the pending checker (at 160) once `next_from` (at 192) is
set and has come, else the checker (at 40). -/
def checkerKey (s : SvmState) (config : AccountView) (now : UInt64) :=
  if (f64 s config 192 != 0 && decide (now ≥ f64 s config 192)) = true then fkey s config 160 else fkey s config 40

theorem checkerAt_ok {c : AccountView} {now : UInt64} {s s' : SvmState} {p : Ptr}
    (h : checkerAt (c + 88) now s = .ok p s') : key s p = checkerKey s c now ∧ s' = s := by
  unfold checkerAt loadU64 at h
  have h := load64_ok h
  obtain ⟨hp, hs⟩ := pure_ok h
  refine ⟨?_, hs⟩
  rw [← hp]; unfold checkerKey
  simp only [f64, cNextFrom, cNextChecker, cChecker]
  split <;> simp_all <;> subst_vars <;> rfl

theorem checkerAt_same (d now : UInt64) : ∀ s a s', checkerAt d now s = .ok a s' → s' = s := by
  intro s a s' h; unfold checkerAt loadU64 at h; have h := load64_ok h; exact (pure_ok h).2

theorem checkDue_ok {b : AccountView} {progId : Ptr} {now : UInt64} {kind : UInt8} {s s' : SvmState} {u : Unit}
    (h : checkDue b progId now kind s = .ok u s') :
    key s (b + 40) = key s progId ∧ s.readU64 (b + 88) = bountyMagic ∧ f8 s b 8 = stAwarded ∧ f8 s b 9 = kind ∧
    (f64 s b 432).toNat + (f64 s b 200).toNat ≤ now.toNat ∧ s' = s := by
  unfold checkDue loadU8 loadU64 AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, ho, -, hm, hs⟩ := checkBounty_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hk, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨due, s1, h1, h⟩ := bind_ok h; obtain ⟨hd, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  obtain ⟨hn, hs⟩ := require_ok h
  refine ⟨ho, hm, by simpa using hst, by simpa using hk, ?_, hs⟩
  have := UInt64.le_iff_toNat_le.mp (by simpa using hn : due ≤ now)
  exact hd ▸ this

theorem checkDue_same (b : AccountView) (progId : Ptr) (now : UInt64) (kind : UInt8) :
    ∀ s a s', checkDue b progId now kind s = .ok a s' → s' = s := fun _ _ _ h => (checkDue_ok h).2.2.2.2.2

theorem checkRefund_ok {b sponsor : AccountView} {progId : Ptr} {now : UInt64} {kind : UInt8} {s s' : SvmState}
    {u : Unit} (h : checkRefund b sponsor progId now kind s = .ok u s') :
    key s (b + 40) = key s progId ∧ s.readU64 (b + 88) = bountyMagic ∧ f8 s b 8 = stOpen ∧ f8 s b 9 = kind ∧
    akey s sponsor = fkey s b 48 ∧
    ((f64 s b 184).toNat + (f64 s b 192).toNat ≤ now.toNat ∨ (s.readU8 (sponsor + 1) ≠ 0 ∧ f32 s b 12 = 0)) ∧
    s' = s := by
  unfold checkRefund loadU8 loadU64 loadU32 AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, ho, -, hm, hs⟩ := checkBounty_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hk, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsp, hs⟩ := requireKey_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨last, s1, h1, h⟩ := bind_ok h; obtain ⟨hl, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  refine ⟨ho, hm, by simpa using hst, by simpa using hk, hsp, ?_⟩
  split at h
  · obtain ⟨_, s1, h1, h⟩ := bind_ok h
    simp only [AccountView.isSigner, bind_apply, rawLoadU8_apply, pure_apply, SvmStep.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsg, hs⟩ := require_ok h1; rw [hs] at h
    have h := load32_ok h
    obtain ⟨hz, hs⟩ := require_ok h
    exact ⟨Or.inr ⟨by simpa using hsg, by simpa using hz⟩, hs⟩
  · rename_i hge
    have := UInt64.le_iff_toNat_le.mp (by simpa using hge : last ≤ now)
    exact ⟨Or.inl (hl ▸ this), (pure_ok h).2⟩

theorem checkRefund_same (b sponsor : AccountView) (progId : Ptr) (now : UInt64) (kind : UInt8) :
    ∀ s a s', checkRefund b sponsor progId now kind s = .ok a s' → s' = s := fun _ _ _ h => (checkRefund_ok h).2.2.2.2.2.2

/-- An address inequality about account fields, from facts in `Nat` (`BountyFits`, `KeyApart`, …): the field offsets
unfolded in the goal alone (the context holds the whole program), then `omega`. -/
macro "place" : tactic => `(tactic| ((try simp only [bState, bKind, bBump, bSubs, bConfig, bSponsor, bRefundTo, bVault,
  bFeeVault, bBase, bExpiry, bGrace, bDelay, bHashes, bWinner, bCommitment, bVerdict, bAwardTime, bAwardIndex, cAdmin,
  cChecker, cFeeVault, cLeanMint, cDecimals, cDelay, cGrace, cNextChecker, cNextFrom, ABI.accDataOffset,
  ABI.accLamportsOffset, ABI.accKeyOffset, AccountView.keyPtr, AccountView.dataPtr, Outside32, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
  UInt64.reduceToNat, Nat.reducePow]) <;> omega))

open Lean Elab Tactic Meta in
/-- Proves `WritesIn lo hi m`, choosing each step by the head of `m` (so that no definition is unfolded to look for a
match): through binds, branches and `have`s; reads and checks write nothing (the lemmas above, Kit's `_readOnly`);
a store's place is left to `addr_omega`. -/
partial def writesGoal : TacticM Unit := do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let m := t.getAppArgs.back!.headBeta
  let go (tac : TSyntax `tactic) : TacticM Unit := do
    let gs ← evalTacticAt tac g
    for g' in gs do
      setGoals [g']
      writesGoal
  let leaf (tac : TSyntax `tactic) : TacticM Unit := do
    setGoals [g]
    evalTactic tac
  let wrappers := [``storeU8, ``storeU16, ``storeU32, ``storeU64, ``loadU8, ``loadU16, ``loadU32, ``loadU64,
    ``AccountView.dataLen, ``AccountView.readDataU8, ``AccountView.readDataU32, ``AccountView.readDataU64,
    ``AccountView.lamports, ``AccountView.dataPtr, ``AccountView.keyPtr, ``log64, ``checkTimes, ``requireNotKey]
  if let some n := m.getAppFn.constName? then
    if wrappers.contains n then
      go (← `(tactic| unfold $(mkIdent n)))
      return
  match m.getAppFn.constName? with
  | some ``Bind.bind => go (← `(tactic| refine WritesIn.bind ?_ (fun _ => ?_)))
  | some ``ite => go (← `(tactic| refine WritesIn.ite ?_ ?_))
  | some ``dite => go (← `(tactic| refine WritesIn.dite (fun _ => ?_) (fun _ => ?_)))
  | some ``Pure.pure => leaf (← `(tactic| exact WritesIn.pure _))
  | some ``sysLog64 => leaf (← `(tactic| exact WritesIn.log64 _ _ _ _ _))
  | some ``pubkeyEq => leaf (← `(tactic| exact WritesIn.same (pubkeyEq_same _ _)))
  | some ``checkedAdd64 => leaf (← `(tactic| exact WritesIn.same (checkedAdd64_same _ _)))
  | some ``checkedSub64 => leaf (← `(tactic| exact WritesIn.same (checkedSub64_same _ _ _)))
  | some ``SolanaM.require => leaf (← `(tactic| exact WritesIn.same (readOnly_require _ _)))
  | some ``requireSigner => leaf (← `(tactic| exact WritesIn.same (requireSigner_readOnly _ _)))
  | some ``requireWritable => leaf (← `(tactic| exact WritesIn.same (requireWritable_readOnly _ _)))
  | some ``requireKey => leaf (← `(tactic| exact WritesIn.same (requireKey_readOnly _ _ _)))
  | some ``requireOwner => leaf (← `(tactic| exact WritesIn.same (requireOwner_readOnly _ _ _)))
  | some ``isToken2022 => leaf (← `(tactic| exact WritesIn.same (isToken2022_same _)))
  | some ``checkLeanAccount => leaf (← `(tactic| exact WritesIn.same (checkLeanAccount_same _ _ _)))
  | some ``checkSystemProg => leaf (← `(tactic| exact WritesIn.same (checkSystemProg_same _)))
  | some ``checkBounty => leaf (← `(tactic| exact WritesIn.same (checkBounty_same _ _)))
  | some ``checkConfig => leaf (← `(tactic| exact WritesIn.same (checkConfig_same _ _)))
  | some ``checkerAt => leaf (← `(tactic| exact WritesIn.same (checkerAt_same _ _)))
  | some ``checkDue => leaf (← `(tactic| exact WritesIn.same (checkDue_same _ _ _ _)))
  | some ``checkRefund => leaf (← `(tactic| exact WritesIn.same (checkRefund_same _ _ _ _ _)))
  | some ``rawStoreU8 => leaf (← `(tactic| (refine WritesIn.store8 ?_ ?_) <;> place))
  | some ``rawStoreU32 => leaf (← `(tactic| (refine WritesIn.store32 ?_ ?_) <;> place))
  | some ``rawStoreU64 => leaf (← `(tactic| (refine WritesIn.store64 ?_ ?_) <;> place))
  | some ``Kit.copyKey => leaf (← `(tactic| (refine WritesIn.copyKey ?_ ?_) <;> place))
  | some ``CPI.zeroWords => leaf (← `(tactic| (refine WritesIn.zeroWords ?_ ?_) <;> place))
  | _ =>
    if m.isLet || m.isApp && m.getAppFn.isLambda then
      go (← `(tactic| dsimp only))
    else
      leaf (← `(tactic| exact WritesIn.same (fun _ _ _ h => by cases h; rfl)))

open Lean Elab Tactic in
elab "writes" : tactic => writesGoal


/-! ## Where the handlers write -/

/-- The bounty's data `[bounty + 88, bounty + 536)` lies below the end of memory. -/
abbrev BountyFits (bounty : AccountView) : Prop := bounty.toNat + 88 + 448 < 2 ^ 64
/-- The config's data `[config + 88, config + 288)` lies below the end of memory. -/
abbrev ConfigFits (config : AccountView) : Prop := config.toNat + 88 + 200 < 2 ^ 64

theorem submit_writes {prover bounty : AccountView} {progId : Ptr} {now : UInt64} (hb : BountyFits bounty) :
    WritesIn (bounty + 88) (bounty + 88 + 448) (submit prover bounty progId now) := by
  unfold submit log64 storeU32 loadU8 loadU64 loadU32 AccountView.dataPtr; writes

theorem award_writes {checker config bounty payee : AccountView} {progId ixPtr : Ptr} {now : UInt64}
    (hb : BountyFits bounty) :
    WritesIn (bounty + 88) (bounty + 88 + 448) (award checker config bounty payee progId ixPtr now) := by
  unfold award requireNotKey storeU8 storeU64 storeU32 loadU8 loadU64 loadU32 AccountView.dataPtr AccountView.keyPtr
  writes

theorem veto_writes {admin config bounty : AccountView} {progId : Ptr} {now : UInt64} (hb : BountyFits bounty) :
    WritesIn (bounty + 88) (bounty + 88 + 448) (veto admin config bounty progId now) := by
  unfold veto storeU8 loadU8 loadU64 AccountView.dataPtr; writes

theorem postCommon_writes {sponsor bounty config : AccountView} {progId ixPtr : Ptr} {now : UInt64}
    (hb : BountyFits bounty) :
    WritesIn (bounty + 88) (bounty + 88 + 448) (postCommon sponsor bounty config progId ixPtr now) := by
  unfold postCommon storeU8 storeU64 loadU8 loadU64 AccountView.dataLen AccountView.readDataU64 AccountView.dataPtr
    AccountView.keyPtr AccountView.lamports
  writes

theorem initConfig_writes {admin config checker feeVault leanMint : AccountView} {progId ixPtr : Ptr}
    (hc : ConfigFits config) :
    WritesIn (config + 88) (config + 88 + 200) (initConfig admin config checker feeVault leanMint progId ixPtr) := by
  unfold initConfig checkTimes storeU8 storeU64 loadU64 AccountView.dataLen AccountView.readDataU64
    AccountView.readDataU8 AccountView.dataPtr AccountView.keyPtr AccountView.ownerPtr
  writes

theorem setConfig_writes {admin config newAdmin checker feeVault : AccountView} {progId ixPtr : Ptr} {now : UInt64}
    (hc : ConfigFits config) :
    WritesIn (config + 88) (config + 88 + 200) (setConfig admin config newAdmin checker feeVault progId ixPtr now) := by
  unfold setConfig checkTimes storeU64 loadU64 AccountView.dataPtr AccountView.keyPtr
  writes

/-! ## Submit -/

/-- Submit: the prover signed; the bounty is this program's, initialized, OPEN, and not expired (`now < expiry`);
the count of submissions went up by exactly one and the bounty stays OPEN; no byte but the count's four changed
(so no lamports moved). -/
theorem submit_ok {prover bounty : AccountView} {progId : Ptr} {now : UInt64} {s s' : SvmState} {u : Unit}
    (hb : BountyFits bounty) (h : submit prover bounty progId now s = .ok u s') :
    s.readU8 (prover + 1) ≠ 0 ∧ key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧
    f8 s bounty 8 = stOpen ∧ now < f64 s bounty 184 ∧
    (f32 s' bounty 12).toNat = (f32 s bounty 12).toNat + 1 ∧ f8 s' bounty 8 = stOpen ∧
    (∀ x, x < bounty + 88 + 12 ∨ bounty + 88 + 16 ≤ x → s'.mem x = s.mem x) := by
  unfold submit loadU8 loadU64 loadU32 storeU32 log64 AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsg, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, ho, -, hm, hs⟩ := checkBounty_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hex, hs⟩ := require_ok h1; rw [hs] at h
  have h := load32_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hk, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  simp only [rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  simp only [sysLog64, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h
  have hk' : s.readU32 (bounty + 88 + 12) < 0xFFFFFFFF := by simpa using hk
  have hst' : s.readU8 (bounty + 88 + 8) = stOpen := by simpa using hst
  refine ⟨hsg, ho, hm, hst', by simpa using hex, ?_, ?_, fun x hx => ?_⟩
  · show ((s.writeU32 (bounty + 88 + 12) (s.readU32 (bounty + 88 + 12) + 1)).readU32 (bounty + 88 + 12)).toNat = _
    rw [readU32_writeU32_same, UInt32.toNat_add]
    have := UInt32.lt_iff_toNat_lt.mp hk'
    simp only [f32, UInt32.reduceToNat] at this ⊢; omega
  · show (s.writeU32 (bounty + 88 + 12) _).mem (bounty + 88 + 8) = _
    rw [mem_writeU32_outside s _ _ _ (by place) (by place)]; exact hst'
  · refine mem_writeU32_outside s _ _ _ (by place) ?_
    rcases hx with hx | hx
    · left; have := UInt64.lt_iff_toNat_lt.mp hx; revert this; place
    · right; have := UInt64.le_iff_toNat_le.mp hx; revert this; place

/-! ## Award -/

/-- Another account's key `[acc + 8, acc + 40)` apart from the bounty's data, below the end of memory. -/
abbrev KeyApart (acc bounty : AccountView) : Prop :=
  (acc.toNat + 40 ≤ bounty.toNat + 88 ∨ bounty.toNat + 88 + 448 ≤ acc.toNat + 8) ∧ acc.toNat + 40 < 2 ^ 64

/-- Award: the config is this program's and the bounty's own; the transaction was signed by the account whose key
is the config's checker at this time (`checkerKey`); the bounty was OPEN, the index below the count of
submissions, and `now < expiry + grace`; the payee is none of the bounty, its sponsor, refund account, fee vault
and vault. Afterwards the bounty is AWARDED and its winner is the payee's key; nothing was written outside the
bounty's data (so no lamports moved). -/
theorem award_ok {checker config bounty payee : AccountView} {progId ixPtr : Ptr} {now : UInt64} {s s' : SvmState}
    {u : Unit} (hb : BountyFits bounty) (hp : KeyApart payee bounty)
    (h : award checker config bounty payee progId ixPtr now s = .ok u s') :
    key s (config + 40) = key s progId ∧ key s (bounty + 40) = key s progId ∧ fkey s bounty 16 = akey s config ∧
    s.readU8 (checker + 1) ≠ 0 ∧ akey s checker = checkerKey s config now ∧ f8 s bounty 8 = stOpen ∧
    s.readU32 (ixPtr + 1) < f32 s bounty 12 ∧ now.toNat < (f64 s bounty 184).toNat + (f64 s bounty 192).toNat ∧
    akey s payee ≠ akey s bounty ∧ akey s payee ≠ fkey s bounty 48 ∧ akey s payee ≠ fkey s bounty 80 ∧
    akey s payee ≠ fkey s bounty 144 ∧ akey s payee ≠ fkey s bounty 112 ∧
    f8 s' bounty 8 = stAwarded ∧ fkey s' bounty 336 = akey s payee ∧
    (∀ x, x < bounty + 88 ∨ bounty + 88 + 448 ≤ x → s'.mem x = s.mem x) := by
  have hw := (award_writes (checker := checker) (config := config) (payee := payee) (progId := progId)
    (ixPtr := ixPtr) (now := now) hb).run h
  have hp' := hp
  unfold award storeU8 loadU8 loadU64 loadU32 AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hco, -, -, hs⟩ := checkConfig_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hbo, -, -, hs⟩ := checkBounty_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hcf, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsg, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨cp, s1, h1, h⟩ := bind_ok h; obtain ⟨hcp, hs⟩ := checkerAt_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hck, hs⟩ := requireKey_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  have h := load32_ok h
  have h := load32_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hix, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨last, s1, h1, h⟩ := bind_ok h; obtain ⟨hl, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hn, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨n1, hs⟩ := requireNotKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨n2, hs⟩ := requireNotKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨n3, hs⟩ := requireNotKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨n4, hs⟩ := requireNotKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨n5, hs⟩ := requireNotKey_ok h1; rw [hs] at h
  have h := load8_ok h
  have hlt : now < last := by simpa using hn
  have hnow := UInt64.lt_iff_toNat_lt.mp hlt
  -- the kind branch only reads (`checkLeanAccount`); the state and winner come from the stores after it
  split at h <;> (try (obtain ⟨_, s2, h2, h⟩ := bind_ok h; rw [checkLeanAccount_same _ _ _ _ _ _ h2] at h)) <;> (
    obtain ⟨_, s3, h3, h⟩ := bind_ok h
    simp only [rawStoreU8, SvmStep.ok.injEq] at h3; obtain ⟨-, rfl⟩ := h3
    obtain ⟨_, s4, h4, h⟩ := bind_ok h
    obtain ⟨hk4, hf4, -⟩ := copyKey_ok (by place) h4
    have hm := (WritesIn.run (lo := bounty + 88 + 368) (hi := bounty + 88 + 448) h (by writes)).1
    refine ⟨hco, hbo, hcf.symm, hsg, hck.trans hcp, by simpa using hst, by simpa using hix, hl ▸ hnow,
      n1, n2, n3, n4, n5, ?_, ?_, hw.1⟩
    · show s'.mem (bounty + 88 + 8) = _
      rw [hm _ (Or.inl (by place)), hf4 _ (by place)]
      exact mem_writeU8_same _ _ _
    · show key s' (bounty + 88 + 336) = _
      rw [key_frame hm (Or.inl (by place)) (by place)]
      have hpk : (payee.keyPtr).toNat + 32 ≤ (bounty + 88).toNat ∨ (bounty + 88 + 448).toNat ≤ (payee.keyPtr).toNat := by
        rcases hp'.1 with hq | hq
        · left; place
        · right; place
      refine hk4.trans (key_frame (lo := bounty + 88) (hi := bounty + 88 + 448)
        (fun x hx => mem_writeU8_ne _ _ _ _ (by intro e; subst e; rcases hx with hx | hx <;> revert hx <;> place))
        hpk (by place)))

/-! ## Veto -/

/-- Veto: the config is this program's and the bounty's own, signed by its admin; the bounty was AWARDED and its veto
window open (`now < award_time + delay`). Afterwards the bounty is OPEN; nothing was written outside its data. -/
theorem veto_ok {admin config bounty : AccountView} {progId : Ptr} {now : UInt64} {s s' : SvmState} {u : Unit}
    (hb : BountyFits bounty) (h : veto admin config bounty progId now s = .ok u s') :
    key s (config + 40) = key s progId ∧ key s (bounty + 40) = key s progId ∧ s.readU8 (admin + 1) ≠ 0 ∧
    akey s admin = fkey s config 8 ∧ akey s config = fkey s bounty 16 ∧ f8 s bounty 8 = stAwarded ∧
    now.toNat < (f64 s bounty 432).toNat + (f64 s bounty 200).toNat ∧ f8 s' bounty 8 = stOpen ∧
    (∀ x, x < bounty + 88 ∨ bounty + 88 + 448 ≤ x → s'.mem x = s.mem x) := by
  have hw := (veto_writes (admin := admin) (config := config) (progId := progId) (now := now) hb).run h
  unfold veto storeU8 loadU8 loadU64 AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hco, -, -, hs⟩ := checkConfig_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hbo, -, -, hs⟩ := checkBounty_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsg, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨had, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hcf, hs⟩ := requireKey_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨last, s1, h1, h⟩ := bind_ok h; obtain ⟨hl, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hn, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  simp only [rawStoreU8, SvmStep.ok.injEq] at h3; obtain ⟨-, rfl⟩ := h3
  have hm := (WritesIn.run (lo := bounty + 88 + 336) (hi := bounty + 88 + 448) h (by writes)).1
  refine ⟨hco, hbo, hsg, had, hcf, by simpa using hst, ?_, ?_, hw.1⟩
  · have := UInt64.lt_iff_toNat_lt.mp (by simpa using hn : now < last); exact hl ▸ this
  · show s'.mem (bounty + 88 + 8) = _
    rw [hm _ (Or.inl (by place))]; exact mem_writeU8_same _ _ _

/-! ## Post -/

theorem readU64_writeU64_zero (s : SvmState) (p v : UInt64) : (s.writeU64 (p + 0) v).readU64 p = v := by
  rw [UInt64.add_zero]; exact readU64_writeU64_same s p v

/-- Post (its common part): the sponsor and the bounty account signed (so no one initializes another's account);
the bounty is this program's, 448 bytes, and was not initialized (magic 0); the config is this program's and
initialized; `kind ≤ 1`; `now < expiry ≤ now + 2 years`. Afterwards the bounty is initialized (its magic) and OPEN;
nothing was written outside its data (so no lamports moved). -/
theorem postCommon_ok {sponsor bounty config : AccountView} {progId ixPtr : Ptr} {now : UInt64} {s s' : SvmState}
    {u : Unit} (hb : BountyFits bounty) (h : postCommon sponsor bounty config progId ixPtr now s = .ok u s') :
    s.readU8 (sponsor + 1) ≠ 0 ∧ s.readU8 (bounty + 1) ≠ 0 ∧ key s (bounty + 40) = key s progId ∧
    s.readU64 (bounty + 80) = 448 ∧ s.readU64 (bounty + 88) = 0 ∧ key s (config + 40) = key s progId ∧
    s.readU8 (ixPtr + 1) ≤ 1 ∧ now < s.readU64 (ixPtr + 3) ∧
    (s.readU64 (ixPtr + 3)).toNat ≤ now.toNat + 63158400 ∧
    s'.readU64 (bounty + 88) = bountyMagic ∧ f8 s' bounty 8 = stOpen ∧
    (∀ x, x < bounty + 88 ∨ bounty + 88 + 448 ≤ x → s'.mem x = s.mem x) := by
  have hw := (postCommon_writes (sponsor := sponsor) (config := config) (progId := progId) (ixPtr := ixPtr)
    (now := now) hb).run h
  unfold postCommon storeU8 storeU64 loadU8 loadU64 AccountView.dataLen AccountView.readDataU64 AccountView.dataPtr
    at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hss, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hbs, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hbo, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hl, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hz, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hco, -, -, hs⟩ := checkConfig_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hk, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨last, s1, h1, h⟩ := bind_ok h; obtain ⟨hlast, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hex, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  simp only [rawStoreU64, SvmStep.ok.injEq] at h6; obtain ⟨-, rfl⟩ := h6
  obtain ⟨_, s7, h7, h⟩ := bind_ok h
  simp only [rawStoreU8, SvmStep.ok.injEq] at h7; obtain ⟨-, rfl⟩ := h7
  have hm := (WritesIn.run (lo := bounty + 88 + 9) (hi := bounty + 88 + 448) h (by writes)).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
  refine ⟨hss, hbs, hbo, by simpa using hl, by simpa using hz, hco, by simpa using hk, hex.1, ?_, ?_, ?_, hw.1⟩
  · have := UInt64.le_iff_toNat_le.mp hex.2; simp only [maxExpiry, UInt64.reduceToNat] at hlast; omega
  · rw [read64_frame hm (Or.inl (by place)) (by place),
      readU64_writeU8_outside _ _ _ _ (by place) (by place)]
    exact readU64_writeU64_zero _ _ _
  · show s'.mem (bounty + 88 + 8) = _
    rw [hm _ (Or.inl (by place))]; exact mem_writeU8_same _ _ _

/-! ## InitConfig, SetConfig -/

/-- InitConfig: the admin and the config account signed; the config is this program's, 200 bytes, and was not
initialized; the mint is Token-2022's; `delay ≤ 30 days`, `grace ≤ 90 days`. Afterwards the config is initialized;
nothing was written outside its data. -/
theorem initConfig_ok {admin config checker feeVault leanMint : AccountView} {progId ixPtr : Ptr} {s s' : SvmState}
    {u : Unit} (hc : ConfigFits config) (h : initConfig admin config checker feeVault leanMint progId ixPtr s = .ok u s') :
    s.readU8 (admin + 1) ≠ 0 ∧ s.readU8 (config + 1) ≠ 0 ∧ key s (config + 40) = key s progId ∧
    s.readU64 (config + 80) = 200 ∧ s.readU64 (config + 88) = 0 ∧ IsT22 s (leanMint + 40) ∧
    s.readU64 (ixPtr + 1) ≤ maxDelay ∧ s.readU64 (ixPtr + 9) ≤ maxGrace ∧
    s'.readU64 (config + 88) = configMagic ∧ (∀ x, x < config + 88 ∨ config + 88 + 200 ≤ x → s'.mem x = s.mem x) := by
  have hw := (initConfig_writes (admin := admin) (checker := checker) (feeVault := feeVault) (leanMint := leanMint)
    (progId := progId) (ixPtr := ixPtr) hc).run h
  unfold initConfig checkTimes storeU64 loadU64 AccountView.dataLen AccountView.readDataU64 AccountView.readDataU8
    AccountView.dataPtr AccountView.ownerPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨has, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hcs, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hco, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hl, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hz, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [isToken2022_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ht, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨htm, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  simp only [rawStoreU64, SvmStep.ok.injEq] at h6; obtain ⟨-, rfl⟩ := h6
  have hm := (WritesIn.run (lo := config + 88 + 8) (hi := config + 88 + 200) h (by writes)).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htm
  refine ⟨has, hcs, hco, by simpa using hl, by simpa using hz, isToken2022_true ht, htm.1, htm.2, ?_, hw.1⟩
  rw [read64_frame hm (Or.inl (by place)) (by place)]
  exact readU64_writeU64_zero _ _ _

/-- SetConfig: the config is this program's, initialized and writable; it was signed by its recorded admin; the new
times are within their bounds. Nothing was written outside the config's data. -/
theorem setConfig_ok {admin config newAdmin checker feeVault : AccountView} {progId ixPtr : Ptr} {now : UInt64}
    {s s' : SvmState} {u : Unit} (hc : ConfigFits config)
    (h : setConfig admin config newAdmin checker feeVault progId ixPtr now s = .ok u s') :
    key s (config + 40) = key s progId ∧ s.readU64 (config + 88) = configMagic ∧ s.readU8 (admin + 1) ≠ 0 ∧
    akey s admin = fkey s config 8 ∧ s.readU64 (ixPtr + 1) ≤ maxDelay ∧ s.readU64 (ixPtr + 9) ≤ maxGrace ∧
    (∀ x, x < config + 88 ∨ config + 88 + 200 ≤ x → s'.mem x = s.mem x) := by
  have hw := (setConfig_writes (admin := admin) (newAdmin := newAdmin) (checker := checker) (feeVault := feeVault)
    (progId := progId) (ixPtr := ixPtr) (now := now) hc).run h
  unfold setConfig checkTimes loadU64 AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hco, -, hm, hs⟩ := checkConfig_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨has, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨had, hs⟩ := requireKey_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨htm, hs⟩ := require_ok h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htm
  exact ⟨hco, hm, has, had, htm.1, htm.2, hw.1⟩

/-! ## Release and Refund of a SOL bounty -/

/-- An 8-byte word apart from the bounty's data. -/
abbrev OutData (p : Ptr) (bounty : AccountView) : Prop :=
  (p.toNat + 8 ≤ bounty.toNat + 88 ∨ bounty.toNat + 88 + 448 ≤ p.toNat) ∧ p.toNat + 8 < 2 ^ 64

theorem bal_self_frame {s s' : SvmState} {b : AccountView}
    (h : ∀ x, x < b + 88 ∨ b + 88 + 448 ≤ x → s'.mem x = s.mem x) (hb : BountyFits b) : bal s' b = bal s b := by
  unfold bal; simp only [ABI.accLamportsOffset]; exact read64_frame h (Or.inl (by place)) (by place)

theorem bal_data_frame {s s' : SvmState} {b c : AccountView}
    (h : ∀ x, x < b + 88 ∨ b + 88 + 448 ≤ x → s'.mem x = s.mem x) (hc : OutData (c + 72) b) (hb : BountyFits b) :
    bal s' c = bal s c := by
  unfold bal; simp only [ABI.accLamportsOffset]
  obtain ⟨hc1, hc2⟩ := hc
  refine read64_frame h ?_ hc2
  rcases hc1 with hq | hq
  · left; addr_omega
  · right; addr_omega

/-- Where Release (SOL) needs the loader to have put its accounts (distinct accounts are laid out one after another,
so it holds of every input the runtime makes; `release_layout_example`): the four lamport words apart from each
other and from the bounty's data, nothing past the end of memory. -/
def ReleaseLayout (bounty winner feeVault sponsor : AccountView) : Prop :=
  BountyFits bounty ∧ Apart (bounty + 72) (winner + 72) ∧ Apart (bounty + 72) (feeVault + 72) ∧
  Apart (bounty + 72) (sponsor + 72) ∧ Apart (winner + 72) (feeVault + 72) ∧ Apart (winner + 72) (sponsor + 72) ∧
  Apart (feeVault + 72) (sponsor + 72) ∧ OutData (winner + 72) bounty ∧ OutData (feeVault + 72) bounty ∧
  OutData (sponsor + 72) bounty

/-- Release of a SOL bounty: it was this program's, initialized, AWARDED, its veto window over
(`now ≥ award_time + delay`), and the winner, fee vault and sponsor accounts are the recorded ones. With
`a = lamports − base`: the winner gained `a − ⌊a/20⌋`, the fee vault `⌊a/20⌋`, the sponsor `base`, the bounty was
left with 0, the four balances' total is unchanged, and no other byte changed but the bounty's data. -/
theorem releaseSol_ok {bounty winner feeVault sponsor : AccountView} {progId : Ptr} {now : UInt64} {s s' : SvmState}
    {u : Unit} (hl : ReleaseLayout bounty winner feeVault sponsor)
    (h : releaseSol bounty winner feeVault sponsor progId now s = .ok u s') :
    key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧ f8 s bounty 8 = stAwarded ∧
    (f64 s bounty 432).toNat + (f64 s bounty 200).toNat ≤ now.toNat ∧
    akey s winner = fkey s bounty 336 ∧ akey s feeVault = fkey s bounty 144 ∧ akey s sponsor = fkey s bounty 48 ∧
    (f64 s bounty 176).toNat ≤ (bal s bounty).toNat ∧
    (bal s' bounty).toNat = 0 ∧
    (bal s' winner).toNat = (bal s winner).toNat + (((bal s bounty).toNat - (f64 s bounty 176).toNat) -
      ((bal s bounty).toNat - (f64 s bounty 176).toNat) / 20) ∧
    (bal s' feeVault).toNat = (bal s feeVault).toNat + ((bal s bounty).toNat - (f64 s bounty 176).toNat) / 20 ∧
    (bal s' sponsor).toNat = (bal s sponsor).toNat + (f64 s bounty 176).toNat ∧
    (bal s' bounty).toNat + (bal s' winner).toNat + (bal s' feeVault).toNat + (bal s' sponsor).toNat =
      (bal s bounty).toNat + (bal s winner).toNat + (bal s feeVault).toNat + (bal s sponsor).toNat ∧
    (∀ x, Outside x (bounty + 72) → Outside x (winner + 72) → Outside x (feeVault + 72) → Outside x (sponsor + 72) →
      x < bounty + 88 ∨ bounty + 88 + 448 ≤ x → s'.mem x = s.mem x) := by
  obtain ⟨hb, a1, a2, a3, a4, a5, a6, o1, o2, o3⟩ := hl
  unfold releaseSol loadU64 AccountView.lamports AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hm, hst, -, hdue, hs⟩ := checkDue_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨kw, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨kf, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ks, hs⟩ := requireKey_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨a, s1, h1, h⟩ := bind_ok h; obtain ⟨ha, hba, hs⟩ := checkedSub64_ok h1; rw [hs] at h
  dsimp only at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨m1a, m1b, m1c, -, m1e, -⟩ := moveLamports_ok a1 h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨m2a, m2b, m2c, -, m2e, -⟩ := moveLamports_ok a2 h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok h
  obtain ⟨m3a, m3b, m3c, -, m3e, -⟩ := moveLamports_ok a3 h4
  have hz := (WritesIn.run (lo := bounty + 88) (hi := bounty + 88 + 448) h (by writes)).1
  have e1 : (a / 20).toNat = a.toNat / 20 := UInt64.toNat_div a 20
  have e2 : (a - a / 20).toNat = a.toNat - a.toNat / 20 := by
    rw [sub_toNat (by rw [e1]; omega), e1]
  rw [e2] at m1a m1c; rw [e1] at m2a m2c
  have z0 := congrArg UInt64.toNat (bal_self_frame hz hb)
  have z1 := congrArg UInt64.toNat (bal_data_frame hz o1 hb)
  have z2 := congrArg UInt64.toNat (bal_data_frame hz o2 hb)
  have z3 := congrArg UInt64.toNat (bal_data_frame hz o3 hb)
  have w2 := congrArg UInt64.toNat (bal_frame m2e a1 (Apart.symm' a4))
  have w3 := congrArg UInt64.toNat (bal_frame m3e a1 (Apart.symm' a5))
  have f1 := congrArg UInt64.toNat (bal_frame m1e a2 a4)
  have f3 := congrArg UInt64.toNat (bal_frame m3e a2 (Apart.symm' a6))
  have p1 := congrArg UInt64.toNat (bal_frame m1e a3 a5)
  have p2 := congrArg UInt64.toNat (bal_frame m2e a3 a6)
  refine ⟨ho, hm, hst, hdue, kw, kf, ks, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    try (simp only [f64, bal, ABI.accLamportsOffset, ABI.accDataOffset, bBase] at *; omega)
  intro x ob ow of os od
  rw [hz x od, m3e x ob os, m2e x ob of, m1e x ob ow]

/-- Refund of a SOL bounty (a cancel, or the refund after expiry): it was this program's, initialized, OPEN, the
sponsor account is the recorded one, and either `now ≥ expiry + grace` or the sponsor signed and there was no
submission. All its lamports went to the sponsor, the bounty was left with 0, and no other byte changed but the
bounty's data. -/
theorem refundSol_ok {bounty sponsor : AccountView} {progId : Ptr} {now : UInt64} {s s' : SvmState} {u : Unit}
    (hb : BountyFits bounty) (ha : Apart (bounty + 72) (sponsor + 72)) (ho3 : OutData (sponsor + 72) bounty)
    (h : refundSol bounty sponsor progId now s = .ok u s') :
    key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧ f8 s bounty 8 = stOpen ∧
    akey s sponsor = fkey s bounty 48 ∧
    ((f64 s bounty 184).toNat + (f64 s bounty 192).toNat ≤ now.toNat ∨
      (s.readU8 (sponsor + 1) ≠ 0 ∧ f32 s bounty 12 = 0)) ∧
    (bal s' bounty).toNat = 0 ∧ (bal s' sponsor).toNat = (bal s sponsor).toNat + (bal s bounty).toNat ∧
    (∀ x, Outside x (bounty + 72) → Outside x (sponsor + 72) → x < bounty + 88 ∨ bounty + 88 + 448 ≤ x →
      s'.mem x = s.mem x) := by
  unfold refundSol AccountView.lamports AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hm, hst, -, hsp, hwhen, hs⟩ := checkRefund_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨m1a, -, m1c, -, m1e, -⟩ := moveLamports_ok ha h2
  have hz := (WritesIn.run (lo := bounty + 88) (hi := bounty + 88 + 448) h (by writes)).1
  have z0 := congrArg UInt64.toNat (bal_self_frame hz hb)
  have z1 := congrArg UInt64.toNat (bal_data_frame hz ho3 hb)
  refine ⟨ho, hm, hst, hsp, hwhen, ?_, ?_, ?_⟩
  · simp only [bal, ABI.accLamportsOffset] at *; omega
  · simp only [bal, ABI.accLamportsOffset] at *; omega
  · intro x ob os od; rw [hz x od, m1e x ob os]

/-- The fee: of an escrow `a`, the fee vault gets `⌊a/20⌋` (5%, rounded down) and the winner the rest, so that nothing
is created or lost and the fee is at most 5%. -/
theorem fee_split (a : Nat) : a / 20 + (a - a / 20) = a ∧ 20 * (a / 20) ≤ a ∧ a < 20 * (a / 20 + 1) := by omega

/-! ## $LEAN payouts and refunds: what is checked before any call

A $LEAN Release or Refund then calls Token-2022 twice, signed for the vault's authority with the seeds
`["vlt1", bounty, vault_bump]`: a `TransferChecked` of the vault's whole balance (if not zero) from the vault to the
winner or the refund account, and a `CloseAccount` of the vault to the sponsor; then it moves all the bounty's
lamports to the sponsor. No fee account is among its accounts. What the token program does with these calls is
tested (tests/, against the real Token-2022), not proven. -/

/-- Release of a $LEAN bounty: before any call, it was this program's, initialized, AWARDED, of kind 1, its veto window
over; the winner, sponsor and vault are the recorded ones; the token program is Token-2022 and the mint is the
vault's. -/
theorem releaseLean_checks {bounty winner sponsor vault vaultAuth mint tokProg : AccountView} {progId : Ptr}
    {now : UInt64} {s s' : SvmState} {u : Unit}
    (h : releaseLean bounty winner sponsor vault vaultAuth mint tokProg progId now s = .ok u s') :
    key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧ f8 s bounty 8 = stAwarded ∧
    f8 s bounty 9 = 1 ∧ (f64 s bounty 432).toNat + (f64 s bounty 200).toNat ≤ now.toNat ∧
    akey s winner = fkey s bounty 336 ∧ akey s sponsor = fkey s bounty 48 ∧ akey s vault = fkey s bounty 112 ∧
    IsT22 s (tokProg + 8) ∧ akey s mint = key s (vault + 88) := by
  unfold releaseLean AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hm, hst, hk, hdue, hs⟩ := checkDue_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨kw, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ks, hs⟩ := requireKey_ok h1; rw [hs] at h
  unfold payOutLean AccountView.dataPtr AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨kv, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [isToken2022_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ht, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨km, hs⟩ := requireKey_ok h1
  exact ⟨ho, hm, hst, hk, hdue, kw, ks, kv, isToken2022_true ht, km⟩

/-- Refund of a $LEAN bounty: before any call, it was this program's, initialized, OPEN, of kind 1; the sponsor and
refund account are the recorded ones; `now ≥ expiry + grace` or the sponsor signed and there was no submission;
the vault is the recorded one, the token program Token-2022 and the mint the vault's. -/
theorem refundLean_checks {bounty sponsor refundTo vault vaultAuth mint tokProg : AccountView} {progId : Ptr}
    {now : UInt64} {s s' : SvmState} {u : Unit}
    (h : refundLean bounty sponsor refundTo vault vaultAuth mint tokProg progId now s = .ok u s') :
    key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧ f8 s bounty 8 = stOpen ∧
    f8 s bounty 9 = 1 ∧ akey s sponsor = fkey s bounty 48 ∧
    ((f64 s bounty 184).toNat + (f64 s bounty 192).toNat ≤ now.toNat ∨
      (s.readU8 (sponsor + 1) ≠ 0 ∧ f32 s bounty 12 = 0)) ∧
    akey s refundTo = fkey s bounty 80 ∧ akey s vault = fkey s bounty 112 ∧ IsT22 s (tokProg + 8) ∧
    akey s mint = key s (vault + 88) := by
  unfold refundLean AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hm, hst, hk, hsp, hwhen, hs⟩ := checkRefund_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨kr, hs⟩ := requireKey_ok h1; rw [hs] at h
  unfold payOutLean AccountView.dataPtr AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨kv, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [isToken2022_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ht, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨km, hs⟩ := requireKey_ok h1
  exact ⟨ho, hm, hst, hk, hsp, hwhen, kr, kv, isToken2022_true ht, km⟩

/-! ## Post of a $LEAN bounty: the vault belongs to this bounty alone -/

/-- Post's $LEAN part: the vault is a Token-2022 account of the config's mint, owned by `vault_auth`, with no
delegate and no close authority; `vault_auth` did not sign; and, under Agave's signer rule (`AgaveSigners`, for any
set of caller signers that does not hold `vault_auth`'s key), `vault_auth` is the address of the seeds
`["vlt1", bounty, bump]` with the market's id: so the vault belongs to this bounty alone, and the program can always
sign for it. The hypotheses are Kit's for its zero-byte allocation (`systemAllocateSigned_ok`): where the loader
puts the stack and accounts (`AboveStack`), and the System program's `Allocate` of zero bytes changing nothing but
its own account record (`AllocateZeroSpec`); `agaveModel` satisfies both specifications and lets such a call
succeed (`model_alloc`, `model_agave`, `model_succeeds`). -/
theorem postLean_pda {bounty config refundTo vault vaultAuth sysProg : AccountView} {ixPtr : Ptr} {s s' : SvmState}
    {u : Unit} (hsp : 200 ≤ s.stackSp.toNat) (hsys : AboveStack s.stackSp sysProg)
    (hpda : AboveStack s.stackSp vaultAuth) (hks : AboveStack s.stackSp (bounty + 8))
    (hA0 : AllocateZeroSpec s.cpiHandler)
    (h : postLean bounty config refundTo vault vaultAuth sysProg ixPtr s = .ok u s') :
    IsT22 s (vault + 40) ∧ key s (vault + 88) = fkey s config 104 ∧ fkey s vault 32 = akey s vaultAuth ∧
    f32 s vault 72 = 0 ∧ f32 s vault 129 = 0 ∧ s.readU8 (vaultAuth + 1) = 0 ∧
    ∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners s.cpiHandler cs progId →
      ¬ cs (bytesAt s.mem (vaultAuth + 8) 32) →
      createProgramAddress [tagBytes tagVault, bytesAt s.mem (bounty + 8) 32, ⟨#[s.readU8 (ixPtr + 2)]⟩] progId =
        some (bytesAt s.mem (vaultAuth + 8) 32) := by
  unfold postLean loadU32 loadU8 AccountView.dataPtr AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨vt, -, vm, -, hs⟩ := checkLeanAccount_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨vo, hs⟩ := require_ok h1; rw [hs] at h
  have h := load32_ok h
  have h := load32_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨vd, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [checkLeanAccount_same _ _ _ _ _ _ h1] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  simp only [AccountView.isSigner, bind_apply, rawLoadU8_apply, pure_apply, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨vs, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsk, hs⟩ := checkSystemProg_ok' h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨-, -, -, hpd⟩ := systemAllocateSigned_ok hsp hsys hpda hks hA0 hsk h1
  simp only [Bool.and_eq_true, beq_iff_eq] at vd
  refine ⟨vt, vm, by simpa using vo, vd.1, vd.2, by simpa using vs, hpd⟩

/-! ## Witnesses: a model runtime meets the hypotheses -/

open Classical in
/-- A call handler that lets a call succeed, changing nothing, exactly when every account it asks a signature for is
a signer of the caller (`cs`) or derived from the seeds passed with the caller's program id: Agave's signer rule,
with nothing else checked. -/
noncomputable def agaveModel (cs : ByteArray → Prop) (progId : ByteArray) : Mem → CpiInvocation → UInt64 × Mem :=
  fun mem inv => if ∀ k ∈ signerKeys mem inv, cs k ∨ Derived mem inv progId k then (0, mem) else (1, mem)

theorem model_agave (cs : ByteArray → Prop) (progId : ByteArray) : AgaveSigners (agaveModel cs progId) cs progId := by
  intro mem inv h k hk
  unfold agaveModel at h
  split at h
  · rename_i hc; exact hc k hk
  · simp at h

theorem model_alloc (cs : ByteArray → Prop) (progId : ByteArray) : AllocateZeroSpec (agaveModel cs progId) := by
  intro mem inv acc rest _ _ _ _ _ _ _ _ _ x _
  unfold agaveModel; split <;> rfl

theorem model_succeeds {cs : ByteArray → Prop} {progId : ByteArray} {mem : Mem} {inv : CpiInvocation}
    (h : ∀ k ∈ signerKeys mem inv, cs k ∨ Derived mem inv progId k) : (agaveModel cs progId mem inv).1 = 0 := by
  unfold agaveModel
  split
  · rfl
  · rename_i hc; exact absurd h hc

/-- The layout `ReleaseLayout` asks for holds where the runtime puts four distinct accounts: the first at
`0x400000008`, each next one `10,336 + data` bytes on (rounded to 8), the bounty's data 448 bytes, the others' 0
(the input region begins at `0x400000000`). -/
theorem release_layout_example :
    ReleaseLayout 0x400000008 (0x400000008 + 10784) (0x400000008 + 10784 + 10336) (0x400000008 + 10784 + 20672) := by
  unfold ReleaseLayout Apart; decide

/-- `award_ok`'s and the config theorems' layout hypotheses hold where the runtime puts a config (200 bytes of data),
then a bounty (448), then the payee: the input's second, third and fourth accounts. -/
theorem award_layout_example :
    ConfigFits (0x400000008 + 10336) ∧ BountyFits (0x400000008 + 10336 + 10536) ∧
    KeyApart (0x400000008 + 10336 + 10536 + 10784) (0x400000008 + 10336 + 10536) := by
  decide

/-- Kit's stack hypotheses hold where the runtime puts the stack (below `0x300000000`) and the input (from
`0x400000000`), e.g. lean-svm's first frame and accounts of the input. -/
theorem stack_example : 200 ≤ (0x200001000 : UInt64).toNat ∧ AboveStack 0x200001000 0x400000008 ∧
    AboveStack 0x200001000 (0x400000008 + 8) := by
  unfold AboveStack; decide

end Market.Proofs
