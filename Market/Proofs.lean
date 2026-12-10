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

What is proven (DESIGN.md §2.8, §10), of the open-vault program:

* `submit_ok`, `award_ok`, `veto_ok`, `initConfig_ok`, `setConfig_ok` (with `storeTerms_ok`), `postCommon_ok`: what
  each checked, what it wrote, and that it wrote nothing outside one account's data (`WritesIn`): no lamports move.
  `postCommon_ok` is of a keypair bounty (the bounty account signed): the branch that makes a canonical account
  (`createCanonical`: two hashes and the System program's `AllocateWithSeed`) is not proven here. Submit and Award
  make the same check of the payee (`checkPayee_ok`, `PayeeOk`). `initConfig_ok` also says that the base of the
  canonical addresses did not sign, that the program called is the System program and, under Agave's signer rule,
  that the base is the address of `["cbs1", config, bump]`; what it wrote excepts the 200 bytes of stack of that
  call.
* `setDelayed_ok`, `setDelayed_inForce`, and from them in `setConfig_ok`: a SetConfig at time `now` is signed by the
  admin in force (`adminKey`); with `due = now + max(old delay, new delay)` and the new delay at least the build's
  floor (`storeTerms_ok`; two days in `Market.entrypoint`), at every time before `due` the checker in force and
  the admin in force are keys the config as it was would have had in force, at `now` or at that time. So one
  instruction cannot lower the delay, name a checker or an admin and have it in force before `now + floor`; a key
  named becomes pending with the time `due` exactly, unless it was the pending key already, which keeps its time.
  This is about one SetConfig; that a later SetConfig by the admin still in force can take the change back is its
  consequence (the keys in force are unchanged until `due`), argued, not a theorem about sequences. `due` is also
  never before `hold` (the u32 at 140), which a SetConfig that lowers the delay raises to `now + old delay`
  (`keyDue_ok`, `holdKeys_ok`); `keyWait_seq`, over the model `keyDues` those two facts give, says that no sequence
  of SetConfigs, in one transaction or several, brings a key change in force sooner than the delay in force when
  the first was sent (the third red team's M2). `checkNamed_ok`: neither key named is the zero key.
* `contribute_ok` (the common part of Contribute, before the amount is moved): the contributor signed; the bounty
  is OPEN, of the kind, under the config, not expired; the amount is not 0 and at least the minimum; the receipt
  is new (then counted, and written for this bounty and this contributor) or this bounty's and this contributor's;
  `amount` is added to the receipt's amount and to `contributed`; nothing else is written.
* `settle_ok` (`SettleFacts`): a receipt is settled only if it is this bounty's, and the account paid is its
  recorded contributor; what is owed is the receipt's amount when the bounty is REFUNDING, or OPEN with
  `now ≥ expiry + grace`, and 0 when it is PAID (in any other state it fails); `contributed` falls by exactly what
  is owed and the count of receipts by one; the receipt's own lamports go to the contributor.
* `refundContributionSol_ok`: the bounty then pays that contributor exactly what was owed, and nothing else
  leaves it.
* `refundSol_ok`: the sponsor's refund happens only when `MayRefund` (OPEN and expired; OPEN with the sponsor's
  signature, no submission and no receipt; REFUNDING or PAID already), to the recorded sponsor; with receipts left
  it pays exactly `lamports − base − contributed`, so the bounty keeps `base + contributed`; with none left,
  everything.
* `releaseSol_ok`: a SOL payout happens only on an AWARDED bounty whose veto window is over, to the recorded winner
  and fee vault: `a − ⌊a/20⌋` and `⌊a/20⌋` with `a = lamports − base` (`fee_split`); with receipts left the
  bounty keeps exactly `base` and becomes PAID with `contributed` 0, else `base` goes to the recorded sponsor and it
  is left empty; the four balances' total is unchanged.
* `releaseLean_checks`, `refundLean_checks`, `refundContributionLean_checks`, `contributeLean_checks`,
  `contributeSol_checks`: what a $LEAN payment or a contribution checked before it made any call. A $LEAN
  payout checks that the bounty is AWARDED with its window over; then (`payOutLean_checks`, `PayOutChecks`) the
  recorded vault, Token-2022 and the vault's mint, and, if the vault holds anything to pay, that the account paid
  is a $LEAN account whose owner is the recorded winner, the wallet the award named (any such account: none that
  the winner closed or changed can keep the payout from it). With nothing to pay the destination is not looked
  at. A refund's destination is checked the same way against the refund owner.
* `postLean_pda`: under Agave's signer rule (`AgaveSigners`), the vault's owner is the address of the seeds
  `["vlt1", bounty, bump]` with the market's id, so the vault belongs to this bounty alone; `model_*` show a
  model runtime that lets such calls succeed satisfies every hypothesis it takes. The `*_layout_example`s show the
  layout hypotheses hold where the runtime puts the accounts.

The two sentences these are for, argued from them (they are about sequences of transactions; the theorems are
about one instruction each):

*An unawarded vault pays out only to its recorded sponsor and its receipts' contributors, and to each at most what
it put in.* Of a SOL bounty, lamports leave the bounty account only in Release, Refund and RefundContribution
(every other handler writes inside account data only, or, in Contribute, calls the System program to move lamports
in). Release needs the state AWARDED, which only Award writes. RefundContribution pays the receipt's recorded
contributor the receipt's amount (`settle_ok`, `refundContributionSol_ok`), which is the sum of the amounts that
contributor added through Contribute (`contribute_ok`: only Contribute writes a receipt's amount, the contributor
signed each time, and each time the same amount was moved into the bounty by the System transfer that follows),
and then deletes the receipt, so it pays once. Refund pays the recorded sponsor `lamports − base − contributed`
(`refundSol_ok`), and `contributed` is the sum of the live receipts' amounts (Contribute adds the same amount to
both, a settled receipt takes its amount from both, Release sets it to 0 when the escrow has gone to the winner):
so what is owed to the receipts stays in the bounty until each is settled. The sponsor's part is what the sponsor
and anyone else sent by plain transfers, which no receipt records.

*A payout sends the vault less the fee to the winner of a checker-signed award after the window.* `releaseSol_ok`:
the bounty is AWARDED, `now ≥ award_time + delay`, the account paid is the recorded `winner`, and it gets
`a − ⌊a/20⌋` of `a = lamports − base`, the fee vault the rest. The state AWARDED, `winner` and `award_time` are
written only by Award (`award_ok`: signed by the config's checker in force, on an OPEN bounty before
`expiry + grace`; of a SOL bounty the payee is none of the accounts Release names beside it and was passed
writable; of a $LEAN bounty it is an account the System program owns), and Veto (`veto_ok`: the admin in force,
within the window) clears them. Of a $LEAN bounty, `releaseLean_checks`
says the same of the state and the window and that an account paid anything is one the recorded winner owns; that
the whole vault then reaches it is the token program's part, tested.

Not proven here: what the System program and the token programs do in the calls (the transfer into a SOL bounty
in Contribute, every $LEAN movement, the canonical account's address and allocation), which is tested in LiteSVM against the
real programs (tests/); so the accounting above is a theorem for SOL escrow leaving a bounty and an argument, with
tests, for $LEAN; what `mintExts` establishes of the mint; the entrypoint's walk; and that the compiled bytes do
what the source says: the bytecode is tested, not proven (DESIGN.md §2.8).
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
    s.readU8 (b + 2) ≠ 0 ∧ key s (b + 40) = key s progId ∧ s.readU64 (b + 80) = 464 ∧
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
    key s (c + 40) = key s progId ∧ s.readU64 (c + 80) = 296 ∧ s.readU64 (c + 88) = configMagic ∧ s' = s := by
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

/-- The key the config takes for its admin in state `s` at time `now`: the pending admin (at 224) once
`admin_from` (at 256) is set and has come, else the admin (at 8). -/
def adminKey (s : SvmState) (config : AccountView) (now : UInt64) :=
  if (f64 s config 256 != 0 && decide (now ≥ f64 s config 256)) = true then fkey s config 224 else fkey s config 8

theorem adminAt_ok {c : AccountView} {now : UInt64} {s s' : SvmState} {p : Ptr}
    (h : adminAt (c + 88) now s = .ok p s') : key s p = adminKey s c now ∧ s' = s := by
  unfold adminAt loadU64 at h
  have h := load64_ok h
  obtain ⟨hp, hs⟩ := pure_ok h
  refine ⟨?_, hs⟩
  rw [← hp]; unfold adminKey
  simp only [f64, cAdminFrom, cNextAdmin, cAdmin]
  split <;> simp_all <;> subst_vars <;> rfl

theorem adminAt_same (d now : UInt64) : ∀ s a s', adminAt d now s = .ok a s' → s' = s := by
  intro s a s' h; unfold adminAt loadU64 at h; have h := load64_ok h; exact (pure_ok h).2

theorem isZeroKey_eq (p : Ptr) (s : SvmState) :
    isZeroKey p s = .ok (s.readU64 (p + 0) == 0 && s.readU64 (p + 8) == 0 && s.readU64 (p + 16) == 0 &&
      s.readU64 (p + 24) == 0) s := rfl

/-- What a payee must be (`checkPayee`), at Submit and at Award. Of a SOL bounty (kind 0): none of the bounty, its
sponsor, its fee vault and its config, and passed writable. Of a $LEAN bounty: an account whose owner is the System program
(32 zero bytes): a wallet, or an address with no account yet. -/
def PayeeOk (s : SvmState) (payee bounty : AccountView) : Prop :=
  (f8 s bounty 9 = 0 → akey s payee ≠ akey s bounty ∧ akey s payee ≠ fkey s bounty 48 ∧
    akey s payee ≠ fkey s bounty 144 ∧ akey s payee ≠ fkey s bounty 16 ∧ s.readU8 (payee + 2) ≠ 0) ∧
  (f8 s bounty 9 ≠ 0 → key s (payee + 40) = (0, 0, 0, 0))

theorem checkPayee_ok {payee bounty : AccountView} {s s' : SvmState} {u : Unit}
    (h : checkPayee payee bounty s = .ok u s') : PayeeOk s payee bounty ∧ s' = s := by
  unfold checkPayee loadU8 AccountView.dataPtr AccountView.ownerPtr at h
  have h := load8_ok h
  split at h
  · rename_i hk0
    have hk0' : f8 s bounty 9 = 0 := by simpa using hk0
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨n1, hs⟩ := requireNotKey_ok h1; rw [hs] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨n2, hs⟩ := requireNotKey_ok h1; rw [hs] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨n3, hs⟩ := requireNotKey_ok h1; rw [hs] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨n4, hs⟩ := requireNotKey_ok h1; rw [hs] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    simp only [AccountView.isWritable, bind_apply, rawLoadU8_apply, pure_apply, SvmStep.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨hwr, hs⟩ := require_ok h
    exact ⟨⟨fun _ => ⟨n1, n2, n3, n4, by simpa [ABI.accIsWritableOffset] using hwr⟩, fun hne => absurd hk0' hne⟩, hs⟩
  · rename_i hk1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [isZeroKey_eq] at h1; cases h1
    obtain ⟨hz, hs⟩ := require_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at hz
    have h0 := hz.1.1.1; rw [UInt64.add_zero] at h0
    refine ⟨⟨fun hk0 => absurd (by simpa using hk0) hk1, fun _ => ?_⟩, hs⟩
    simp only [key, ABI.accOwnerOffset] at *
    rw [h0, hz.1.1.2, hz.1.2, hz.2]

theorem checkPayee_same (payee bounty : AccountView) : ∀ s a s', checkPayee payee bounty s = .ok a s' → s' = s :=
  fun _ _ _ h => (checkPayee_ok h).2

/-- `checkNamed`: neither key a SetConfig names is the zero key (the System program's id, which nobody signs for). -/
theorem checkNamed_ok {a c : AccountView} {s s' : SvmState} {u : Unit} (h : checkNamed a c s = .ok u s') :
    akey s a ≠ (0, 0, 0, 0) ∧ akey s c ≠ (0, 0, 0, 0) ∧ s' = s := by
  unfold checkNamed AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [isZeroKey_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨n1, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [isZeroKey_eq] at h1; cases h1
  obtain ⟨n2, hs⟩ := require_ok h
  refine ⟨fun e => ?_, fun e => ?_, hs⟩ <;> simp only [akey, key, Prod.mk.injEq, UInt64.add_zero] at e n1 n2 <;>
    simp [e] at n1 n2

theorem checkNamed_same (a c : AccountView) : ∀ s x s', checkNamed a c s = .ok x s' → s' = s :=
  fun _ _ _ h => (checkNamed_ok h).2.2

/-- `keyDue`: the keys a SetConfig names are due at `now + max(old, new)`, and not before `hold` (the u32 at 140). -/
theorem keyDue_ok {d now old new due : UInt64} {s s' : SvmState} (h : keyDue d now old new s = .ok due s') :
    due.toNat = max (now.toNat + max old.toNat new.toNat) (s.readU32 (d + cHold)).toNat ∧ s' = s := by
  unfold keyDue loadU32 at h
  obtain ⟨t, s1, h1, h⟩ := bind_ok h; obtain ⟨ht, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  have h := load32_ok h
  obtain ⟨e, hs⟩ := pure_ok h
  refine ⟨?_, hs⟩
  rw [← e]
  have hm : (if new > old then new else old).toNat = max old.toNat new.toNat := by
    split
    · rename_i hgt; have := UInt64.lt_iff_toNat_lt.mp hgt; omega
    · rename_i hgt; have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hgt); omega
  rw [hm] at ht
  have hu : (s.readU32 (d + cHold)).toUInt64.toNat = (s.readU32 (d + cHold)).toNat := UInt32.toNat_toUInt64 _
  split
  · rename_i hgt; have := UInt64.lt_iff_toNat_lt.mp hgt; omega
  · rename_i hgt; have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hgt); omega

theorem keyDue_same (d now old new : UInt64) : ∀ s x s', keyDue d now old new s = .ok x s' → s' = s :=
  fun _ _ _ h => (keyDue_ok h).2

/-- A fee vault (`checkFeeVault`): passed writable, not executable, and not this program. -/
theorem checkFeeVault_ok {fv : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkFeeVault fv progId s = .ok u s') :
    s.readU8 (fv + 2) ≠ 0 ∧ s.readU8 (fv + 3) = 0 ∧ akey s fv ≠ key s progId ∧ s' = s := by
  unfold checkFeeVault at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  simp only [AccountView.isWritable, bind_apply, rawLoadU8_apply, pure_apply, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hwr, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  simp only [AccountView.isExecutable, bind_apply, rawLoadU8_apply, pure_apply, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hex, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨hnk, hs⟩ := requireNotKey_ok h
  exact ⟨by simpa [ABI.accIsWritableOffset] using hwr, by simpa [ABI.accIsExecutableOffset] using hex, hnk, hs⟩

theorem checkFeeVault_same (fv : AccountView) (progId : Ptr) :
    ∀ s a s', checkFeeVault fv progId s = .ok a s' → s' = s := fun _ _ _ h => (checkFeeVault_ok h).2.2.2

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

/-- A step that writes one byte. -/
theorem store8_ok {p : Ptr} {v : UInt8} {s s' : SvmState} {u : Unit} (h : rawStoreU8 p v s = .ok u s') :
    s' = s.writeU8 p v := by
  simp only [rawStoreU8, SvmStep.ok.injEq] at h; exact h.2.symm
theorem store64_ok {p : Ptr} {v : UInt64} {s s' : SvmState} {u : Unit} (h : rawStoreU64 p v s = .ok u s') :
    s' = s.writeU64 p v := by
  simp only [rawStoreU64, SvmStep.ok.injEq] at h; exact h.2.symm

/-- When the sponsor's part of a bounty may be refunded (`checkRefund`), in the state before: it is OPEN and has
expired (`now ≥ expiry + grace`), or OPEN and the sponsor signed while there is no submission and no receipt (a
cancel); or it is REFUNDING or PAID already. -/
def MayRefund (s : SvmState) (b sponsor : AccountView) (now : UInt64) : Prop :=
  (f8 s b 8 = stOpen ∧ ((f64 s b 184).toNat + (f64 s b 192).toNat ≤ now.toNat ∨
      (s.readU8 (sponsor + 1) ≠ 0 ∧ f32 s b 12 = 0 ∧ f64 s b 448 = 0))) ∨
    f8 s b 8 = stRefunding ∨ f8 s b 8 = stPaid

theorem checkRefund_ok {b sponsor : AccountView} {progId : Ptr} {now : UInt64} {kind : UInt8} {s s' : SvmState}
    {u : Unit} (h : checkRefund b sponsor progId now kind s = .ok u s') :
    key s (b + 40) = key s progId ∧ s.readU64 (b + 88) = bountyMagic ∧ f8 s b 9 = kind ∧
    akey s sponsor = fkey s b 48 ∧ MayRefund s b sponsor now ∧
    ((f8 s b 8 ≠ stOpen ∧ s' = s) ∨ (f8 s b 8 = stOpen ∧ s' = s.writeU8 (b + 88 + 8) stRefunding)) := by
  unfold checkRefund loadU8 loadU64 loadU32 storeU8 AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, ho, -, hm, hs⟩ := checkBounty_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hk, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsp, hs⟩ := requireKey_ok h1; rw [hs] at h
  have h := load8_ok h
  refine ⟨ho, hm, by simpa using hk, hsp, ?_⟩
  split at h
  · rename_i hst
    have hst' : f8 s b 8 = stOpen := by simpa using hst
    have h := load64_ok h
    have h := load64_ok h
    obtain ⟨last, s1, h1, h⟩ := bind_ok h; obtain ⟨hl, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
    dsimp only at h
    split at h
    · obtain ⟨_, s1, h1, h⟩ := bind_ok h
      simp only [AccountView.isSigner, bind_apply, rawLoadU8_apply, pure_apply, SvmStep.ok.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsg, hs⟩ := require_ok h1; rw [hs] at h
      have h := load32_ok h
      obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hz, hs⟩ := require_ok h1; rw [hs] at h
      have h := load64_ok h
      obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hr, hs⟩ := require_ok h1; rw [hs] at h
      exact ⟨Or.inl ⟨hst', Or.inr ⟨by simpa using hsg, by simpa using hz, by simpa using hr⟩⟩, Or.inr ⟨hst', store8_ok h⟩⟩
    · rename_i hge
      have := UInt64.le_iff_toNat_le.mp (by simpa using hge : last ≤ now)
      exact ⟨Or.inl ⟨hst', Or.inl (hl ▸ this)⟩, Or.inr ⟨hst', store8_ok h⟩⟩
  · rename_i hst
    obtain ⟨hc, hs⟩ := require_ok h
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    exact ⟨Or.inr hc, Or.inl ⟨by simpa using hst, hs⟩⟩

/-- The receipt's data `[receipt + 88, receipt + 168)` lies below the end of memory. -/
abbrev ReceiptFits (receipt : AccountView) : Prop := receipt.toNat + 88 + 80 < 2 ^ 64

theorem checkReceipt_ok {r : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkReceipt r progId s = .ok u s') :
    s.readU8 (r + 2) ≠ 0 ∧ key s (r + 40) = key s progId ∧ s.readU64 (r + 80) = 80 ∧ s' = s := by
  unfold checkReceipt AccountView.dataLen at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hw, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨hl, hs⟩ := require_ok h
  exact ⟨hw, ho, by simpa using hl, hs⟩

theorem checkReceipt_same (r : AccountView) (progId : Ptr) : ∀ s a s', checkReceipt r progId s = .ok a s' → s' = s :=
  fun _ _ _ h => (checkReceipt_ok h).2.2.2

theorem load16_ok {β : Type} {p : Ptr} {f : UInt16 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU16 p >>= f) s = .ok b s') : f (s.readU16 p) s = .ok b s' := h

/-- The walk over a mint's extensions only reads. -/
theorem mintExts_same (d len : UInt64) : ∀ (n : Nat) (off fuel : UInt64), fuel.toNat = n →
    ∀ s a s', mintExts d len off fuel s = .ok a s' → s' = s := by
  intro n
  induction n with
  | zero =>
    intro off fuel hf s a s' h
    have : fuel = 0 := UInt64.toNat_inj.mp (by rw [hf]; rfl)
    subst this
    rw [mintExts] at h; simp only [↓reduceDIte] at h; cases h
  | succ k ih =>
    intro off fuel hf s a s' h
    have hne : fuel ≠ 0 := fun e => by subst e; simp at hf
    rw [mintExts] at h; simp only [hne, ↓reduceDIte] at h
    split at h
    · exact (pure_ok h).2
    · unfold loadU16 at h
      have h := load16_ok h
      split at h
      · exact (pure_ok h).2
      · obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
        have h := load16_ok h
        refine ih _ (fuel - 1) ?_ s a s' h
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega

/-- An address inequality about account fields, from facts in `Nat` (`BountyFits`, `KeyApart`, …): the field offsets
unfolded in the goal alone (the context holds the whole program), then `omega`. -/
macro "place" : tactic => `(tactic| ((try simp only [bState, bKind, bBump, bSubs, bConfig, bSponsor, bRefundTo, bVault,
  bFeeVault, bBase, bExpiry, bGrace, bDelay, bHashes, bWinner, bCommitment, bVerdict, bAwardTime, bAwardIndex, bReceipts,
  bContributed, rBounty, rContributor, rAmount, cMinSol, cMinLean, cTerm, cCanonBump, cNextAdmin, cAdminFrom, cCanonBase, cHold, cAdmin,
  cChecker, cFeeVault, cLeanMint, cDecimals, cDelay, cGrace, cNextChecker, cNextFrom, ABI.accDataOffset,
  ABI.accLamportsOffset, ABI.accKeyOffset, AccountView.keyPtr, AccountView.dataPtr, Outside32, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
  UInt64.reduceToNat, Nat.reducePow]) <;> omega))

/-- From `h : x < lo ∨ hi ≤ x`, the same of a range that lies inside `[lo, hi)`. -/
macro "side" h:ident : tactic => `(tactic| (rcases $h:ident with $h | $h <;>
  first | (left; revert $h:ident; place) | (right; revert $h:ident; place)))
/-- A disjunction of two address inequalities, from the disjunction `h` in `Nat`. -/
macro "bycases" h:ident : tactic => `(tactic| (rcases $h:ident with $h | $h <;> first | (left; place) | (right; place)))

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
    ``AccountView.lamports, ``AccountView.dataPtr, ``AccountView.keyPtr, ``log64, ``checkTimes, ``requireNotKey,
    ``storeTerms, ``checkRefund, ``AccountView.isSigner, ``AccountView.isWritable,
    ``setDelayed, ``holdKeys]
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
  | some ``adminAt => leaf (← `(tactic| exact WritesIn.same (adminAt_same _ _)))
  | some ``checkPayee => leaf (← `(tactic| exact WritesIn.same (checkPayee_same _ _)))
  | some ``checkFeeVault => leaf (← `(tactic| exact WritesIn.same (checkFeeVault_same _ _)))
  | some ``checkNamed => leaf (← `(tactic| exact WritesIn.same (checkNamed_same _ _)))
  | some ``keyDue => leaf (← `(tactic| exact WritesIn.same (keyDue_same _ _ _ _)))
  | some ``checkDue => leaf (← `(tactic| exact WritesIn.same (checkDue_same _ _ _ _)))
  | some ``checkReceipt => leaf (← `(tactic| exact WritesIn.same (checkReceipt_same _ _)))
  | some ``mintExts => leaf (← `(tactic| exact WritesIn.same (mintExts_same _ _ _ _ _ rfl)))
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

/-- The bounty's data `[bounty + 88, bounty + 552)` lies below the end of memory. -/
abbrev BountyFits (bounty : AccountView) : Prop := bounty.toNat + 88 + 464 < 2 ^ 64
/-- The config's data `[config + 88, config + 384)` lies below the end of memory. -/
abbrev ConfigFits (config : AccountView) : Prop := config.toNat + 88 + 296 < 2 ^ 64

theorem submit_writes {prover bounty payee : AccountView} {progId : Ptr} {now : UInt64} (hb : BountyFits bounty) :
    WritesIn (bounty + 88) (bounty + 88 + 464) (submit prover bounty payee progId now) := by
  unfold submit log64 storeU32 loadU8 loadU64 loadU32 AccountView.dataPtr; writes

theorem award_writes {checker config bounty payee : AccountView} {progId ixPtr : Ptr} {now : UInt64}
    (hb : BountyFits bounty) :
    WritesIn (bounty + 88) (bounty + 88 + 464) (award checker config bounty payee progId ixPtr now) := by
  unfold award storeU8 storeU64 storeU32 loadU8 loadU64 loadU32 AccountView.dataPtr AccountView.keyPtr
  writes

theorem veto_writes {admin config bounty : AccountView} {progId : Ptr} {now : UInt64} (hb : BountyFits bounty) :
    WritesIn (bounty + 88) (bounty + 88 + 464) (veto admin config bounty progId now) := by
  unfold veto storeU8 loadU8 loadU64 AccountView.dataPtr; writes

theorem setConfig_writes {admin config newAdmin checker feeVault : AccountView} {progId ixPtr : Ptr} {now floor : UInt64}
    (hc : ConfigFits config) :
    WritesIn (config + 88) (config + 88 + 296) (setConfig admin config newAdmin checker feeVault progId ixPtr now floor) := by
  unfold setConfig loadU64 AccountView.dataPtr AccountView.keyPtr
  writes

/-! ## Submit -/

/-- Submit: the prover signed; the bounty is this program's, initialized, OPEN, and not expired (`now < expiry`);
the payee is one Award would take (`PayeeOk`);
the count of submissions went up by exactly one and the bounty stays OPEN; no byte but the count's four changed
(so no lamports moved). -/
theorem submit_ok {prover bounty payee : AccountView} {progId : Ptr} {now : UInt64} {s s' : SvmState} {u : Unit}
    (hb : BountyFits bounty) (h : submit prover bounty payee progId now s = .ok u s') :
    s.readU8 (prover + 1) ≠ 0 ∧ key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧
    f8 s bounty 8 = stOpen ∧ now < f64 s bounty 184 ∧ PayeeOk s payee bounty ∧
    (f32 s' bounty 12).toNat = (f32 s bounty 12).toNat + 1 ∧ f8 s' bounty 8 = stOpen ∧
    (∀ x, x < bounty + 88 + 12 ∨ bounty + 88 + 16 ≤ x → s'.mem x = s.mem x) := by
  unfold submit loadU8 loadU64 loadU32 storeU32 log64 AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsg, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, ho, -, hm, hs⟩ := checkBounty_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hex, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hpay, hs⟩ := checkPayee_ok h1; rw [hs] at h
  have h := load32_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hk, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  simp only [rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  simp only [sysLog64, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h
  have hk' : s.readU32 (bounty + 88 + 12) < 0xFFFFFFFF := by simpa using hk
  have hst' : s.readU8 (bounty + 88 + 8) = stOpen := by simpa using hst
  refine ⟨hsg, ho, hm, hst', by simpa using hex, hpay, ?_, ?_, fun x hx => ?_⟩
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
  (acc.toNat + 40 ≤ bounty.toNat + 88 ∨ bounty.toNat + 88 + 464 ≤ acc.toNat + 8) ∧ acc.toNat + 40 < 2 ^ 64

/-- Award: the config is this program's and the bounty's own; the transaction was signed by the account whose key
is the config's checker at this time (`checkerKey`); the bounty was OPEN, the index below the count of
submissions, and `now < expiry + grace`. Of a SOL bounty (kind 0) the payee is none of the bounty, its sponsor and
its fee vault, and was passed writable; of a $LEAN bounty the payee is a key (the winner's wallet) whose account
the System program owns (`PayeeOk`, the same check Submit makes). Afterwards the bounty is AWARDED and its winner is the payee's key; nothing was written outside
the bounty's data (so no lamports moved). -/
theorem award_ok {checker config bounty payee : AccountView} {progId ixPtr : Ptr} {now : UInt64} {s s' : SvmState}
    {u : Unit} (hb : BountyFits bounty) (hp : KeyApart payee bounty)
    (h : award checker config bounty payee progId ixPtr now s = .ok u s') :
    key s (config + 40) = key s progId ∧ key s (bounty + 40) = key s progId ∧ fkey s bounty 16 = akey s config ∧
    s.readU8 (checker + 1) ≠ 0 ∧ akey s checker = checkerKey s config now ∧ f8 s bounty 8 = stOpen ∧
    s.readU32 (ixPtr + 1) < f32 s bounty 12 ∧ now.toNat < (f64 s bounty 184).toNat + (f64 s bounty 192).toNat ∧
    PayeeOk s payee bounty ∧
    f8 s' bounty 8 = stAwarded ∧ fkey s' bounty 336 = akey s payee ∧
    (∀ x, x < bounty + 88 ∨ bounty + 88 + 464 ≤ x → s'.mem x = s.mem x) := by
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
  have hlt : now < last := by simpa using hn
  have hnow := UInt64.lt_iff_toNat_lt.mp hlt
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsol, hs⟩ := checkPayee_ok h1; rw [hs] at h
  -- the state and winner come from the stores
  (
    obtain ⟨_, s3, h3, h⟩ := bind_ok h
    simp only [rawStoreU8, SvmStep.ok.injEq] at h3; obtain ⟨-, rfl⟩ := h3
    obtain ⟨_, s4, h4, h⟩ := bind_ok h
    obtain ⟨hk4, hf4, -⟩ := copyKey_ok (by place) h4
    have hm := (WritesIn.run (lo := bounty + 88 + 368) (hi := bounty + 88 + 464) h (by writes)).1
    refine ⟨hco, hbo, hcf.symm, hsg, hck.trans hcp, by simpa using hst, by simpa using hix, hl ▸ hnow,
      hsol, ?_, ?_, hw.1⟩
    · show s'.mem (bounty + 88 + 8) = _
      rw [hm _ (Or.inl (by place)), hf4 _ (by place)]
      exact mem_writeU8_same _ _ _
    · show key s' (bounty + 88 + 336) = _
      rw [key_frame hm (Or.inl (by place)) (by place)]
      have hpk : (payee.keyPtr).toNat + 32 ≤ (bounty + 88).toNat ∨ (bounty + 88 + 464).toNat ≤ (payee.keyPtr).toNat := by
        rcases hp'.1 with hq | hq
        · left; place
        · right; place
      refine hk4.trans (key_frame (lo := bounty + 88) (hi := bounty + 88 + 464)
        (fun x hx => mem_writeU8_ne _ _ _ _ (by intro e; subst e; rcases hx with hx | hx <;> revert hx <;> place))
        hpk (by place)))

/-! ## Veto -/

/-- Veto: the config is this program's and the bounty's own, signed by its admin in force at this time (`adminKey`); the bounty was AWARDED and its veto
window open (`now < award_time + delay`). Afterwards the bounty is OPEN; nothing was written outside its data. -/
theorem veto_ok {admin config bounty : AccountView} {progId : Ptr} {now : UInt64} {s s' : SvmState} {u : Unit}
    (hb : BountyFits bounty) (h : veto admin config bounty progId now s = .ok u s') :
    key s (config + 40) = key s progId ∧ key s (bounty + 40) = key s progId ∧ s.readU8 (admin + 1) ≠ 0 ∧
    akey s admin = adminKey s config now ∧ akey s config = fkey s bounty 16 ∧ f8 s bounty 8 = stAwarded ∧
    now.toNat < (f64 s bounty 432).toNat + (f64 s bounty 200).toNat ∧ f8 s' bounty 8 = stOpen ∧
    (∀ x, x < bounty + 88 ∨ bounty + 88 + 464 ≤ x → s'.mem x = s.mem x) := by
  have hw := (veto_writes (admin := admin) (config := config) (progId := progId) (now := now) hb).run h
  unfold veto storeU8 loadU8 loadU64 AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hco, -, -, hs⟩ := checkConfig_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hbo, -, -, hs⟩ := checkBounty_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsg, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨ap, s1, h1, h⟩ := bind_ok h; obtain ⟨hap, hs⟩ := adminAt_ok h1; rw [hs] at h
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
  have hm := (WritesIn.run (lo := bounty + 88 + 336) (hi := bounty + 88 + 464) h (by writes)).1
  refine ⟨hco, hbo, hsg, had.trans hap, hcf, by simpa using hst, ?_, ?_, hw.1⟩
  · have := UInt64.lt_iff_toNat_lt.mp (by simpa using hn : now < last); exact hl ▸ this
  · show s'.mem (bounty + 88 + 8) = _
    rw [hm _ (Or.inl (by place))]; exact mem_writeU8_same _ _ _

/-! ## Post -/

theorem readU64_writeU64_zero (s : SvmState) (p v : UInt64) : (s.writeU64 (p + 0) v).readU64 p = v := by
  rw [UInt64.add_zero]; exact readU64_writeU64_same s p v

/-- Post (its common part), of a keypair bounty: under the hypothesis that the bounty account signed (the branch
that makes a canonical account, with its two calls of the System program, is not taken; it is not proven here).
The sponsor signed; the config is this program's and initialized; the bounty is this program's, 464 bytes, was not
initialized (magic 0) and holds at least `bountyRent` lamports; the sponsor is neither the config's fee vault nor
its $LEAN mint, and the bounty is not the fee vault (so Release and Refund never see one account twice); the
sponsor is neither this program nor Token-2022;
`kind ≤ 1`; `now < expiry ≤ now + 2 years` for the
expiry in the data. Afterwards the bounty is initialized (its magic) and OPEN; nothing was written outside its data
(so no lamports moved). -/
theorem postCommon_ok {sponsor bounty config sysProg base : AccountView} {progId ixPtr : Ptr} {now : UInt64}
    {s s' : SvmState} {u : Unit} (hb : BountyFits bounty) (hsig : s.readU8 (bounty + 1) ≠ 0)
    (h : postCommon sponsor bounty config sysProg base progId ixPtr now s = .ok u s') :
    s.readU8 (sponsor + 1) ≠ 0 ∧ key s (bounty + 40) = key s progId ∧
    s.readU64 (bounty + 80) = 464 ∧ s.readU64 (bounty + 88) = 0 ∧ bountyRent ≤ bal s bounty ∧
    key s (config + 40) = key s progId ∧
    akey s sponsor ≠ fkey s config 72 ∧ akey s sponsor ≠ fkey s config 104 ∧ akey s bounty ≠ fkey s config 72 ∧
    akey s sponsor ≠ key s progId ∧ ¬ IsT22 s (sponsor + 8) ∧
    s.readU8 (ixPtr + 1) ≤ 1 ∧ now < s.readU64 (ixPtr + 3) ∧
    (s.readU64 (ixPtr + 3)).toNat ≤ now.toNat + 63158400 ∧
    s'.readU64 (bounty + 88) = bountyMagic ∧ f8 s' bounty 8 = stOpen ∧
    (∀ x, x < bounty + 88 ∨ bounty + 88 + 464 ≤ x → s'.mem x = s.mem x) := by
  unfold postCommon storeU8 storeU64 loadU8 loadU64 AccountView.dataLen AccountView.readDataU64 AccountView.dataPtr
    AccountView.lamports at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hss, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hco, -, -, hs⟩ := checkConfig_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  simp only [AccountView.isSigner, bind_apply, rawLoadU8_apply, pure_apply, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hc : (s.readU8 (bounty + ABI.accIsSignerOffset) != 0) = true := by
    simpa [ABI.accIsSignerOffset] using hsig
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hw := (WritesIn.run (lo := bounty + 88) (hi := bounty + 88 + 464) h (by writes)).1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hbo, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hl, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hz, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hrent, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨nk1, hs⟩ := requireNotKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨nk2, hs⟩ := requireNotKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨nk3, hs⟩ := requireNotKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨nk4, hs⟩ := requireNotKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [isToken2022_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hnt, hs⟩ := require_ok h1; rw [hs] at h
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
  have hm := (WritesIn.run (lo := bounty + 88 + 9) (hi := bounty + 88 + 464) h (by writes)).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
  refine ⟨hss, hbo, by simpa using hl, by simpa using hz, by simpa [bal] using hrent, hco, nk1, nk2, nk3, nk4,
    (fun hT => by
      obtain ⟨a, b, c, d⟩ := hT; rw [UInt64.add_zero] at a
      simp [AccountView.keyPtr, ABI.accKeyOffset, a, b, c, d] at hnt),
    by simpa using hk,
    hex.1, ?_, ?_, ?_, hw⟩
  · have := UInt64.le_iff_toNat_le.mp hex.2; simp only [maxExpiry, UInt64.reduceToNat] at hlast; omega
  · rw [read64_frame hm (Or.inl (by place)) (by place),
      readU64_writeU8_outside _ _ _ _ (by place) (by place)]
    exact readU64_writeU64_zero _ _ _
  · show s'.mem (bounty + 88 + 8) = _
    rw [hm _ (Or.inl (by place))]; exact mem_writeU8_same _ _ _

/-! ## InitConfig, SetConfig -/

/-- The five terms of InitConfig and SetConfig (`storeTerms`, their last step): it succeeds only if, in the
instruction data as it reads it, `floor ≤ delay ≤ 30 days` (the floor is the build's: two days in the program
deployed on mainnet, `Market.entrypoint`), `grace ≤ 90 days` and `0 < term ≤ 2 years`. -/
theorem storeTerms_ok {d ixPtr : Ptr} {floor : UInt64} {s s' : SvmState} {u : Unit}
    (h : storeTerms d ixPtr floor s = .ok u s') :
    floor ≤ s.readU64 (ixPtr + 1) ∧ s.readU64 (ixPtr + 1) ≤ maxDelay ∧ s.readU64 (ixPtr + 9) ≤ maxGrace ∧
    0 < s.readU64 (ixPtr + 33) ∧ s.readU64 (ixPtr + 33) ≤ maxExpiry := by
  unfold storeTerms checkTimes loadU64 at h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨htm, hs⟩ := require_ok h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htm
  exact ⟨htm.1.1.1.1, htm.1.1.1.2, htm.1.1.2, htm.1.2, htm.2⟩

theorem store32_ok {p : Ptr} {v : UInt32} {s s' : SvmState} {u : Unit} (h : rawStoreU32 p v s = .ok u s') :
    s' = s.writeU32 p v := by
  simp only [rawStoreU32, SvmStep.ok.injEq] at h; exact h.2.symm

/-- A 32-bit word reads the same in two states that agree on its 4 bytes. -/
theorem readU32_congr {s s' : SvmState} {p : Ptr} (h : ∀ k : UInt64, k < 4 → s'.mem (p + k) = s.mem (p + k)) :
    s'.readU32 p = s.readU32 p := by
  apply UInt32.toNat_inj.mp
  have e0 := h 0 (by decide); rw [UInt64.add_zero] at e0
  rw [readU32_toNat, readU32_toNat, e0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- `holdKeys`: after a SetConfig that lowered the delay (`new < old`), `hold` is at least `now + old`; it never
decreases; nothing else is written. -/
theorem holdKeys_ok {d now old new : UInt64} {s s' : SvmState} {u : Unit} (hd : d.toNat + 296 < 2 ^ 64)
    (h : holdKeys d now old new s = .ok u s') :
    (s'.readU32 (d + cHold)).toNat =
      (if new < old then max (s.readU32 (d + cHold)).toNat (now.toNat + old.toNat) else (s.readU32 (d + cHold)).toNat) ∧
    (∀ x, x < d + cHold ∨ d + cHold + 4 ≤ x → s'.mem x = s.mem x) := by
  unfold holdKeys loadU32 storeU32 at h
  split at h
  · rename_i hlt
    obtain ⟨t, s1, h1, h⟩ := bind_ok h; obtain ⟨ht, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hb, hs⟩ := require_ok h1; rw [hs] at h
    have h := load32_ok h
    have hb' : t.toNat ≤ 4294967295 := by
      have := UInt64.le_iff_toNat_le.mp (by simpa using hb); simpa using this
    have hu : (s.readU32 (d + cHold)).toUInt64.toNat = (s.readU32 (d + cHold)).toNat := UInt32.toNat_toUInt64 _
    rw [if_pos hlt]
    split at h
    · rename_i hgt
      have e := store32_ok h; subst e
      have hgt' := UInt64.lt_iff_toNat_lt.mp hgt
      refine ⟨?_, fun x hx => mem_writeU32_outside s _ x _ (by place) hx⟩
      rw [readU32_writeU32_same, UInt64.toNat_toUInt32]
      omega
    · rename_i hgt
      obtain ⟨-, hs⟩ := pure_ok h; subst hs
      have hgt' := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hgt)
      exact ⟨by omega, fun _ _ => rfl⟩
  · rename_i hlt
    obtain ⟨-, hs⟩ := pure_ok h; subst hs
    rw [if_neg hlt]
    exact ⟨rfl, fun _ _ => rfl⟩

theorem read64_frame2 {s s' : SvmState} {lo1 hi1 lo2 hi2 p : UInt64}
    (h : ∀ x, x < lo1 ∨ hi1 ≤ x → x < lo2 ∨ hi2 ≤ x → s'.mem x = s.mem x)
    (h1 : p.toNat + 8 ≤ lo1.toNat ∨ hi1.toNat ≤ p.toNat) (h2 : p.toNat + 8 ≤ lo2.toNat ∨ hi2.toNat ≤ p.toNat)
    (nw : p.toNat + 8 < 2 ^ 64) : s'.readU64 p = s.readU64 p :=
  readU64_congr fun k hk => h _ (by rcases h1 with h1 | h1 <;> addr_omega) (by rcases h2 with h2 | h2 <;> addr_omega)

theorem key_frame2 {s s' : SvmState} {lo1 hi1 lo2 hi2 p : UInt64}
    (h : ∀ x, x < lo1 ∨ hi1 ≤ x → x < lo2 ∨ hi2 ≤ x → s'.mem x = s.mem x)
    (h1 : p.toNat + 32 ≤ lo1.toNat ∨ hi1.toNat ≤ p.toNat) (h2 : p.toNat + 32 ≤ lo2.toNat ∨ hi2.toNat ≤ p.toNat)
    (nw : p.toNat + 32 < 2 ^ 64) : key s' p = key s p := by
  have w : ∀ o : UInt64, o.toNat ≤ 24 → s'.readU64 (p + o) = s.readU64 (p + o) := fun o ho =>
    read64_frame2 h (by rcases h1 with h1 | h1 <;> addr_omega) (by rcases h2 with h2 | h2 <;> addr_omega)
      (by addr_omega)
  have w0 := w 0 (by decide); rw [UInt64.add_zero] at w0
  unfold key; rw [w0, w 8 (by decide), w 16 (by decide), w 24 (by decide)]

/-! ## The delayed keys of a config: the checker and the admin -/

/-- The key in force at time `τ` of a delayed key in config data at `d`: the pending key (at `next`) once its time
(the word after it) is set and has come, else the key at `cur`. `checkerKey` and `adminKey` are this. -/
def inForce (s : SvmState) (d cur next τ : UInt64) :=
  if (s.readU64 (d + (next + 32)) != 0 && decide (τ ≥ s.readU64 (d + (next + 32)))) = true then key s (d + next)
  else key s (d + cur)

theorem checkerKey_eq (s : SvmState) (c : AccountView) (τ : UInt64) :
    checkerKey s c τ = inForce s (c + 88) 40 160 τ := by
  simp only [checkerKey, inForce, f64, fkey, UInt64.reduceAdd]

theorem adminKey_eq (s : SvmState) (c : AccountView) (τ : UInt64) :
    adminKey s c τ = inForce s (c + 88) 8 224 τ := by
  simp only [adminKey, inForce, f64, fkey, UInt64.reduceAdd]

theorem inForce_congr {s s' : SvmState} {d cur next : UInt64} (τ : UInt64)
    (ht : s'.readU64 (d + (next + 32)) = s.readU64 (d + (next + 32))) (hn : key s' (d + next) = key s (d + next))
    (hk : key s' (d + cur) = key s (d + cur)) : inForce s' d cur next τ = inForce s d cur next τ := by
  unfold inForce; rw [ht, hn, hk]

theorem zw5_last (s : SvmState) (b o : UInt64) : (Spec.zw s b o 5).readU64 (b + (o + 32)) = 0 := by
  simp only [Spec.zw]
  have e : o + 8 + 8 + 8 + 8 = o + 32 := by simp [UInt64.add_assoc]
  rw [e]; exact readU64_writeU64_same _ _ _

/-- Five words zeroed: the last reads 0, and nothing outside the forty bytes changed. -/
theorem zeroWords5_ok {d o : UInt64} {s s' : SvmState} {u : Unit} (hfit : (d + o).toNat + 40 < 2 ^ 64)
    (h : CPI.zeroWords d o 5 s = .ok u s') :
    s'.readU64 (d + (o + 32)) = 0 ∧ (∀ x, x < d + o ∨ d + o + 40 ≤ x → s'.mem x = s.mem x) := by
  have fr := (WritesIn.run (lo := d + o) (hi := d + o + 40) h
    (WritesIn.zeroWords (UInt64.le_refl _) (by addr_omega))).1
  rw [Spec.zeroWords_apply] at h; cases h
  exact ⟨zw5_last s d o, fr⟩

/-- The second half of `setDelayed`, as its source has it: what is done with the key wanted, once a change that
had come due has taken effect. -/
def delayedTail (d : Ptr) (cur next : UInt64) (want : Ptr) (due : UInt64) : SolanaM Unit := do
  if (← pubkeyEq want (d + cur)) then
    CPI.zeroWords d next 5
  else
    let t ← rawLoadU64 (d + (next + 32))
    let same ← pubkeyEq want (d + next)
    if !(same && t != 0) then
      copyKey (d + next) want
      rawStoreU64 (d + (next + 32)) due

/-- Where a delayed key's fields lie: the key at `cur` before the pending key at `next` and its time, all inside
296 bytes at `d` below the end of memory, and the key wanted outside them. -/
def DelayedFits (d cur next want : UInt64) : Prop :=
  d.toNat + 296 < 2 ^ 64 ∧ cur.toNat + 32 ≤ next.toNat ∧ next.toNat + 40 ≤ 296 ∧
  (want.toNat + 32 ≤ d.toNat ∨ d.toNat + 296 ≤ want.toNat) ∧ want.toNat + 32 < 2 ^ 64

theorem delayedTail_ok {d cur next want due : UInt64} {t s' : SvmState} {u : Unit}
    (hf : DelayedFits d cur next want) (h : delayedTail d cur next want due t = .ok u s') :
    key s' (d + cur) = key t (d + cur) ∧
    (key t want = key t (d + cur) → s'.readU64 (d + (next + 32)) = 0) ∧
    (key t want ≠ key t (d + cur) →
      (s'.readU64 (d + (next + 32)) = due ∧ key s' (d + next) = key t want) ∨
      (key t want = key t (d + next) ∧ t.readU64 (d + (next + 32)) ≠ 0 ∧ s' = t)) ∧
    (∀ x, x < d + next ∨ d + next + 40 ≤ x → s'.mem x = t.mem x) := by
  obtain ⟨hd, hcur, hnext, hw, hwn⟩ := hf
  unfold delayedTail at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
  split at h
  · rename_i hc
    have hc' : key t want = key t (d + cur) := by simpa using hc
    obtain ⟨z, fr⟩ := zeroWords5_ok (by place) h
    exact ⟨key_frame fr (Or.inl (by place)) (by place), fun _ => z, fun hne => absurd hc' hne, fr⟩
  · rename_i hc
    have hc' : key t want ≠ key t (d + cur) := by simpa using hc
    have h := load64_ok h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
    split at h
    · obtain ⟨_, t3, h3, h⟩ := bind_ok h
      obtain ⟨hk3, hf3, -⟩ := copyKey_ok (by place) h3
      have e := store64_ok h; subst e
      have w3 : ∀ x, x < d + next ∨ d + next + 32 ≤ x → t3.mem x = t.mem x := fun x hx => hf3 x hx
      have w4 : ∀ x, x < d + (next + 32) ∨ d + (next + 32) + 8 ≤ x →
          (t3.writeU64 (d + (next + 32)) due).mem x = t3.mem x :=
        fun x hx => mem_writeU64_outside _ _ _ _ (by place) hx
      refine ⟨?_, fun he => absurd he hc', fun _ => Or.inl ⟨readU64_writeU64_same _ _ _, ?_⟩, fun x hx => ?_⟩
      · exact (key_frame w4 (Or.inl (by place)) (by place)).trans (key_frame w3 (Or.inl (by place)) (by place))
      · exact (key_frame w4 (Or.inl (by place)) (by place)).trans hk3
      · rw [w4 x (by side hx), w3 x (by side hx)]
    · rename_i hcond
      obtain ⟨-, rfl⟩ := pure_ok h
      have hcond : (decide (key s' want = key s' (d + next)) && s'.readU64 (d + (next + 32)) != 0) = true := by
        simpa using hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcond
      exact ⟨rfl, fun he => absurd he hc', fun _ => Or.inr ⟨hcond.1, hcond.2, rfl⟩, fun _ _ => rfl⟩

/-- `setDelayed`, of a delayed key (the checker, the admin) and the key wanted for it, at time `now`. Afterwards the
key at `cur` is the key that was in force at `now` (a change that had come due has taken effect; nothing else ever
writes there). If the key wanted is that key, nothing is pending. Otherwise either the key wanted is pending with
the time `due`, or it was the pending key already, not yet due, and it keeps its time. Nothing is written but the
key at `cur`, the pending key and its time. -/
theorem setDelayed_ok {d cur next want now due : UInt64} {s s' : SvmState} {u : Unit}
    (hf : DelayedFits d cur next want) (h : setDelayed d cur next want now due s = .ok u s') :
    key s' (d + cur) = inForce s d cur next now ∧
    (key s want = inForce s d cur next now → s'.readU64 (d + (next + 32)) = 0) ∧
    (key s want ≠ inForce s d cur next now →
      (s'.readU64 (d + (next + 32)) = due ∧ key s' (d + next) = key s want) ∨
      (¬ ((s.readU64 (d + (next + 32)) != 0 && decide (now ≥ s.readU64 (d + (next + 32)))) = true) ∧
        s'.readU64 (d + (next + 32)) = s.readU64 (d + (next + 32)) ∧ key s' (d + next) = key s (d + next))) ∧
    (∀ x, x < d + cur ∨ d + cur + 32 ≤ x → x < d + next ∨ d + next + 40 ≤ x → s'.mem x = s.mem x) := by
  have hf' := hf
  obtain ⟨hd, hcur, hnext, hw, hwn⟩ := hf
  unfold setDelayed loadU64 storeU64 at h
  have h := load64_ok h
  dsimp only at h
  split at h
  · -- a change had come due: it takes effect first
    rename_i hdue
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hk1, hf1, -⟩ := copyKey_ok (by place) h1
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨z2, fr2⟩ := zeroWords5_ok (by place) h2
    have h : delayedTail d cur next want due s2 = .ok u s' := h
    obtain ⟨tk, tb, tc, tfr⟩ := delayedTail_ok hf' h
    have w1 : ∀ x, x < d + cur ∨ d + cur + 32 ≤ x → s1.mem x = s.mem x := fun x hx => hf1 x hx
    have kc : key s2 (d + cur) = key s (d + next) :=
      (key_frame fr2 (Or.inl (by place)) (by place)).trans hk1
    have kw : key s2 want = key s want :=
      (key_frame fr2 (by bycases hw) (by place)).trans (key_frame w1 (by bycases hw) (by place))
    have hF : inForce s d cur next now = key s (d + next) := by unfold inForce; rw [if_pos hdue]
    rw [hF]; rw [kc, kw] at tb tc; rw [kc] at tk
    refine ⟨tk, tb, fun hne => ?_, fun x x1 x2 => ?_⟩
    · rcases tc hne with a | ⟨-, b, -⟩
      · exact Or.inl a
      · exact absurd z2 b
    · rw [tfr x x2, fr2 x x2, w1 x x1]
  · -- nothing had come due
    rename_i hdue
    have h : delayedTail d cur next want due s = .ok u s' := h
    obtain ⟨tk, tb, tc, tfr⟩ := delayedTail_ok hf' h
    have hF : inForce s d cur next now = key s (d + cur) := by unfold inForce; rw [if_neg hdue]
    rw [hF]
    refine ⟨tk, tb, fun hne => ?_, fun x _ x2 => tfr x x2⟩
    rcases tc hne with a | ⟨-, -, rfl⟩
    · exact Or.inl a
    · exact Or.inr ⟨hdue, rfl, rfl⟩

/-- After `setDelayed` at time `now`, at every time before `due` the key in force is one the config as it was would
have had in force, at `now` or at that time: never a key this call named (unless it was the pending key already,
which comes in force at its own time, not sooner). -/
theorem setDelayed_inForce {d cur next want now due : UInt64} {s s' : SvmState} {u : Unit}
    (hf : DelayedFits d cur next want) (h : setDelayed d cur next want now due s = .ok u s') (τ : UInt64)
    (hτ : τ < due) :
    inForce s' d cur next τ = inForce s d cur next now ∨ inForce s' d cur next τ = inForce s d cur next τ := by
  obtain ⟨hk, hb, hc, -⟩ := setDelayed_ok hf h
  by_cases hW : key s want = inForce s d cur next now
  · left
    unfold inForce at hk ⊢; rw [hb hW]; simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hk
  · rcases hc hW with ⟨ht, -⟩ | ⟨hnd, ht, hn⟩
    · left
      have : ¬ τ ≥ due := UInt64.not_le.mpr hτ
      unfold inForce at hk ⊢; rw [ht]
      simp only [this, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hk
    · right
      have hk' : key s' (d + cur) = key s (d + cur) := by
        rw [hk]; unfold inForce; rw [if_neg hnd]
      exact inForce_congr τ ht hn hk'

/-! ## InitConfig, SetConfig -/

/-- What `storeTerms` writes: the two times, the two minimums and the term (the words at 144, 152 and 200 to 224). -/
theorem storeTerms_frame {d ixPtr : Ptr} {floor : UInt64} {s s' : SvmState} {u : Unit} (hd : d.toNat + 296 < 2 ^ 64)
    (h : storeTerms d ixPtr floor s = .ok u s') :
    ∀ x, x < d + 144 ∨ d + 160 ≤ x → x < d + 200 ∨ d + 224 ≤ x → s'.mem x = s.mem x := by
  unfold storeTerms checkTimes loadU64 storeU64 at h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; have e := store64_ok h1; subst e
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; have e := store64_ok h1; subst e
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; have e := store64_ok h1; subst e
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; have e := store64_ok h1; subst e
  have e := store64_ok h; subst e
  intro x x1 x2
  rw [mem_writeU64_outside _ _ _ _ (by place) (by side x2), mem_writeU64_outside _ _ _ _ (by place) (by side x2),
    mem_writeU64_outside _ _ _ _ (by place) (by side x2), mem_writeU64_outside _ _ _ _ (by place) (by side x1),
    mem_writeU64_outside _ _ _ _ (by place) (by side x1)]

/-- Another account's key `[acc + 8, acc + 40)` apart from the config's data, below the end of memory. -/
abbrev CKeyApart (acc config : AccountView) : Prop :=
  (acc.toNat + 40 ≤ config.toNat + 88 ∨ config.toNat + 88 + 296 ≤ acc.toNat + 8) ∧ acc.toNat + 40 < 2 ^ 64

/-- The instruction data of a config instruction (42 bytes at most) apart from the config's data. -/
abbrev IxApart (ixPtr : Ptr) (config : AccountView) : Prop :=
  (ixPtr.toNat + 42 ≤ config.toNat + 88 ∨ config.toNat + 88 + 296 ≤ ixPtr.toNat) ∧ ixPtr.toNat + 42 < 2 ^ 64

theorem read64_in {s s' : SvmState} {lo hi p : UInt64} (h : ∀ x, lo ≤ x → x < hi → s'.mem x = s.mem x)
    (h1 : lo.toNat ≤ p.toNat) (h2 : p.toNat + 8 ≤ hi.toNat) : s'.readU64 p = s.readU64 p := by
  have := hi.toNat_lt
  exact readU64_congr fun k hk => h _ (by addr_omega) (by addr_omega)

theorem key_in {s s' : SvmState} {lo hi p : UInt64} (h : ∀ x, lo ≤ x → x < hi → s'.mem x = s.mem x)
    (h1 : lo.toNat ≤ p.toNat) (h2 : p.toNat + 32 ≤ hi.toNat) : key s' p = key s p := by
  have := hi.toNat_lt
  have w : ∀ o : UInt64, o.toNat ≤ 24 → s'.readU64 (p + o) = s.readU64 (p + o) := fun o ho =>
    read64_in h (by addr_omega) (by addr_omega)
  have w0 := w 0 (by decide); rw [UInt64.add_zero] at w0
  unfold key; rw [w0, w 8 (by decide), w 16 (by decide), w 24 (by decide)]

/-- From `lo ≤ x` and `x < hi`, that `x` is outside a range that does not meet `[lo, hi)`. -/
macro "inside" a:ident b:ident : tactic => `(tactic| first
  | (left; revert $a:ident $b:ident; place) | (right; revert $a:ident $b:ident; place))

/-- SetConfig at time `now`: the config is this program's, initialized and writable; it was signed by its admin in
force (`adminKey`); the fee vault account was passed writable, is not executable and is not this program; neither
key named is the zero key. With `due = max(now + max(old delay, new delay), hold)` (`hold`: the u32 at 140), and
the new delay at least the build's floor (so `due ≥ now + floor`): at
every time before `due`, the checker in force is one the config as it was would have had in force, at `now` or at
that time, and so is the admin in force. So no key this call names is the checker or the admin before `due`
(unless it was pending already, which keeps its own time); until then the admin that was in force can still veto,
and can take the change back by naming the keys in force again. Afterwards `hold` is what it was, or, if the
delay was lowered, at least `now + old delay` (`keyWait_step` below draws the consequence for any sequence of
SetConfigs). Nothing was written outside the config's data. -/
theorem setConfig_ok {admin config newAdmin checker feeVault : AccountView} {progId ixPtr : Ptr} {now floor : UInt64}
    {s s' : SvmState} {u : Unit} (hc : ConfigFits config) (kc : CKeyApart checker config)
    (ka : CKeyApart newAdmin config) (ki : IxApart ixPtr config)
    (h : setConfig admin config newAdmin checker feeVault progId ixPtr now floor s = .ok u s') :
    key s (config + 40) = key s progId ∧ s.readU64 (config + 88) = configMagic ∧ s.readU8 (admin + 1) ≠ 0 ∧
    akey s admin = adminKey s config now ∧
    s.readU8 (feeVault + 2) ≠ 0 ∧ s.readU8 (feeVault + 3) = 0 ∧ akey s feeVault ≠ key s progId ∧
    akey s newAdmin ≠ (0, 0, 0, 0) ∧ akey s checker ≠ (0, 0, 0, 0) ∧
    (f32 s' config 140).toNat = (if s.readU64 (ixPtr + 1) < f64 s config 144
      then max (f32 s config 140).toNat (now.toNat + (f64 s config 144).toNat) else (f32 s config 140).toNat) ∧
    (∃ due : UInt64,
      due.toNat = max (now.toNat + max (f64 s config 144).toNat (s.readU64 (ixPtr + 1)).toNat) (f32 s config 140).toNat ∧
      floor ≤ s.readU64 (ixPtr + 1) ∧ now.toNat + floor.toNat ≤ due.toNat ∧
      (∀ τ, τ < due → checkerKey s' config τ = checkerKey s config now ∨
        checkerKey s' config τ = checkerKey s config τ) ∧
      (∀ τ, τ < due → adminKey s' config τ = adminKey s config now ∨
        adminKey s' config τ = adminKey s config τ)) ∧
    (∀ x, x < config + 88 ∨ config + 88 + 296 ≤ x → s'.mem x = s.mem x) := by
  have hw := (setConfig_writes (admin := admin) (newAdmin := newAdmin) (checker := checker) (feeVault := feeVault)
    (progId := progId) (ixPtr := ixPtr) (now := now) (floor := floor) hc).run h
  have hd : (config + 88).toNat + 296 < 2 ^ 64 := by place
  have fc : DelayedFits (config + 88) 40 160 (checker + 8) := by
    obtain ⟨k1, k2⟩ := kc
    refine ⟨hd, by decide, by decide, ?_, by place⟩
    rcases k1 with k | k
    · left; place
    · right; place
  have fa : DelayedFits (config + 88) 8 224 (newAdmin + 8) := by
    obtain ⟨k1, k2⟩ := ka
    refine ⟨hd, by decide, by decide, ?_, by place⟩
    rcases k1 with k | k
    · left; place
    · right; place
  have ki1 := ki.1
  unfold setConfig loadU64 AccountView.dataPtr AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hco, -, hm, hs⟩ := checkConfig_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨has, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨ap, s1, h1, h⟩ := bind_ok h; obtain ⟨hap, hs⟩ := adminAt_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨had, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨fv1, fv2, fv3, hs⟩ := checkFeeVault_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨nz1, nz2, hs⟩ := checkNamed_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨due, s1, h1, h⟩ := bind_ok h; obtain ⟨hdue, hs⟩ := keyDue_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  have F1 := (setDelayed_ok fc h1).2.2.2
  have F2 := (setDelayed_ok fa h2).2.2.2
  obtain ⟨-, hf3, -⟩ := copyKey_ok (by place) h3
  have w3 : ∀ x, x < config + 88 + 72 ∨ config + 88 + 72 + 32 ≤ x → s3.mem x = s2.mem x := fun x hx => hf3 x hx
  obtain ⟨_, s4, h4, h⟩ := bind_ok h
  have F4 := storeTerms_frame hd h4
  obtain ⟨hfl, -⟩ := storeTerms_ok h4
  obtain ⟨hold', F5⟩ := holdKeys_ok hd h
  -- the new delay, read again by the last step, is the one of `s`
  have ix : s3.readU64 (ixPtr + 1) = s.readU64 (ixPtr + 1) :=
    (read64_frame w3 (by bycases ki1) (by place)).trans <|
    (read64_frame2 F2 (by bycases ki1) (by bycases ki1) (by place)).trans
      (read64_frame2 F1 (by bycases ki1) (by bycases ki1) (by place))
  rw [ix] at hfl
  -- the checker's fields are not written after the first `setDelayed`, the admin's not after the second
  have G40 : ∀ x, config + 88 + 40 ≤ x → x < config + 88 + 72 → s'.mem x = s1.mem x := fun x a b => by
    rw [F5 x (by inside a b), F4 x (by inside a b) (by inside a b), w3 x (by inside a b), F2 x (by inside a b) (by inside a b)]
  have G160 : ∀ x, config + 88 + 160 ≤ x → x < config + 88 + 200 → s'.mem x = s1.mem x := fun x a b => by
    rw [F5 x (by inside a b), F4 x (by inside a b) (by inside a b), w3 x (by inside a b), F2 x (by inside a b) (by inside a b)]
  have G8 : ∀ x, config + 88 + 8 ≤ x → x < config + 88 + 40 → s'.mem x = s2.mem x := fun x a b => by
    rw [F5 x (by inside a b), F4 x (by inside a b) (by inside a b), w3 x (by inside a b)]
  have G224 : ∀ x, config + 88 + 224 ≤ x → x < config + 88 + 264 → s'.mem x = s2.mem x := fun x a b => by
    rw [F5 x (by inside a b), F4 x (by inside a b) (by inside a b), w3 x (by inside a b)]
  -- `hold` (140..144) is written by nothing before `holdKeys`
  have r32 : s4.readU32 (config + 88 + 140) = s.readU32 (config + 88 + 140) := readU32_congr fun k hk => by
    have := hc
    rw [F4 _ (by first | (left; addr_omega) | (right; addr_omega)) (by first | (left; addr_omega) | (right; addr_omega)),
      w3 _ (by first | (left; addr_omega) | (right; addr_omega)),
      F2 _ (by first | (left; addr_omega) | (right; addr_omega)) (by first | (left; addr_omega) | (right; addr_omega)),
      F1 _ (by first | (left; addr_omega) | (right; addr_omega)) (by first | (left; addr_omega) | (right; addr_omega))]
  have cfin : ∀ τ, inForce s' (config + 88) 40 160 τ = inForce s1 (config + 88) 40 160 τ := fun τ =>
    inForce_congr τ (read64_in G160 (by place) (by place)) (key_in G160 (by place) (by place))
      (key_in G40 (by place) (by place))
  have afin : ∀ τ, inForce s' (config + 88) 8 224 τ = inForce s2 (config + 88) 8 224 τ := fun τ =>
    inForce_congr τ (read64_in G224 (by place) (by place)) (key_in G224 (by place) (by place))
      (key_in G8 (by place) (by place))
  have a1 : ∀ τ, inForce s1 (config + 88) 8 224 τ = inForce s (config + 88) 8 224 τ := fun τ =>
    inForce_congr τ (read64_frame2 F1 (Or.inr (by place)) (Or.inr (by place)) (by place))
      (key_frame2 F1 (Or.inr (by place)) (Or.inr (by place)) (by place))
      (key_frame2 F1 (Or.inl (by place)) (Or.inl (by place)) (by place))
  have hmax : due.toNat = max (now.toNat + max (f64 s config 144).toNat (s.readU64 (ixPtr + 1)).toNat) (f32 s config 140).toNat := by
    simpa only [f64, f32, ABI.accDataOffset, cDelay, cHold] using hdue
  have hhold : (f32 s' config 140).toNat = (if s.readU64 (ixPtr + 1) < f64 s config 144
      then max (f32 s config 140).toNat (now.toNat + (f64 s config 144).toNat) else (f32 s config 140).toNat) := by
    simp only [f64, f32, ABI.accDataOffset, cDelay, cHold] at hold' ⊢
    rw [hold', r32]
  have hfl' := UInt64.le_iff_toNat_le.mp hfl
  refine ⟨hco, hm, has, had.trans hap, fv1, fv2, fv3, nz1, nz2, hhold, ⟨due, hmax, hfl, by omega, fun τ hτ => ?_, fun τ hτ => ?_⟩, hw.1⟩
  · rw [checkerKey_eq, checkerKey_eq, checkerKey_eq, cfin]
    exact setDelayed_inForce fc h1 τ hτ
  · rw [adminKey_eq, adminKey_eq, adminKey_eq, afin, ← a1 now, ← a1 τ]
    exact setDelayed_inForce fa h2 τ hτ

/-! ## The wait of a key change over any sequence of SetConfigs (the third red team's M2)

`setConfig_ok` gives, of one SetConfig at time `t` from the delay in force `d` and `hold` `h`, with the new delay
`n`: the keys it names are due at `max(t + max(d, n), h)`; afterwards `hold` is `max(h, t + d)` if `n < d`, else `h`
(and `storeTerms` makes `n` the delay in force). `keyDues` is that, step by step; `keyWait_seq` says that over any
sequence of SetConfigs, in one transaction or several, every key change named is due no sooner than `t₀ + d₀`,
`d₀` being the delay in force at `t₀`, the time of the first of them. (Before, `SetConfig(delay = floor)` then
`SetConfig(keys)` from a delay of thirty days made the keys due in two.) -/

/-- The times the keys named by SetConfigs `(time, new delay)` come due, from the delay `d` and the `hold` `h`. -/
def keyDues : List (Nat × Nat) → Nat → Nat → List Nat
  | [], _, _ => []
  | (t, n) :: rest, d, h => max (t + max d n) h :: keyDues rest n (if n < d then max h (t + d) else h)

theorem keyWait_gen (T : Nat) : ∀ (steps : List (Nat × Nat)) (t d h : Nat), T ≤ max (t + d) h →
    (∀ x ∈ steps, t ≤ x.1) → steps.Pairwise (fun a b => a.1 ≤ b.1) → ∀ u ∈ keyDues steps d h, T ≤ u
  | [], _, _, _, _, _, _, u, hu => by simp [keyDues] at hu
  | (t1, n) :: rest, t, d, h, hI, hle, hp, u, hu => by
    simp only [keyDues, List.mem_cons] at hu
    have h1 : t ≤ t1 := hle (t1, n) (by simp)
    rw [List.pairwise_cons] at hp
    rcases hu with rfl | hu
    · omega
    · exact keyWait_gen T rest t1 n _ (by split <;> omega) (fun x hx => hp.1 x hx) hp.2 u hu

/-- No sequence of SetConfigs at times not decreasing, the first at `t₀` or later, brings a key change in force
sooner than `t₀ + d₀`, `d₀` the delay in force at `t₀` (whatever `hold` was). -/
theorem keyWait_seq (steps : List (Nat × Nat)) (t₀ d₀ h : Nat) (hle : ∀ x ∈ steps, t₀ ≤ x.1)
    (hp : steps.Pairwise (fun a b => a.1 ≤ b.1)) : ∀ u ∈ keyDues steps d₀ h, t₀ + d₀ ≤ u :=
  keyWait_gen (t₀ + d₀) steps t₀ d₀ h (by omega) hle hp

/-- InitConfig: the admin and the config account signed; the config is this program's, 296 bytes, and was not
initialized; the mint is Token-2022's, initialized, with no freeze authority (the walk over its extensions,
`mintExts`, succeeded: what that establishes is not stated here); the fee vault account was passed writable, is
not executable and is not this program; the base of the canonical addresses did not sign, the program called is
the System program, and under Agave's signer rule (`AgaveSigners`) the base is the address of the seeds
`["cbs1", config, bump]` with the market's id (the hypotheses are Kit's for its zero-byte allocation, as in
`postLean_pda`). Afterwards the config is initialized; nothing was written outside its data and the 200 bytes of
stack the call used. Its last step is `storeTerms` (`storeTerms_ok`). -/
theorem initConfig_ok {admin config checker feeVault leanMint base sysProg : AccountView} {progId ixPtr : Ptr}
    {floor : UInt64} {s s' : SvmState} {u : Unit} (hc : ConfigFits config)
    (hsp : 200 ≤ s.stackSp.toNat) (hsys : AboveStack s.stackSp sysProg) (hbase : AboveStack s.stackSp base)
    (hks : AboveStack s.stackSp (config + 8)) (hA0 : AllocateZeroSpec s.cpiHandler)
    (h : initConfig admin config checker feeVault leanMint base sysProg progId ixPtr floor s = .ok u s') :
    s.readU8 (admin + 1) ≠ 0 ∧ s.readU8 (config + 1) ≠ 0 ∧ key s (config + 40) = key s progId ∧
    s.readU64 (config + 80) = 296 ∧ s.readU64 (config + 88) = 0 ∧ IsT22 s (leanMint + 40) ∧
    f8 s leanMint 45 = 1 ∧ f32 s leanMint 46 = 0 ∧
    s.readU8 (feeVault + 2) ≠ 0 ∧ s.readU8 (feeVault + 3) = 0 ∧ akey s feeVault ≠ key s progId ∧
    s.readU8 (base + 1) = 0 ∧ key s (sysProg + 8) = (0, 0, 0, 0) ∧
    (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
      ¬ cs (bytesAt s.mem (base + 8) 32) →
      createProgramAddress [tagBytes tagBase, bytesAt s.mem (config + 8) 32, ⟨#[s.readU8 (ixPtr + 41)]⟩] pid =
        some (bytesAt s.mem (base + 8) 32)) ∧
    s'.readU64 (config + 88) = configMagic ∧
    (∀ x, x < config + 88 ∨ config + 88 + 296 ≤ x →
      x.toNat < (s.stackSp - 200).toNat ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold initConfig storeU64 storeU8 loadU8 AccountView.dataLen AccountView.readDataU64 AccountView.readDataU8
    AccountView.readDataU32 AccountView.dataPtr AccountView.ownerPtr AccountView.keyPtr at h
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
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hini, hs⟩ := require_ok h1; rw [hs] at h
  have h := load32_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hfr, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [mintExts_same _ _ _ _ _ rfl _ _ _ h1] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨fv1, fv2, fv3, hs⟩ := checkFeeVault_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  simp only [AccountView.isSigner, bind_apply, rawLoadU8_apply, pure_apply, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hbs, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsk, hs⟩ := checkSystemProg_ok' h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨-, -, fr1, hpd⟩ := systemAllocateSigned_ok hsp hsys hbase hks hA0 hsk h1
  have hw := (WritesIn.run (lo := config + 88) (hi := config + 88 + 296) h (by writes)).1
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  simp only [rawStoreU64, SvmStep.ok.injEq] at h6; obtain ⟨-, rfl⟩ := h6
  have hm := (WritesIn.run (lo := config + 88 + 8) (hi := config + 88 + 296) h (by writes)).1
  refine ⟨has, hcs, hco, by simpa using hl, by simpa using hz, isToken2022_true ht,
    by (show s.readU8 (leanMint + 88 + 45) = 1); rw [UInt64.add_assoc]; simpa [ABI.accDataOffset] using hini,
    by (show s.readU32 (leanMint + 88 + 46) = 0); rw [UInt64.add_assoc]; simpa [ABI.accDataOffset] using hfr,
    fv1, fv2, fv3, by simpa [ABI.accIsSignerOffset] using hbs, hsk, hpd, ?_, fun x x1 x2 => ?_⟩
  · rw [read64_frame hm (Or.inl (by place)) (by place)]
    exact readU64_writeU64_zero _ _ _
  · rw [hw x x1, fr1 x x2]

/-! ## Release and Refund of a SOL bounty -/

/-- An 8-byte word apart from the bounty's data. -/
abbrev OutData (p : Ptr) (bounty : AccountView) : Prop :=
  (p.toNat + 8 ≤ bounty.toNat + 88 ∨ bounty.toNat + 88 + 464 ≤ p.toNat) ∧ p.toNat + 8 < 2 ^ 64

theorem bal_self_frame {s s' : SvmState} {b : AccountView}
    (h : ∀ x, x < b + 88 ∨ b + 88 + 464 ≤ x → s'.mem x = s.mem x) (hb : BountyFits b) : bal s' b = bal s b := by
  unfold bal; simp only [ABI.accLamportsOffset]; exact read64_frame h (Or.inl (by place)) (by place)

theorem bal_data_frame {s s' : SvmState} {b c : AccountView}
    (h : ∀ x, x < b + 88 ∨ b + 88 + 464 ≤ x → s'.mem x = s.mem x) (hc : OutData (c + 72) b) (hb : BountyFits b) :
    bal s' c = bal s c := by
  unfold bal; simp only [ABI.accLamportsOffset]
  obtain ⟨hc1, hc2⟩ := hc
  refine read64_frame h ?_ hc2
  rcases hc1 with hq | hq
  · left; addr_omega
  · right; addr_omega

/-- A word apart from both words a lamport move wrote reads the same after it. -/
theorem word_frame {s s' : SvmState} {p q w : Ptr}
    (h : ∀ x, Outside x p → Outside x q → s'.mem x = s.mem x) (hp : Apart p w) (hq : Apart q w) :
    s'.readU64 w = s.readU64 w := by
  unfold Apart at *
  exact readU64_congr fun k hk => h _ (by unfold Outside; addr_omega) (by unfold Outside; addr_omega)

/-- The bounty's own lamports are apart from each word of its data. -/
theorem self_apart {b : AccountView} (hb : BountyFits b) (o : UInt64) (ho : o.toNat + 8 ≤ 464) :
    Apart (b + 72) (b + 88 + o) := by
  unfold Apart; refine ⟨Or.inl ?_, ?_, ?_⟩ <;> addr_omega

/-- A word outside the bounty's data is apart from each word of it. -/
theorem out_apart {p : Ptr} {b : AccountView} (hp : OutData p b) (hb : BountyFits b) (o : UInt64)
    (ho : o.toNat + 8 ≤ 464) : Apart p (b + 88 + o) := by
  obtain ⟨h1, h2⟩ := hp
  unfold Apart
  rcases h1 with h1 | h1
  · refine ⟨Or.inl ?_, ?_, ?_⟩ <;> addr_omega
  · refine ⟨Or.inr ?_, ?_, ?_⟩ <;> addr_omega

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
`a = lamports − base`: the winner gained `a − ⌊a/20⌋` and the fee vault `⌊a/20⌋`. If no receipt was left the sponsor
gained `base` and the bounty was left with 0; else the bounty keeps exactly `base`, the sponsor gained nothing, and
the bounty is PAID with `contributed` 0 and its count of receipts unchanged. The four balances' total is unchanged,
and no other byte changed but the bounty's data. -/
theorem releaseSol_ok {bounty winner feeVault sponsor : AccountView} {progId : Ptr} {now : UInt64} {s s' : SvmState}
    {u : Unit} (hl : ReleaseLayout bounty winner feeVault sponsor)
    (h : releaseSol bounty winner feeVault sponsor progId now s = .ok u s') :
    key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧ f8 s bounty 8 = stAwarded ∧
    (f64 s bounty 432).toNat + (f64 s bounty 200).toNat ≤ now.toNat ∧
    akey s winner = fkey s bounty 336 ∧ akey s feeVault = fkey s bounty 144 ∧ akey s sponsor = fkey s bounty 48 ∧
    (f64 s bounty 176).toNat ≤ (bal s bounty).toNat ∧
    (bal s' winner).toNat = (bal s winner).toNat + (((bal s bounty).toNat - (f64 s bounty 176).toNat) -
      ((bal s bounty).toNat - (f64 s bounty 176).toNat) / 20) ∧
    (bal s' feeVault).toNat = (bal s feeVault).toNat + ((bal s bounty).toNat - (f64 s bounty 176).toNat) / 20 ∧
    (f64 s bounty 448 = 0 → (bal s' bounty).toNat = 0 ∧
      (bal s' sponsor).toNat = (bal s sponsor).toNat + (f64 s bounty 176).toNat) ∧
    (f64 s bounty 448 ≠ 0 → (bal s' bounty).toNat = (f64 s bounty 176).toNat ∧ bal s' sponsor = bal s sponsor ∧
      f8 s' bounty 8 = stPaid ∧ f64 s' bounty 456 = 0 ∧ f64 s' bounty 448 = f64 s bounty 448) ∧
    (bal s' bounty).toNat + (bal s' winner).toNat + (bal s' feeVault).toNat + (bal s' sponsor).toNat =
      (bal s bounty).toNat + (bal s winner).toNat + (bal s feeVault).toNat + (bal s sponsor).toNat ∧
    (∀ x, Outside x (bounty + 72) → Outside x (winner + 72) → Outside x (feeVault + 72) → Outside x (sponsor + 72) →
      x < bounty + 88 ∨ bounty + 88 + 464 ≤ x → s'.mem x = s.mem x) := by
  obtain ⟨hb, a1, a2, a3, a4, a5, a6, o1, o2, o3⟩ := hl
  unfold releaseSol loadU64 storeU8 storeU64 AccountView.lamports AccountView.dataPtr at h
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
  have h := load64_ok h
  have hr : s3.readU64 (bounty + 88 + 448) = s.readU64 (bounty + 88 + 448) :=
    (word_frame m2e (self_apart hb 448 (by decide)) (out_apart o2 hb 448 (by decide))).trans
      (word_frame m1e (self_apart hb 448 (by decide)) (out_apart o1 hb 448 (by decide)))
  have e1 : (a / 20).toNat = a.toNat / 20 := UInt64.toNat_div a 20
  have e2 : (a - a / 20).toNat = a.toNat - a.toNat / 20 := by
    rw [sub_toNat (by rw [e1]; omega), e1]
  rw [e2] at m1a m1c; rw [e1] at m2a m2c
  have w2 := congrArg UInt64.toNat (bal_frame m2e a1 (Apart.symm' a4))
  have f1 := congrArg UInt64.toNat (bal_frame m1e a2 a4)
  have p1 := bal_frame m1e a3 a5
  have p2 := bal_frame m2e a3 a6
  split at h
  · rename_i hc
    have hc' : s.readU64 (bounty + 88 + 448) = 0 := by rw [← hr]; simpa [ABI.accDataOffset, bReceipts] using hc
    obtain ⟨_, s4, h4, h⟩ := bind_ok h
    obtain ⟨m3a, m3b, m3c, -, m3e, -⟩ := moveLamports_ok a3 h4
    have hz := (WritesIn.run (lo := bounty + 88) (hi := bounty + 88 + 464) h (by writes)).1
    have z0 := congrArg UInt64.toNat (bal_self_frame hz hb)
    have z1 := congrArg UInt64.toNat (bal_data_frame hz o1 hb)
    have z2 := congrArg UInt64.toNat (bal_data_frame hz o2 hb)
    have z3 := congrArg UInt64.toNat (bal_data_frame hz o3 hb)
    have w3 := congrArg UInt64.toNat (bal_frame m3e a1 (Apart.symm' a5))
    have f3 := congrArg UInt64.toNat (bal_frame m3e a2 (Apart.symm' a6))
    have p1 := congrArg UInt64.toNat p1
    have p2 := congrArg UInt64.toNat p2
    refine ⟨ho, hm, hst, hdue, kw, kf, ks, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun hne => absurd hc' hne, ?_, ?_⟩ <;>
      try (simp only [f64, bal, ABI.accLamportsOffset, ABI.accDataOffset, bBase] at *; omega)
    intro x ob ow of os od
    rw [hz x od, m3e x ob os, m2e x ob of, m1e x ob ow]
  · rename_i hc
    have hc' : s.readU64 (bounty + 88 + 448) ≠ 0 := by rw [← hr]; simpa [ABI.accDataOffset, bReceipts] using hc
    have hz := (WritesIn.run (lo := bounty + 88) (hi := bounty + 88 + 464) h (by writes)).1
    obtain ⟨_, s4, h4, h⟩ := bind_ok h
    have e4 := store8_ok h4; have e5 := store64_ok h; subst e4; subst e5
    have z0 := congrArg UInt64.toNat (bal_self_frame hz hb)
    have z1 := congrArg UInt64.toNat (bal_data_frame hz o1 hb)
    have z2 := congrArg UInt64.toNat (bal_data_frame hz o2 hb)
    have z3 := bal_data_frame hz o3 hb
    have z3' := congrArg UInt64.toNat (z3.trans (p2.trans p1))
    refine ⟨ho, hm, hst, hdue, kw, kf, ks, ?_, ?_, ?_, fun he => absurd he hc', fun _ => ⟨?_, z3.trans (p2.trans p1), ?_, ?_, ?_⟩,
      ?_, ?_⟩ <;>
      try (simp only [f64, bal, ABI.accLamportsOffset, ABI.accDataOffset, bBase] at *; omega)
    · exact (mem_writeU64_outside _ (bounty + 88 + 456) (bounty + 88 + 8) 0 (by place) (by place)).trans
        (mem_writeU8_same _ _ _)
    · exact readU64_writeU64_same _ _ _
    · exact (readU64_writeU64_disjoint _ (bounty + 88 + 456) (bounty + 88 + 448) 0 (by place) (by place) (by place)).trans
        ((readU64_writeU8_outside _ (bounty + 88 + 8) (bounty + 88 + 448) _ (by place) (by place)).trans hr)
    · intro x ob ow of os od
      rw [hz x od, m2e x ob of, m1e x ob ow]

/-- A byte of the bounty's data is outside a word that is outside the data, and outside its own lamports. -/
theorem out_byte {p : Ptr} {b : AccountView} (hp : OutData p b) (hb : BountyFits b) (o : UInt64)
    (ho : o.toNat < 464) : Outside (b + 88 + o) p := by
  obtain ⟨h1, h2⟩ := hp
  unfold Outside
  rcases h1 with h1 | h1
  · right; addr_omega
  · left; addr_omega

theorem self_byte {b : AccountView} (hb : BountyFits b) (o : UInt64) (ho : o.toNat < 464) :
    Outside (b + 88 + o) (b + 72) := by
  unfold Outside; right; addr_omega

/-- What `checkRefund` leaves: every byte but the bounty's state is as before. -/
theorem checkRefund_frame {b sponsor : AccountView} {progId : Ptr} {now : UInt64} {kind : UInt8} {s s' : SvmState}
    {u : Unit} (hb : BountyFits b) (h : checkRefund b sponsor progId now kind s = .ok u s') :
    ∀ x, x < b + 88 + 8 ∨ b + 88 + 9 ≤ x → s'.mem x = s.mem x := by
  obtain ⟨-, -, -, -, -, hs1⟩ := checkRefund_ok h
  rcases hs1 with ⟨-, e⟩ | ⟨-, e⟩ <;> subst e
  · intro _ _; rfl
  · intro x hx
    exact mem_writeU8_ne _ _ _ _ (by intro e; subst e; rcases hx with hx | hx <;> revert hx <;> place)

/-- The sponsor's refund of a SOL bounty (a cancel, the refund after expiry, or the close after the last receipt):
the bounty was this program's and initialized, the sponsor account is the recorded one, and the refund was allowed
(`MayRefund`: OPEN and expired, or OPEN with the sponsor's signature, no submission and no receipt, or REFUNDING or
PAID already). If no receipt was left, all its lamports went to the sponsor and it was left with 0. Else it paid the
sponsor exactly `lamports − base − contributed` and keeps `base + contributed`; its counts are unchanged, and it is
REFUNDING if it was OPEN, else in the state it was in. No other byte changed but the bounty's data. -/
theorem refundSol_ok {bounty sponsor : AccountView} {progId : Ptr} {now : UInt64} {s s' : SvmState} {u : Unit}
    (hb : BountyFits bounty) (ha : Apart (bounty + 72) (sponsor + 72)) (ho3 : OutData (sponsor + 72) bounty)
    (h : refundSol bounty sponsor progId now s = .ok u s') :
    key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧
    akey s sponsor = fkey s bounty 48 ∧ MayRefund s bounty sponsor now ∧
    (f64 s bounty 448 = 0 →
      (bal s' bounty).toNat = 0 ∧ (bal s' sponsor).toNat = (bal s sponsor).toNat + (bal s bounty).toNat) ∧
    (f64 s bounty 448 ≠ 0 →
      (f64 s bounty 176).toNat + (f64 s bounty 456).toNat ≤ (bal s bounty).toNat ∧
      (bal s' bounty).toNat = (f64 s bounty 176).toNat + (f64 s bounty 456).toNat ∧
      (bal s' sponsor).toNat = (bal s sponsor).toNat +
        ((bal s bounty).toNat - ((f64 s bounty 176).toNat + (f64 s bounty 456).toNat)) ∧
      f64 s' bounty 448 = f64 s bounty 448 ∧ f64 s' bounty 456 = f64 s bounty 456 ∧
      (f8 s bounty 8 = stOpen → f8 s' bounty 8 = stRefunding) ∧
      (f8 s bounty 8 ≠ stOpen → f8 s' bounty 8 = f8 s bounty 8)) ∧
    (∀ x, Outside x (bounty + 72) → Outside x (sponsor + 72) → x < bounty + 88 ∨ bounty + 88 + 464 ≤ x →
      s'.mem x = s.mem x) := by
  unfold refundSol loadU64 AccountView.lamports AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  have fr := checkRefund_frame hb h1
  obtain ⟨ho, hm, -, hsp, hmay, hs1⟩ := checkRefund_ok h1
  have fr' : ∀ x, x < bounty + 88 ∨ bounty + 88 + 464 ≤ x → s1.mem x = s.mem x := fun x hx =>
    fr x (by rcases hx with hx | hx
             · left; revert hx; place
             · right; revert hx; place)
  have b0 := congrArg UInt64.toNat (bal_self_frame fr' hb)
  have b1 := congrArg UInt64.toNat (bal_data_frame fr' ho3 hb)
  have rr : s1.readU64 (bounty + 88 + 448) = s.readU64 (bounty + 88 + 448) :=
    read64_frame fr (Or.inr (by place)) (by place)
  have rb : s1.readU64 (bounty + 88 + 176) = s.readU64 (bounty + 88 + 176) :=
    read64_frame fr (Or.inr (by place)) (by place)
  have rc : s1.readU64 (bounty + 88 + 456) = s.readU64 (bounty + 88 + 456) :=
    read64_frame fr (Or.inr (by place)) (by place)
  have h := load64_ok h
  have h := load64_ok h
  split at h
  · rename_i hc
    have hc' : s.readU64 (bounty + 88 + 448) = 0 := by rw [← rr]; simpa [ABI.accDataOffset, bReceipts] using hc
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨m1a, -, m1c, -, m1e, -⟩ := moveLamports_ok ha h2
    have hz := (WritesIn.run (lo := bounty + 88) (hi := bounty + 88 + 464) h (by writes)).1
    have z0 := congrArg UInt64.toNat (bal_self_frame hz hb)
    have z1 := congrArg UInt64.toNat (bal_data_frame hz ho3 hb)
    refine ⟨ho, hm, hsp, hmay, fun _ => ⟨?_, ?_⟩, fun hne => absurd hc' hne, ?_⟩
    · simp only [bal, ABI.accLamportsOffset] at *; omega
    · simp only [bal, ABI.accLamportsOffset] at *; omega
    · intro x ob os od; rw [hz x od, m1e x ob os, fr' x od]
  · rename_i hc
    have hc' : s.readU64 (bounty + 88 + 448) ≠ 0 := by rw [← rr]; simpa [ABI.accDataOffset, bReceipts] using hc
    have h := load64_ok h
    have h := load64_ok h
    obtain ⟨keep, s2, h2, h⟩ := bind_ok h; obtain ⟨hk, -, hs⟩ := checkedAdd64_ok h2; rw [hs] at h
    obtain ⟨pay, s2, h2, h⟩ := bind_ok h; obtain ⟨hp, hle, hs⟩ := checkedSub64_ok h2; rw [hs] at h
    obtain ⟨m1a, -, m1c, -, m1e, -⟩ := moveLamports_ok ha h
    have rb' := congrArg UInt64.toNat rb
    have rc' := congrArg UInt64.toNat rc
    have w448 := (word_frame m1e (self_apart hb 448 (by decide)) (out_apart ho3 hb 448 (by decide))).trans rr
    have w456 := (word_frame m1e (self_apart hb 456 (by decide)) (out_apart ho3 hb 456 (by decide))).trans rc
    have st : s'.mem (bounty + 88 + 8) = s1.mem (bounty + 88 + 8) :=
      m1e _ (self_byte hb 8 (by decide)) (out_byte ho3 hb 8 (by decide))
    refine ⟨ho, hm, hsp, hmay, fun he => absurd he hc', fun _ => ⟨?_, ?_, ?_, w448, w456, ?_, ?_⟩, ?_⟩
    · simp only [f64, bal, ABI.accLamportsOffset, ABI.accDataOffset, bBase, bContributed] at *; omega
    · simp only [f64, bal, ABI.accLamportsOffset, ABI.accDataOffset, bBase, bContributed] at *; omega
    · simp only [f64, bal, ABI.accLamportsOffset, ABI.accDataOffset, bBase, bContributed] at *; omega
    · intro hopen
      rcases hs1 with ⟨hn, -⟩ | ⟨-, e⟩
      · exact absurd hopen hn
      · show s'.mem (bounty + 88 + 8) = _
        rw [st, e]; exact mem_writeU8_same _ _ _
    · intro hn
      rcases hs1 with ⟨-, e⟩ | ⟨ho', -⟩
      · show s'.mem (bounty + 88 + 8) = s.mem (bounty + 88 + 8)
        rw [st, e]
      · exact absurd ho' hn
    · intro x ob os od; rw [m1e x ob os, fr' x od]

/-! ## Receipts: settling one, and the refund of a SOL bounty's -/

/-- An 8-byte word apart from the receipt's data. -/
abbrev OutRec (p : Ptr) (receipt : AccountView) : Prop :=
  (p.toNat + 8 ≤ receipt.toNat + 88 ∨ receipt.toNat + 88 + 80 ≤ p.toNat) ∧ p.toNat + 8 < 2 ^ 64

/-- The bounty's data and the receipt's data do not overlap. -/
abbrev DataApart (bounty receipt : AccountView) : Prop :=
  bounty.toNat + 88 + 464 ≤ receipt.toNat + 88 ∨ receipt.toNat + 88 + 80 ≤ bounty.toNat + 88

/-- Nothing changed from `s` to `s'` but the two words at `p` and `q` and the two ranges. -/
def Frame4 (s s' : SvmState) (p q lo1 hi1 lo2 hi2 : UInt64) : Prop :=
  ∀ x, Outside x p → Outside x q → (x < lo1 ∨ hi1 ≤ x) → (x < lo2 ∨ hi2 ≤ x) → s'.mem x = s.mem x

theorem Frame4.word {s s' : SvmState} {p q lo1 hi1 lo2 hi2 w : UInt64} (F : Frame4 s s' p q lo1 hi1 lo2 hi2)
    (h1 : Apart p w) (h2 : Apart q w) (h3 : w.toNat + 8 ≤ lo1.toNat ∨ hi1.toNat ≤ w.toNat)
    (h4 : w.toNat + 8 ≤ lo2.toNat ∨ hi2.toNat ≤ w.toNat) (nw : w.toNat + 8 < 2 ^ 64) :
    s'.readU64 w = s.readU64 w := by
  unfold Apart at *
  exact readU64_congr fun k hk => F _ (by unfold Outside; addr_omega) (by unfold Outside; addr_omega)
    (by rcases h3 with h3 | h3 <;> addr_omega) (by rcases h4 with h4 | h4 <;> addr_omega)

theorem outRec_cases {p : Ptr} {r : AccountView} (hr : ReceiptFits r) (h : OutRec p r) :
    p.toNat + 8 ≤ (r + 88).toNat ∨ (r + 88 + 80).toNat ≤ p.toNat := by
  obtain ⟨c1, -⟩ := h
  rcases c1 with c | c
  · left; addr_omega
  · right; addr_omega

/-- Where the loader put the accounts of a RefundContribution (it holds of every input the runtime makes of
distinct accounts; `settle_layout_example`): the bounty's and the receipt's data below the end of memory and not
overlapping, the receipt's and the contributor's lamports apart from each other and from both. -/
def SettleLayout (bounty receipt contributor : AccountView) : Prop :=
  BountyFits bounty ∧ ReceiptFits receipt ∧ DataApart bounty receipt ∧ Apart (receipt + 72) (contributor + 72) ∧
  OutData (receipt + 72) bounty ∧ OutData (contributor + 72) bounty ∧ OutRec (contributor + 72) receipt

/-- What the end of `settle` does from the state `t` it starts in: the bounty counts one receipt less; the
receipt's lamports all went to the contributor; `contributed` is as it was; and nothing else changed but those two
balances, the bounty's two last words and the receipt's data. -/
def Settled (t s' : SvmState) (bounty receipt contributor : AccountView) : Prop :=
  (f64 s' bounty 448).toNat + 1 = (f64 t bounty 448).toNat ∧ (bal s' receipt).toNat = 0 ∧
  (bal s' contributor).toNat = (bal t contributor).toNat + (bal t receipt).toNat ∧
  Frame4 t s' (receipt + 72) (contributor + 72) (bounty + 88 + 448) (bounty + 88 + 464) (receipt + 88)
    (receipt + 88 + 80)

/-- The end of `settle`, as its source has it: one receipt less, the receipt's lamports to the contributor, the
receipt emptied. -/
def settleTail (bounty receipt contributor : AccountView) (owed : UInt64) : SolanaM UInt64 := do
  let n ← rawLoadU64 (bounty + 88 + 448)
  let n' ← checkedSub64 n 1 Err.insufficientFunds
  rawStoreU64 (bounty + 88 + 448) n'
  let l ← rawLoadU64 (receipt + 72)
  moveLamports receipt contributor l
  CPI.zeroWords (receipt + 88) 0 10
  pure owed

theorem settleTail_ok {bounty receipt contributor : AccountView} {owed r : UInt64} {t s' : SvmState}
    (hl : SettleLayout bounty receipt contributor) (h : settleTail bounty receipt contributor owed t = .ok r s') :
    r = owed ∧ Settled t s' bounty receipt contributor ∧ f64 s' bounty 456 = f64 t bounty 456 := by
  obtain ⟨hb, hr, da, la, o1, o2, q2⟩ := hl
  unfold settleTail at h
  have h := load64_ok h
  obtain ⟨n', t1, h1, h⟩ := bind_ok h; obtain ⟨hn, hge, hs⟩ := checkedSub64_ok h1; rw [hs] at h
  obtain ⟨_, t2, h2, h⟩ := bind_ok h; have e2 := store64_ok h2; subst e2
  have h := load64_ok h
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  obtain ⟨m1a, -, m1c, -, m1e, -⟩ := moveLamports_ok la h3
  obtain ⟨_, t4, h4, h⟩ := bind_ok h
  have hz := (WritesIn.run (lo := receipt + 88) (hi := receipt + 88 + 80) h4 (by writes)).1
  obtain ⟨rfl, rfl⟩ := pure_ok h
  have ap1 := out_apart o1 hb 448 (by decide)
  have ap2 := out_apart o2 hb 448 (by decide)
  -- the balances before the move are those of `t`
  have b1 : bal (t.writeU64 (bounty + 88 + 448) n') receipt = bal t receipt :=
    readU64_writeU64_disjoint _ _ _ _ ap1.1.symm ap1.2.2 ap1.2.1
  have b2 : bal (t.writeU64 (bounty + 88 + 448) n') contributor = bal t contributor :=
    readU64_writeU64_disjoint _ _ _ _ ap2.1.symm ap2.2.2 ap2.2.1
  -- and after it the emptying of the receipt's data leaves them
  have z1 : bal s' receipt = bal t3 receipt := by
    unfold bal; simp only [ABI.accLamportsOffset]; exact read64_frame hz (Or.inl (by place)) (by place)
  have z2 : bal s' contributor = bal t3 contributor := by
    unfold bal; simp only [ABI.accLamportsOffset]
    obtain ⟨c1, c2⟩ := q2
    refine read64_frame hz ?_ c2
    rcases c1 with c | c
    · left; addr_omega
    · right; addr_omega
  have F : Frame4 t s' (receipt + 72) (contributor + 72) (bounty + 88 + 448) (bounty + 88 + 464) (receipt + 88)
      (receipt + 88 + 80) := by
    intro x x1 x2 x3 x4
    rw [hz x x4, m1e x x1 x2]
    refine mem_writeU64_outside _ _ _ _ (by place) ?_
    rcases x3 with x3 | x3
    · left; exact x3
    · right; revert x3; place
  have w448 : s'.readU64 (bounty + 88 + 448) = n' := by
    have e1 : s'.readU64 (bounty + 88 + 448) = t3.readU64 (bounty + 88 + 448) :=
      read64_frame hz (by rcases da with da | da
                          · left; place
                          · right; place) (by place)
    rw [e1, word_frame m1e ap1 ap2]; exact readU64_writeU64_same _ _ _
  have w456 : s'.readU64 (bounty + 88 + 456) = t.readU64 (bounty + 88 + 456) := by
    have e1 : s'.readU64 (bounty + 88 + 456) = t3.readU64 (bounty + 88 + 456) :=
      read64_frame hz (by rcases da with da | da
                          · left; place
                          · right; place) (by place)
    rw [e1, word_frame m1e (out_apart o1 hb 456 (by decide)) (out_apart o2 hb 456 (by decide))]
    exact readU64_writeU64_disjoint _ _ _ _ (by place) (by place) (by place)
  have b1' := congrArg UInt64.toNat b1
  have b2' := congrArg UInt64.toNat b2
  have z1' := congrArg UInt64.toNat z1
  have z2' := congrArg UInt64.toNat z2
  have w448' := congrArg UInt64.toNat w448
  refine ⟨rfl, ⟨?_, ?_, ?_, F⟩, w456⟩
  · simp only [f64, UInt64.reduceToNat] at *; omega
  · simp only [bal, ABI.accLamportsOffset] at *; omega
  · simp only [bal, ABI.accLamportsOffset] at *; omega

/-- The middle of `settle` on a bounty that owes the receipt its amount: the amount is taken from `contributed`,
then the end. -/
def settleMid (bounty receipt contributor : AccountView) : SolanaM UInt64 := do
  let x ← rawLoadU64 (receipt + 88 + 72)
  let c ← rawLoadU64 (bounty + 88 + 456)
  let c' ← checkedSub64 c x Err.insufficientFunds
  rawStoreU64 (bounty + 88 + 456) c'
  settleTail bounty receipt contributor x

theorem settleMid_ok {bounty receipt contributor : AccountView} {r : UInt64} {t s' : SvmState}
    (hl : SettleLayout bounty receipt contributor) (h : settleMid bounty receipt contributor t = .ok r s') :
    r = f64 t receipt 72 ∧ (f64 s' bounty 456).toNat + r.toNat = (f64 t bounty 456).toNat ∧
    Settled t s' bounty receipt contributor := by
  have hl' := hl
  obtain ⟨hb, hr, da, la, o1, o2, q2⟩ := hl
  unfold settleMid at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨c', t1, h1, h⟩ := bind_ok h; obtain ⟨hc, hge, hs⟩ := checkedSub64_ok h1; rw [hs] at h
  obtain ⟨_, t2, h2, h⟩ := bind_ok h; have e2 := store64_ok h2; subst e2
  obtain ⟨rfl, ⟨s1, s2, s3, F⟩, w456⟩ := settleTail_ok hl' h
  have ap1 := out_apart o1 hb 456 (by decide)
  have ap2 := out_apart o2 hb 456 (by decide)
  have b1 : bal (t.writeU64 (bounty + 88 + 456) c') receipt = bal t receipt :=
    readU64_writeU64_disjoint _ _ _ _ ap1.1.symm ap1.2.2 ap1.2.1
  have b2 : bal (t.writeU64 (bounty + 88 + 456) c') contributor = bal t contributor :=
    readU64_writeU64_disjoint _ _ _ _ ap2.1.symm ap2.2.2 ap2.2.1
  have w448 : (t.writeU64 (bounty + 88 + 456) c').readU64 (bounty + 88 + 448) = t.readU64 (bounty + 88 + 448) :=
    readU64_writeU64_disjoint _ _ _ _ (by place) (by place) (by place)
  have w456' : s'.readU64 (bounty + 88 + 456) = c' := by
    have := w456; simp only [f64] at this; rw [this]; exact readU64_writeU64_same _ _ _
  have b1' := congrArg UInt64.toNat b1
  have b2' := congrArg UInt64.toNat b2
  have w448' := congrArg UInt64.toNat w448
  have w456'' := congrArg UInt64.toNat w456'
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [f64] at *; omega
  · simp only [f64] at *; omega
  · simp only [bal, ABI.accLamportsOffset] at *; omega
  · simp only [bal, ABI.accLamportsOffset] at *; omega
  · intro x x1 x2 x3 x4
    rw [F x x1 x2 x3 x4]
    refine mem_writeU64_outside _ _ _ _ (by place) ?_
    rcases x3 with x3 | x3
    · left; revert x3; place
    · right; revert x3; place

/-- What a successful `settle` established and did, from `s` to `s'`, answering `owed`: the bounty and the receipt
are this program's and initialized, the receipt is this bounty's, and the account paid is the receipt's recorded
contributor. Either the bounty was PAID, nothing is owed and `contributed` is unchanged; or it was REFUNDING, or
OPEN with `now ≥ expiry + grace`, what is owed is the receipt's amount, and `contributed` fell by exactly that.
The bounty counts one receipt less; the receipt's own lamports all went to the contributor; nothing else changed
but those two balances, the bounty's count and `contributed`, and the receipt's data. -/
def SettleFacts (s s' : SvmState) (owed : UInt64) (bounty receipt contributor : AccountView) (progId : Ptr)
    (now : UInt64) : Prop :=
  key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧
  key s (receipt + 40) = key s progId ∧ s.readU64 (receipt + 88) = receiptMagic ∧
  fkey s receipt 8 = akey s bounty ∧ akey s contributor = fkey s receipt 40 ∧
  ((f8 s bounty 8 = stPaid ∧ owed = 0 ∧ f64 s' bounty 456 = f64 s bounty 456) ∨
   ((f8 s bounty 8 = stRefunding ∨
       (f8 s bounty 8 = stOpen ∧ (f64 s bounty 184).toNat + (f64 s bounty 192).toNat ≤ now.toNat)) ∧
     owed = f64 s receipt 72 ∧ (f64 s' bounty 456).toNat + owed.toNat = (f64 s bounty 456).toNat)) ∧
  Settled s s' bounty receipt contributor

theorem settle_ok {bounty receipt contributor : AccountView} {progId : Ptr} {now owed : UInt64} {s s' : SvmState}
    (hl : SettleLayout bounty receipt contributor)
    (h : settle bounty receipt contributor progId now s = .ok owed s') :
    SettleFacts s s' owed bounty receipt contributor progId now := by
  unfold settle loadU8 loadU64 storeU64 AccountView.lamports AccountView.dataPtr AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, ho, -, hm, hs⟩ := checkBounty_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hro, -, hs⟩ := checkReceipt_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hmg, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨b, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hbk, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hck, hs⟩ := requireKey_ok h1; rw [hs] at h
  have h := load8_ok h
  dsimp only at h
  refine ⟨ho, hm, hro, by simpa using hmg, by simpa using hbk, hck, ?_⟩
  split at h
  · rename_i hnp
    split at h
    · rename_i hop
      have h := load64_ok h
      have h := load64_ok h
      obtain ⟨last, s1, h1, h⟩ := bind_ok h; obtain ⟨hlast, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
      obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hge, hs⟩ := require_ok h1; rw [hs] at h
      have h : settleMid bounty receipt contributor s = .ok owed s' := h
      obtain ⟨e, c, S⟩ := settleMid_ok hl h
      have := UInt64.le_iff_toNat_le.mp (by simpa using hge : last ≤ now)
      exact ⟨Or.inr ⟨Or.inr ⟨by simpa using hop, hlast ▸ this⟩, e, c⟩, S⟩
    · obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hrf, hs⟩ := require_ok h1; rw [hs] at h
      have h : settleMid bounty receipt contributor s = .ok owed s' := h
      obtain ⟨e, c, S⟩ := settleMid_ok hl h
      exact ⟨Or.inr ⟨Or.inl (by simpa using hrf), e, c⟩, S⟩
  · rename_i hp
    have h : settleTail bounty receipt contributor 0 s = .ok owed s' := h
    obtain ⟨e, S, w⟩ := settleTail_ok hl h
    exact ⟨Or.inl ⟨by simpa using hp, e, w⟩, S⟩

/-- Where the loader put the accounts of a SOL RefundContribution: `SettleLayout`, and the bounty's lamports apart
from the receipt's and the contributor's and outside the receipt's data. -/
def RefundContributionLayout (bounty receipt contributor : AccountView) : Prop :=
  SettleLayout bounty receipt contributor ∧ Apart (bounty + 72) (contributor + 72) ∧
  Apart (receipt + 72) (bounty + 72) ∧ OutRec (bounty + 72) receipt

/-- RefundContribution with three accounts: the receipt was settled (`SettleFacts`, from `s` to a state `s1`), and
then the bounty paid the contributor exactly what was owed, and nothing else: its lamports fell by `owed` (by
nothing on a PAID bounty), the contributor has what it had plus the receipt's lamports plus `owed`, the receipt is
left with 0, and from `s1` on no byte changed but those two balances. When something is owed the bounty is a SOL
bounty (kind 0). -/
theorem refundContributionSol_ok {bounty receipt contributor : AccountView} {progId : Ptr} {now : UInt64}
    {s s' : SvmState} {u : Unit} (hl : RefundContributionLayout bounty receipt contributor)
    (h : refundContributionSol bounty receipt contributor progId now s = .ok u s') :
    ∃ owed s1, SettleFacts s s1 owed bounty receipt contributor progId now ∧
      (owed ≠ 0 → f8 s bounty 9 = 0) ∧
      (bal s' bounty).toNat + owed.toNat = (bal s bounty).toNat ∧
      (bal s' contributor).toNat = (bal s contributor).toNat + (bal s receipt).toNat + owed.toNat ∧
      (bal s' receipt).toNat = 0 ∧
      (∀ x, Outside x (bounty + 72) → Outside x (contributor + 72) → s'.mem x = s1.mem x) := by
  obtain ⟨hl, ab, ar, q3⟩ := hl
  have hl' := hl
  obtain ⟨hb, hr, da, la, o1, o2, q2⟩ := hl'
  unfold refundContributionSol loadU8 AccountView.dataPtr at h
  obtain ⟨owed, s1, h1, h⟩ := bind_ok h
  have S := settle_ok hl h1
  obtain ⟨-, -, -, -, -, -, -, s448, sr, sc, F⟩ := S
  -- the bounty's lamports and its kind are untouched by the settling
  have bb : bal s1 bounty = bal s bounty :=
    F.word ar (Apart.symm' ab) (Or.inl (by place)) (outRec_cases hr q3) q3.2
  have bb' := congrArg UInt64.toNat bb
  refine ⟨owed, s1, settle_ok hl h1, ?_⟩
  split at h
  · rename_i hpos
    have h := load8_ok h
    obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨hk, hs⟩ := require_ok h2; rw [hs] at h
    obtain ⟨m1a, m1b, m1c, -, m1e, -⟩ := moveLamports_ok ab h
    have rr := congrArg UInt64.toNat (bal_frame m1e (Apart.symm' ar) (Apart.symm' la))
    have hk' : s1.mem (bounty + 88 + 9) = s.mem (bounty + 88 + 9) :=
      F _ (out_byte o1 hb 9 (by decide)) (out_byte o2 hb 9 (by decide)) (Or.inl (by place))
        (by rcases da with da | da
            · left; place
            · right; place)
    refine ⟨fun _ => ?_, ?_, ?_, ?_, m1e⟩
    · have hk2 : s1.readU8 (bounty + 88 + 9) = 0 := by simpa [ABI.accDataOffset, bKind] using hk
      exact hk'.symm.trans hk2
    · omega
    · omega
    · omega
  · rename_i hz
    obtain ⟨-, rfl⟩ := pure_ok h
    have h0 : owed.toNat = 0 := by
      have : ¬ (0 : UInt64) < owed := hz
      rw [UInt64.lt_iff_toNat_lt] at this; simpa using this
    refine ⟨fun hne => absurd (UInt64.toNat_inj.mp h0) hne, ?_, ?_, sr, fun _ _ _ => rfl⟩
    · omega
    · omega

/-! ## Contribute (its common part) -/

/-- Another account's key `[acc + 8, acc + 40)` apart from the receipt's data, below the end of memory. -/
abbrev RKeyApart (acc receipt : AccountView) : Prop :=
  (acc.toNat + 40 ≤ receipt.toNat + 88 ∨ receipt.toNat + 88 + 80 ≤ acc.toNat + 8) ∧ acc.toNat + 40 < 2 ^ 64

/-- The end of `contribute`, as its source has it: the amount added to the receipt's amount and to the bounty's
`contributed`, each without overflow. -/
def contribTail (bounty receipt : AccountView) (amount : UInt64) : SolanaM Unit := do
  let a ← rawLoadU64 (receipt + 88 + 72)
  let a' ← checkedAdd64 a amount
  rawStoreU64 (receipt + 88 + 72) a'
  let c ← rawLoadU64 (bounty + 88 + 456)
  let c' ← checkedAdd64 c amount
  rawStoreU64 (bounty + 88 + 456) c'

theorem contribTail_ok {bounty receipt : AccountView} {amount : UInt64} {t s' : SvmState} {u : Unit}
    (hb : BountyFits bounty) (hr : ReceiptFits receipt) (da : DataApart bounty receipt)
    (h : contribTail bounty receipt amount t = .ok u s') :
    (f64 s' receipt 72).toNat = (f64 t receipt 72).toNat + amount.toNat ∧
    (f64 s' bounty 456).toNat = (f64 t bounty 456).toNat + amount.toNat ∧
    (∀ x, x < receipt + 88 + 72 ∨ receipt + 88 + 80 ≤ x → x < bounty + 88 + 456 ∨ bounty + 88 + 464 ≤ x →
      s'.mem x = t.mem x) := by
  unfold contribTail at h
  have h := load64_ok h
  obtain ⟨a', t1, h1, h⟩ := bind_ok h; obtain ⟨ha, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  obtain ⟨_, t2, h2, h⟩ := bind_ok h; have e2 := store64_ok h2; subst e2
  have h := load64_ok h
  obtain ⟨c', t1, h1, h⟩ := bind_ok h; obtain ⟨hc, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  have e3 := store64_ok h; subst e3
  have dj : receipt + 88 + 72 + 8 ≤ bounty + 88 + 456 ∨ bounty + 88 + 456 + 8 ≤ receipt + 88 + 72 := by
    bycases da
  have r1 : (t.writeU64 (receipt + 88 + 72) a').readU64 (bounty + 88 + 456) = t.readU64 (bounty + 88 + 456) :=
    readU64_writeU64_disjoint _ _ _ _ dj (by place) (by place)
  have r2 : ((t.writeU64 (receipt + 88 + 72) a').writeU64 (bounty + 88 + 456) c').readU64 (receipt + 88 + 72) = a' :=
    (readU64_writeU64_disjoint _ _ _ _ dj.symm (by place) (by place)).trans (readU64_writeU64_same _ _ _)
  have r3 : ((t.writeU64 (receipt + 88 + 72) a').writeU64 (bounty + 88 + 456) c').readU64 (bounty + 88 + 456) = c' :=
    readU64_writeU64_same _ _ _
  have r1' := congrArg UInt64.toNat r1
  refine ⟨?_, ?_, fun x x1 x2 => ?_⟩
  · show (SvmState.readU64 _ (receipt + 88 + 72)).toNat = _
    rw [r2, ha]
  · show (SvmState.readU64 _ (bounty + 88 + 456)).toNat = _
    rw [r3, hc, r1']
  · rw [mem_writeU64_outside _ _ _ _ (by place) (by side x2), mem_writeU64_outside _ _ _ _ (by place) (by side x1)]

/-- Where the loader put the accounts of a Contribute: the bounty's and the receipt's data below the end of memory
and not overlapping, and the bounty's and the contributor's keys outside both. -/
def ContributeLayout (contributor bounty receipt : AccountView) : Prop :=
  BountyFits bounty ∧ ReceiptFits receipt ∧ DataApart bounty receipt ∧ RKeyApart bounty receipt ∧
  RKeyApart contributor receipt ∧ KeyApart contributor bounty

/-- Contribute (its common part; the caller then moves `amount` into the escrow): the contributor signed; the
bounty is this program's, initialized, OPEN, of the kind `kind`, under this config, and not expired
(`now < expiry`); `amount` is not 0 and at least the config's minimum for the kind; the receipt is this program's
and holds lamports. Either the receipt was new (magic 0): then the bounty counts one receipt more and the
receipt's amount is `amount`; or it was a receipt of this bounty and this contributor: then the count is unchanged
and its amount rose by `amount`. `contributed` rose by `amount`. Afterwards the receipt is initialized, this
bounty's and this contributor's. Nothing was written outside the bounty's two last words and the receipt's data
(so no lamports moved). -/
theorem contribute_ok {contributor bounty receipt config : AccountView} {progId : Ptr} {now amount : UInt64}
    {kind : UInt8} {s s' : SvmState} {u : Unit} (hl : ContributeLayout contributor bounty receipt)
    (h : contribute contributor bounty receipt config progId now amount kind s = .ok u s') :
    s.readU8 (contributor + 1) ≠ 0 ∧ key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧
    key s (config + 40) = key s progId ∧ akey s config = fkey s bounty 16 ∧ f8 s bounty 8 = stOpen ∧
    f8 s bounty 9 = kind ∧ now < f64 s bounty 184 ∧ 0 < amount ∧
    s.readU64 (config + 88 + (if (kind == 0) = true then cMinSol else cMinLean)) ≤ amount ∧
    key s (receipt + 40) = key s progId ∧ 0 < bal s receipt ∧
    ((s.readU64 (receipt + 88) = 0 ∧ (f64 s' bounty 448).toNat = (f64 s bounty 448).toNat + 1 ∧
        (f64 s' receipt 72).toNat = amount.toNat) ∨
      (s.readU64 (receipt + 88) = receiptMagic ∧ fkey s receipt 8 = akey s bounty ∧
        fkey s receipt 40 = akey s contributor ∧ f64 s' bounty 448 = f64 s bounty 448 ∧
        (f64 s' receipt 72).toNat = (f64 s receipt 72).toNat + amount.toNat)) ∧
    (f64 s' bounty 456).toNat = (f64 s bounty 456).toNat + amount.toNat ∧
    s'.readU64 (receipt + 88) = receiptMagic ∧ fkey s' receipt 8 = akey s bounty ∧
    fkey s' receipt 40 = akey s contributor ∧
    (∀ x, x < bounty + 88 + 448 ∨ bounty + 88 + 464 ≤ x → x < receipt + 88 ∨ receipt + 88 + 80 ≤ x →
      s'.mem x = s.mem x) := by
  obtain ⟨hb, hr, da, kb, kc, kcb⟩ := hl
  unfold contribute loadU8 loadU64 storeU64 AccountView.lamports AccountView.dataPtr AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsg, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, ho, -, hm, hs⟩ := checkBounty_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hco, -, -, hs⟩ := checkConfig_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hcf, hs⟩ := requireKey_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hst, hs⟩ := require_ok h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hk, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hex, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hmin, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hro, -, hs⟩ := checkReceipt_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hlam, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmin
  have kb' := kb.1
  have kc' := kc.1
  have kcb' := kcb.1
  refine ⟨hsg, ho, hm, hco, hcf, by simpa using hst, by simpa using hk, by simpa using hex, hmin.1, hmin.2, hro,
    by simpa [bal] using hlam, ?_⟩
  split at h
  · -- a new receipt
    rename_i hz
    have hz' : s.readU64 (receipt + 88) = 0 := by simpa [ABI.accDataOffset] using hz
    have h := load64_ok h
    obtain ⟨n1, t0, h1, h⟩ := bind_ok h; obtain ⟨hn, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
    obtain ⟨_, t1, h1, h⟩ := bind_ok h; have e1 := store64_ok h1; subst e1
    obtain ⟨_, t2, h2, h⟩ := bind_ok h; have e2 := store64_ok h2; subst e2
    obtain ⟨_, t3, h3, h⟩ := bind_ok h
    obtain ⟨hk3, hf3, -⟩ := copyKey_ok (by place) h3
    obtain ⟨_, t4, h4, h⟩ := bind_ok h
    obtain ⟨hk4, hf4, -⟩ := copyKey_ok (by place) h4
    obtain ⟨_, t5, h5, h⟩ := bind_ok h; have e5 := store64_ok h5; subst e5
    have h : contribTail bounty receipt amount _ = .ok u s' := h
    obtain ⟨ta, tc, tf⟩ := contribTail_ok hb hr da h
    -- the four writes into the receipt, one by one
    have w5 : ∀ x, x < receipt + 88 + 72 ∨ receipt + 88 + 72 + 8 ≤ x →
        (t4.writeU64 (receipt + 88 + 72) 0).mem x = t4.mem x :=
      fun x hx => mem_writeU64_outside _ _ _ _ (by place) hx
    have w4 : ∀ x, x < receipt + 88 + 40 ∨ receipt + 88 + 40 + 32 ≤ x → t4.mem x = t3.mem x := fun x hx => hf4 x hx
    have w3 : ∀ x, x < receipt + 88 + 8 ∨ receipt + 88 + 8 + 32 ≤ x → t3.mem x = _ := fun x hx => hf3 x hx
    have w2 : ∀ x, x < receipt + 88 + 0 ∨ receipt + 88 + 0 + 8 ≤ x →
        ((s.writeU64 (bounty + 88 + 448) n1).writeU64 (receipt + 88 + 0) receiptMagic).mem x =
          (s.writeU64 (bounty + 88 + 448) n1).mem x :=
      fun x hx => mem_writeU64_outside _ _ _ _ (by place) hx
    have w1 : ∀ x, x < bounty + 88 + 448 ∨ bounty + 88 + 448 + 8 ≤ x →
        (s.writeU64 (bounty + 88 + 448) n1).mem x = s.mem x :=
      fun x hx => mem_writeU64_outside _ _ _ _ (by place) hx
    -- together: outside the receipt's data nothing changed after the count was written
    have G : ∀ x, x < receipt + 88 ∨ receipt + 88 + 80 ≤ x →
        (t4.writeU64 (receipt + 88 + 72) 0).mem x = (s.writeU64 (bounty + 88 + 448) n1).mem x := by
      intro x hx
      rw [w5 x (by side hx), w4 x (by side hx), w3 x (by side hx), w2 x (by side hx)]
    have c448 : s'.readU64 (bounty + 88 + 448) = n1 :=
      (read64_frame2 tf (by bycases da) (Or.inl (by place)) (by place)).trans <|
      (read64_frame G (by bycases da) (by place)).trans (readU64_writeU64_same _ _ _)
    have c456 : (t4.writeU64 (receipt + 88 + 72) 0).readU64 (bounty + 88 + 456) = s.readU64 (bounty + 88 + 456) :=
      (read64_frame G (by bycases da) (by place)).trans
        (readU64_writeU64_disjoint _ _ _ _ (Or.inl (by place)) (by place) (by place))
    have a72 : (t4.writeU64 (receipt + 88 + 72) 0).readU64 (receipt + 88 + 72) = 0 := readU64_writeU64_same _ _ _
    have m0 : s'.readU64 (receipt + 88) = receiptMagic :=
      (read64_frame2 tf (Or.inl (by place)) (by bycases da) (by place)).trans <|
      (read64_frame w5 (Or.inl (by place)) (by place)).trans <|
      (read64_frame w4 (Or.inl (by place)) (by place)).trans <|
      (read64_frame w3 (Or.inl (by place)) (by place)).trans <| readU64_writeU64_zero _ _ _
    have k8 : key s' (receipt + 88 + 8) = key s (bounty + 8) :=
      (key_frame2 tf (Or.inl (by place)) (by bycases da) (by place)).trans <|
      (key_frame w5 (Or.inl (by place)) (by place)).trans <|
      (key_frame w4 (Or.inl (by place)) (by place)).trans <| hk3.trans <|
      (key_frame w2 (by bycases kb') (by place)).trans (key_frame w1 (Or.inl (by place)) (by place))
    have k40 : key s' (receipt + 88 + 40) = key s (contributor + 8) :=
      (key_frame2 tf (Or.inl (by place)) (by bycases da) (by place)).trans <|
      (key_frame w5 (Or.inl (by place)) (by place)).trans <| hk4.trans <|
      (key_frame w3 (by bycases kc') (by place)).trans <|
      (key_frame w2 (by bycases kc') (by place)).trans (key_frame w1 (by bycases kcb') (by place))
    have c448' := congrArg UInt64.toNat c448
    have c456' := congrArg UInt64.toNat c456
    have a72' := congrArg UInt64.toNat a72
    refine ⟨Or.inl ⟨hz', ?_, ?_⟩, ?_, m0, k8, k40, fun x x1 x2 => ?_⟩
    · simp only [f64, UInt64.reduceToNat, ABI.accDataOffset, rAmount, bReceipts, bContributed] at *; omega
    · simp only [f64, UInt64.reduceToNat, ABI.accDataOffset, rAmount, bReceipts, bContributed] at *; omega
    · simp only [f64, UInt64.reduceToNat, ABI.accDataOffset, rAmount, bReceipts, bContributed] at *; omega
    · rw [tf x (by side x2) (by side x1), G x x2, w1 x (by side x1)]
  · -- a receipt of this bounty and this contributor
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hmg, hs⟩ := require_ok h1; rw [hs] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hbk, hs⟩ := require_ok h1; rw [hs] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hck, hs⟩ := require_ok h1; rw [hs] at h
    have h : contribTail bounty receipt amount s = .ok u s' := h
    obtain ⟨ta, tc, tf⟩ := contribTail_ok hb hr da h
    have hmg' : s.readU64 (receipt + 88) = receiptMagic := by simpa [ABI.accDataOffset] using hmg
    have hbk' : key s (receipt + 88 + 8) = key s (bounty + 8) := by simpa using hbk
    have hck' : key s (receipt + 88 + 40) = key s (contributor + 8) := by simpa using hck
    have c448 : s'.readU64 (bounty + 88 + 448) = s.readU64 (bounty + 88 + 448) :=
      read64_frame2 tf (by bycases da) (Or.inl (by place)) (by place)
    have m0 : s'.readU64 (receipt + 88) = receiptMagic :=
      (read64_frame2 tf (Or.inl (by place)) (by bycases da) (by place)).trans hmg'
    have k8 : key s' (receipt + 88 + 8) = key s (bounty + 8) :=
      (key_frame2 tf (Or.inl (by place)) (by bycases da) (by place)).trans hbk'
    have k40 : key s' (receipt + 88 + 40) = key s (contributor + 8) :=
      (key_frame2 tf (Or.inl (by place)) (by bycases da) (by place)).trans hck'
    exact ⟨Or.inr ⟨hmg', hbk', hck', c448, ta⟩, tc, m0, k8, k40, fun x x1 x2 => tf x (by side x2) (by side x1)⟩

/-- The fee: of an escrow `a`, the fee vault gets `⌊a/20⌋` (5%, rounded down) and the winner the rest, so that nothing
is created or lost and the fee is at most 5%. -/
theorem fee_split (a : Nat) : a / 20 + (a - a / 20) = a ∧ 20 * (a / 20) ≤ a ∧ a < 20 * (a / 20 + 1) := by omega

/-! ## $LEAN payments: what is checked before any call

A $LEAN Release, Refund or RefundContribution then calls Token-2022, signed for the vault's authority with the
seeds `["vlt1", bounty, vault_bump]`: a `TransferChecked` from the vault (Release: its whole balance to an account the recorded winner owns;
Refund: what it holds above `contributed` to an account the refund owner owns; RefundContribution: the receipt's
amount to an account its contributor owns), and, in Release and Refund once no receipt is left, a `CloseAccount`
of the vault to the sponsor and all the bounty's lamports to the sponsor. A $LEAN Contribute calls
`TransferChecked` from the contributor's own account to the vault, the contributor signing. What the token program
does with these calls is tested (tests/, against the real Token-2022 and mainnet's build of it), not proven; so
the vault's balance staying at least `contributed` is proven of the SOL escrow only. -/

/-- The vault, the token program and the mint of a $LEAN payment: the bounty's recorded vault, Token-2022, the
vault's mint. -/
theorem checkVaultCall_ok {bounty vault mint tokProg : AccountView} {s s' : SvmState} {u : Unit}
    (h : checkVaultCall bounty vault mint tokProg s = .ok u s') :
    akey s vault = fkey s bounty 112 ∧ IsT22 s (tokProg + 8) ∧ akey s mint = key s (vault + 88) ∧ s' = s := by
  unfold checkVaultCall AccountView.dataPtr AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨kv, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [isToken2022_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ht, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨km, hs⟩ := requireKey_ok h
  exact ⟨kv, isToken2022_true ht, km, hs⟩

/-- Where a refund may go: a Token-2022 account of at least 165 bytes, of the mint at `mint`, initialized, whose
owner field is the key at `owner`. -/
def OwnedLean (s : SvmState) (acc : AccountView) (mint owner : Ptr) : Prop :=
  IsT22 s (acc + 40) ∧ 165 ≤ s.readU64 (acc + 80) ∧ key s (acc + 88) = key s mint ∧ s.readU8 (acc + 196) = 1 ∧
  key s (acc + 88 + 32) = key s owner

theorem checkOwnedLean_ok {acc : AccountView} {mint owner : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkOwnedLean acc mint owner s = .ok u s') : OwnedLean s acc mint owner ∧ s' = s := by
  unfold checkOwnedLean AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨a, b, c, d, hs⟩ := checkLeanAccount_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
  obtain ⟨ho, hs⟩ := require_ok h
  exact ⟨⟨a, b, c, d, by simpa using ho⟩, hs⟩

/-- What `payOutLean` checked, in the state `s` it starts in, before any call: the vault is the recorded one, the
token program Token-2022, the mint the vault's; the vault holds at least `contributed`; and if it holds more
(so that a transfer is made), the account paid is a $LEAN account that the key at `owner` owns. With nothing to
pay, the account passed as destination is not looked at. -/
def PayOutChecks (s : SvmState) (bounty dest vault mint tokProg : AccountView) (owner : Ptr) : Prop :=
  akey s vault = fkey s bounty 112 ∧ IsT22 s (tokProg + 8) ∧ akey s mint = key s (vault + 88) ∧
  (f64 s bounty 456).toNat ≤ (f64 s vault 64).toNat ∧
  ((f64 s bounty 456).toNat < (f64 s vault 64).toNat → OwnedLean s dest (mint + 8) owner)

theorem payOutLean_checks {bounty sponsor dest vault vaultAuth mint tokProg : AccountView} {owner : Ptr}
    {s s' : SvmState} {u : Unit}
    (h : payOutLean bounty sponsor dest vault vaultAuth mint tokProg owner s = .ok u s') :
    PayOutChecks s bounty dest vault mint tokProg owner := by
  unfold payOutLean loadU64 AccountView.readDataU64 AccountView.dataPtr AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨kv, ht, km, hs⟩ := checkVaultCall_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨t, s1, h1, h⟩ := bind_ok h; obtain ⟨hsub, hle, hs⟩ := checkedSub64_ok h1; rw [hs] at h
  dsimp only at h
  have e : s.readU64 (vault + (ABI.accDataOffset + 64)) = f64 s vault 64 := by
    simp only [f64, ABI.accDataOffset, UInt64.add_assoc]
  rw [e] at hsub hle
  refine ⟨kv, ht, km, by simpa [f64, ABI.accDataOffset, bContributed] using hle, fun hlt => ?_⟩
  split at h
  · obtain ⟨_, s2, h2, h⟩ := bind_ok h; exact (checkOwnedLean_ok h2).1
  · rename_i hz
    have : ¬ (0 : UInt64) < t := hz
    rw [UInt64.lt_iff_toNat_lt] at this
    simp only [f64, ABI.accDataOffset, bContributed, UInt64.reduceToNat] at *
    omega

/-- Release of a $LEAN bounty: it was this program's, initialized, AWARDED, of kind 1, its veto window over; the
sponsor is the recorded one. It is then marked PAID with `contributed` 0 (the state `s2`), and there, before any
call: the vault is the recorded one, the token program Token-2022 and the mint the vault's, and if the vault holds
anything, the account paid is a $LEAN account that the recorded winner (the key at 336, the wallet the award
named) owns (`PayOutChecks`). -/
theorem releaseLean_checks {bounty dest sponsor vault vaultAuth mint tokProg : AccountView} {progId : Ptr}
    {now : UInt64} {s s' : SvmState} {u : Unit}
    (h : releaseLean bounty dest sponsor vault vaultAuth mint tokProg progId now s = .ok u s') :
    key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧ f8 s bounty 8 = stAwarded ∧
    f8 s bounty 9 = 1 ∧ (f64 s bounty 432).toNat + (f64 s bounty 200).toNat ≤ now.toNat ∧
    akey s sponsor = fkey s bounty 48 ∧
    ∃ s2, s2 = (s.writeU8 (bounty + 88 + 8) stPaid).writeU64 (bounty + 88 + 456) 0 ∧
      PayOutChecks s2 bounty dest vault mint tokProg (bounty + 88 + 336) := by
  unfold releaseLean storeU8 storeU64 AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hm, hst, hk, hdue, hs⟩ := checkDue_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ks, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; have e1 := store8_ok h1; subst e1
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; have e2 := store64_ok h2; subst e2
  exact ⟨ho, hm, hst, hk, hdue, ks, _, rfl, payOutLean_checks h⟩

/-- The sponsor's refund of a $LEAN bounty: it was this program's, initialized, of kind 1, the sponsor is the
recorded one and the refund was allowed (`MayRefund`). In the state `s1` after that check (the same, or with the
bounty marked REFUNDING), before any call: the vault is the recorded one, the token program Token-2022 and the
mint the vault's, and if the vault holds more than `contributed`, the account paid is a $LEAN account that the
bounty's refund owner (the key at 80) owns (`PayOutChecks`). -/
theorem refundLean_checks {bounty sponsor dest vault vaultAuth mint tokProg : AccountView} {progId : Ptr}
    {now : UInt64} {s s' : SvmState} {u : Unit}
    (h : refundLean bounty sponsor dest vault vaultAuth mint tokProg progId now s = .ok u s') :
    key s (bounty + 40) = key s progId ∧ s.readU64 (bounty + 88) = bountyMagic ∧ f8 s bounty 9 = 1 ∧
    akey s sponsor = fkey s bounty 48 ∧ MayRefund s bounty sponsor now ∧
    ∃ s1, ((f8 s bounty 8 ≠ stOpen ∧ s1 = s) ∨ (f8 s bounty 8 = stOpen ∧ s1 = s.writeU8 (bounty + 88 + 8) stRefunding)) ∧
      PayOutChecks s1 bounty dest vault mint tokProg (bounty + 88 + 80) := by
  unfold refundLean AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hm, hk, hsp, hmay, hs1⟩ := checkRefund_ok h1
  exact ⟨ho, hm, hk, hsp, hmay, s1, hs1, payOutLean_checks h⟩

/-- RefundContribution of a $LEAN bounty: the receipt was settled (`settle`, from `s` to `s1`, answering `owed`:
`settle_ok` says what that means); the bounty is of kind 1; and if something is owed then, before any call, the
vault is the recorded one, the token program Token-2022, the mint the vault's, and the account paid is a $LEAN
account that the contributor owns. -/
theorem refundContributionLean_checks {bounty receipt contributor dest vault vaultAuth mint tokProg : AccountView}
    {progId : Ptr} {now : UInt64} {s s' : SvmState} {u : Unit}
    (h : refundContributionLean bounty receipt contributor dest vault vaultAuth mint tokProg progId now s = .ok u s') :
    ∃ owed s1, settle bounty receipt contributor progId now s = .ok owed s1 ∧ f8 s1 bounty 9 = 1 ∧
      (owed ≠ 0 → akey s1 vault = fkey s1 bounty 112 ∧ IsT22 s1 (tokProg + 8) ∧ akey s1 mint = key s1 (vault + 88) ∧
        OwnedLean s1 dest (mint + 8) (contributor + 8)) := by
  unfold refundContributionLean loadU8 AccountView.dataPtr AccountView.keyPtr at h
  obtain ⟨owed, s1, h1, h⟩ := bind_ok h
  have h := load8_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨hk, hs⟩ := require_ok h2; rw [hs] at h
  refine ⟨owed, s1, h1, by simpa using hk, fun hne => ?_⟩
  split at h
  · obtain ⟨_, s3, h3, h⟩ := bind_ok h; obtain ⟨kv, ht, km, hs⟩ := checkVaultCall_ok h3; rw [hs] at h
    obtain ⟨_, s4, h4, h⟩ := bind_ok h; obtain ⟨hd, -⟩ := checkOwnedLean_ok h4
    exact ⟨kv, ht, km, hd⟩
  · rename_i hz
    have : ¬ (0 : UInt64) < owed := hz
    rw [UInt64.lt_iff_toNat_lt] at this
    exact absurd (UInt64.toNat_inj.mp (by simpa using this)) hne

/-- Contribute to a $LEAN bounty: its common part ran (`contribute` with kind 1, from `s` to `s1`: `contribute_ok`
says what that means); then, before the call, the vault is the bounty's recorded one, the mint the config's, the
token program Token-2022, and the account the tokens come from is a $LEAN account that the contributor owns. -/
theorem contributeLean_checks {contributor bounty receipt config src vault mint tokProg : AccountView}
    {progId ixPtr : Ptr} {now : UInt64} {s s' : SvmState} {u : Unit}
    (h : contributeLean contributor bounty receipt config src vault mint tokProg progId ixPtr now s = .ok u s') :
    ∃ s1, contribute contributor bounty receipt config progId now (s.readU64 (ixPtr + 1)) 1 s = .ok () s1 ∧
      akey s1 vault = fkey s1 bounty 112 ∧ akey s1 mint = fkey s1 config 104 ∧ IsT22 s1 (tokProg + 8) ∧
      OwnedLean s1 src (config + 88 + 104) (contributor + 8) := by
  unfold contributeLean loadU64 AccountView.dataPtr AccountView.keyPtr at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨kv, hs⟩ := requireKey_ok h2; rw [hs] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨km, hs⟩ := requireKey_ok h2; rw [hs] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; rw [isToken2022_eq] at h2; cases h2
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨ht, hs⟩ := require_ok h2; rw [hs] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨hd, -⟩ := checkOwnedLean_ok h2
  exact ⟨s1, h1, kv, km, isToken2022_true ht, hd⟩

/-- Contribute to a SOL bounty: its common part ran (`contribute` with kind 0), and then the lamports are moved by
a call whose program is the System program (a `Transfer` of the amount from the contributor to the bounty: what
the System program does with it is tested, not proven). -/
theorem contributeSol_checks {contributor bounty receipt config sysProg : AccountView} {progId ixPtr : Ptr}
    {now : UInt64} {s s' : SvmState} {u : Unit}
    (h : contributeSol contributor bounty receipt config sysProg progId ixPtr now s = .ok u s') :
    ∃ s1, contribute contributor bounty receipt config progId now (s.readU64 (ixPtr + 1)) 0 s = .ok () s1 ∧
      key s1 (sysProg + 8) = (0, 0, 0, 0) := by
  unfold contributeSol loadU64 at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨hsk, -⟩ := checkSystemProg_ok' h2
  exact ⟨s1, h1, hsk⟩

/-! ## Post of a $LEAN bounty: the vault belongs to this bounty alone -/

/-- Post's $LEAN part: the vault is a Token-2022 account of the config's mint, owned by `vault_auth`, with no
delegate and no close authority; `vault_auth` did not sign; and, under Agave's signer rule (`AgaveSigners`, for any
set of caller signers that does not hold `vault_auth`'s key), `vault_auth` is the address of the seeds
`["vlt1", bounty, bump]` with the market's id: so the vault belongs to this bounty alone, and the program can always
sign for it. The hypotheses are Kit's for its zero-byte allocation (`systemAllocateSigned_ok`): where the loader
puts the stack and accounts (`AboveStack`), and the System program's `Allocate` of zero bytes changing nothing but
its own account record (`AllocateZeroSpec`); `agaveModel` satisfies both specifications and lets such a call
succeed (`model_alloc`, `model_agave`, `model_succeeds`). (The vault's length, 165 bytes or 170 with the
immutable-owner extension alone, is checked too; it is not stated here.) -/
theorem postLean_pda {bounty config refundOwner vault vaultAuth sysProg : AccountView} {ixPtr : Ptr} {s s' : SvmState}
    {u : Unit} (hsp : 200 ≤ s.stackSp.toNat) (hsys : AboveStack s.stackSp sysProg)
    (hpda : AboveStack s.stackSp vaultAuth) (hks : AboveStack s.stackSp (bounty + 8))
    (hA0 : AllocateZeroSpec s.cpiHandler)
    (h : postLean bounty config refundOwner vault vaultAuth sysProg ixPtr s = .ok u s') :
    IsT22 s (vault + 40) ∧ key s (vault + 88) = fkey s config 104 ∧ fkey s vault 32 = akey s vaultAuth ∧
    f32 s vault 72 = 0 ∧ f32 s vault 129 = 0 ∧ s.readU8 (vaultAuth + 1) = 0 ∧
    ∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners s.cpiHandler cs progId →
      ¬ cs (bytesAt s.mem (vaultAuth + 8) 32) →
      createProgramAddress [tagBytes tagVault, bytesAt s.mem (bounty + 8) 32, ⟨#[s.readU8 (ixPtr + 2)]⟩] progId =
        some (bytesAt s.mem (vaultAuth + 8) 32) := by
  unfold postLean loadU32 loadU8 AccountView.dataLen AccountView.readDataU8 AccountView.readDataU32
    AccountView.dataPtr AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨vt, -, vm, -, hs⟩ := checkLeanAccount_ok h1; rw [hs] at h
  have h := load64_ok h
  dsimp only at h
  split at h <;> (try (
    have h := load64_ok h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
    have h := load8_ok h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
    have h := load32_ok h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h)) <;> (
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨vo, hs⟩ := require_ok h1; rw [hs] at h
    have h := load32_ok h
    have h := load32_ok h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨vd, hs⟩ := require_ok h1; rw [hs] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    simp only [AccountView.isSigner, bind_apply, rawLoadU8_apply, pure_apply, SvmStep.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨vs, hs⟩ := require_ok h1; rw [hs] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsk, hs⟩ := checkSystemProg_ok' h1; rw [hs] at h
    have h := load8_ok h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨-, -, -, hpd⟩ := systemAllocateSigned_ok hsp hsys hpda hks hA0 hsk h1
    simp only [Bool.and_eq_true, beq_iff_eq] at vd
    exact ⟨vt, vm, by simpa using vo, vd.1, vd.2, by simpa using vs, hpd⟩)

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
`0x400000008`, each next one `10,336 + data` bytes on (rounded to 8), the bounty's data 464 bytes, the others' 0
(the input region begins at `0x400000000`). -/
theorem release_layout_example :
    ReleaseLayout 0x400000008 (0x400000008 + 10800) (0x400000008 + 10800 + 10336) (0x400000008 + 10800 + 20672) := by
  unfold ReleaseLayout Apart; decide

/-- `award_ok`'s and the config theorems' layout hypotheses hold where the runtime puts a config (296 bytes of data),
then a bounty (464), then the payee: the input's second, third and fourth accounts. -/
theorem award_layout_example :
    ConfigFits (0x400000008 + 10336) ∧ BountyFits (0x400000008 + 10336 + 10632) ∧
    KeyApart (0x400000008 + 10336 + 10632 + 10800) (0x400000008 + 10336 + 10632) := by
  decide

/-- The layouts of RefundContribution hold where the runtime puts its three accounts: a bounty (464 bytes), a
receipt (80), the contributor (0). -/
theorem settle_layout_example :
    RefundContributionLayout 0x400000008 (0x400000008 + 10800) (0x400000008 + 10800 + 10416) := by
  unfold RefundContributionLayout SettleLayout Apart; decide

/-- The layout of Contribute holds where the runtime puts its first three accounts: the contributor (0 bytes), a
bounty (464), a receipt (80). -/
theorem contribute_layout_example :
    ContributeLayout 0x400000008 (0x400000008 + 10336) (0x400000008 + 10336 + 10800) := by
  unfold ContributeLayout; decide

/-- The layout `refundSol_ok` asks for holds for a bounty and then its sponsor. -/
theorem refund_layout_example :
    BountyFits 0x400000008 ∧ Apart (0x400000008 + 72) (0x400000008 + 10800 + 72) ∧
    OutData (0x400000008 + 10800 + 72) 0x400000008 := by
  unfold Apart; decide

/-- `setConfig_ok`'s layout hypotheses hold where the runtime puts SetConfig's accounts (the admin, the config of
296 bytes, the new admin, the checker, the fee vault) and the instruction data after them. -/
theorem setConfig_layout_example :
    ConfigFits (0x400000008 + 10336) ∧ CKeyApart (0x400000008 + 10336 + 10632) (0x400000008 + 10336) ∧
    CKeyApart (0x400000008 + 10336 + 10632 + 10336) (0x400000008 + 10336) ∧
    IxApart (0x400000008 + 10336 + 10632 + 10336 + 10336 + 10336 + 8) (0x400000008 + 10336) := by
  decide

/-- Kit's stack hypotheses hold where the runtime puts the stack (below `0x300000000`) and the input (from
`0x400000000`), e.g. lean-svm's first frame and accounts of the input. -/
theorem stack_example : 200 ≤ (0x200001000 : UInt64).toNat ∧ AboveStack 0x200001000 0x400000008 ∧
    AboveStack 0x200001000 (0x400000008 + 8) := by
  unfold AboveStack; decide

end Market.Proofs
