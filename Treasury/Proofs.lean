import Treasury.Program
import Market.Proofs

/-!
# The treasury program: what each instruction does, proven of its Lean source

As `Market/Proofs.lean` (whose lemmas and `writes` tactic this file uses): theorems about the functions of
`Treasury/Program.lean` as lean-svm runs them, over one successful run, after the account walk. Lean's three
standard axioms only (`make proofs`).

* `buyback_ok`: a buyback happens only when signed by the recorded buyback authority, with the recorded wSOL,
  $LEAN, AMM, pool and mint accounts, `0 < amount ≤ max_in`, `min_out > 0`, `interval` passed since the last
  buyback, and the fee vault keeping at least `base`; the program itself moves exactly `amount` lamports out of the
  fee vault (to its authority, which hands them to wSOL by a System transfer it signs) and nothing else of its own;
  and it succeeds only if the treasury's $LEAN account holds at least `min_out` more at the end than at the start.
  What the System program, SPL Token and the AMM do in between is tested (tests/, the real programs), not proven.
* `fund_checks`: $LEAN leaves the treasury only by `Fund`, which first checks that the admin signed and that the
  destination is the recorded vault of an OPEN $LEAN bounty of the official market config (owned by the recorded
  market program) whose refund owner is the account passed as the treasury's authority (so the sponsor's refund
  can go only to accounts that authority owns); the call it then makes is Token-2022 `TransferChecked` from
  `lean_acct` to that vault, signed for the treasury's authority (which fails unless that account is the
  authority: `init_pda`, and Agave's signer rule).
* `sweep_checks`: Sweep (anyone) pays only the recorded `lean_acct`, with the recorded mint and Token-2022, from a
  Token-2022 account; that the account emptied is one the authority owns is Token-2022's check, tested.
* `set_ok`: only the recorded admin changes the admin, the buyback authority and the limits; nothing else written.
* `init_pda`: under Agave's signer rule, the authority Init records is the address of `["trs1", tconfig, bump]`.

The compiled program is tested, not proven to match this source: `make prove` did NOT prove it (DESIGN.md §2.8).
-/

open LeanSVM Kit LeanSVM.CPI Treasury Market.Proofs

namespace Treasury.Proofs

theorem keyIs_eq (p : Ptr) (w0 w1 w2 w3 : UInt64) (s : SvmState) :
    keyIs p w0 w1 w2 w3 s = .ok (s.readU64 (p + 0) == w0 && s.readU64 (p + 8) == w1 && s.readU64 (p + 16) == w2 &&
      s.readU64 (p + 24) == w3) s := rfl

/-- The key at `p` is the 32 bytes `w0 w1 w2 w3`. -/
def KeyIs (s : SvmState) (p : Ptr) (w0 w1 w2 w3 : UInt64) : Prop :=
  s.readU64 (p + 0) = w0 ∧ s.readU64 (p + 8) = w1 ∧ s.readU64 (p + 16) = w2 ∧ s.readU64 (p + 24) = w3

theorem keyIs_true {p : Ptr} {w0 w1 w2 w3 : UInt64} {s : SvmState} (h : (s.readU64 (p + 0) == w0 &&
    s.readU64 (p + 8) == w1 && s.readU64 (p + 16) == w2 && s.readU64 (p + 24) == w3) = true) : KeyIs s p w0 w1 w2 w3 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem checkConfig_ok {c : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : Treasury.checkConfig c progId s = .ok u s') :
    key s (c + 40) = key s progId ∧ s.readU64 (c + 80) = 336 ∧ s.readU64 (c + 88) = Treasury.magic ∧ s' = s := by
  unfold Treasury.checkConfig AccountView.dataLen AccountView.readDataU64 at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hl, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨hm, hs⟩ := require_ok h
  exact ⟨ho, by simpa using hl, by simpa using hm, hs⟩

/-! ## Buyback -/

/-- Everything Buyback checks, before it moves anything. -/
theorem buybackChecks_ok {a : BuybackAccounts} {progId : Ptr} {amount minOut now : UInt64} {s s' : SvmState}
    {u : Unit} (h : buybackChecks a progId amount minOut now s = .ok u s') :
    key s (a.tconfig + 40) = key s progId ∧ s.readU64 (a.tconfig + 88) = Treasury.magic ∧
    s.readU8 (a.authority + 1) ≠ 0 ∧ akey s a.authority = fkey s a.tconfig 40 ∧
    akey s a.wsol = fkey s a.tconfig 168 ∧ akey s a.leanAcct = fkey s a.tconfig 200 ∧
    akey s a.amm = fkey s a.tconfig 104 ∧ akey s a.pool = fkey s a.tconfig 136 ∧
    akey s a.leanMint = fkey s a.tconfig 232 ∧ 0 < amount ∧ amount ≤ f64 s a.tconfig 280 ∧ 0 < minOut ∧
    (f64 s a.tconfig 296).toNat + (f64 s a.tconfig 288).toNat ≤ now.toNat ∧
    (f64 s a.tconfig 272).toNat + amount.toNat ≤ (bal s a.tconfig).toNat ∧ s' = s := by
  unfold buybackChecks loadU64 isNativeMint isToken isToken2022 AccountView.dataPtr AccountView.keyPtr
    AccountView.lamports at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, -, hm, hs⟩ := checkConfig_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsg, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨k1, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨k2, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨k3, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨k4, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨k5, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨k6, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [keyIs_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [keyIs_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [keyIs_eq] at h1; cases h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := checkSystemProg_ok' h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hamt, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨next, s1, h1, h⟩ := bind_ok h; obtain ⟨hnx, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hnow, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨left, s1, h1, h⟩ := bind_ok h; obtain ⟨hlf, hle, hs⟩ := checkedSub64_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨hbase, hs⟩ := require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hamt
  have hnow' := UInt64.le_iff_toNat_le.mp (by simpa using hnow : next ≤ now)
  have hbase' := UInt64.le_iff_toNat_le.mp (by simpa using hbase : s.readU64 (a.tconfig + 88 + 272) ≤ left)
  refine ⟨ho, hm, hsg, k1, k2, k3, k4, k5, k6, hamt.1.1, hamt.1.2, hamt.2, hnx ▸ hnow', ?_, hs⟩
  simp only [bal, f64] at *; omega

/-- A token account's balance: the `u64` at offset 64 of its data. -/
abbrev tokBal (s : SvmState) (acc : AccountView) : UInt64 := s.readU64 (acc + 152)

theorem requireGain_ok {leanAcct : AccountView} {before minOut : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireGain leanAcct before minOut s = .ok u s') :
    before.toNat + minOut.toNat ≤ (tokBal s leanAcct).toNat ∧ s' = s := by
  unfold requireGain AccountView.readDataU64 at h
  have h := load64_ok h
  obtain ⟨want, s1, h1, h⟩ := bind_ok h; obtain ⟨hw, -, hs⟩ := checkedAdd64_ok h1; rw [hs] at h
  obtain ⟨hg, hs⟩ := require_ok h
  have := UInt64.le_iff_toNat_le.mp (by simpa [ABI.accDataOffset] using hg : want ≤ s.readU64 (leanAcct + 152))
  exact ⟨hw ▸ this, hs⟩

/-- Buyback: everything `buybackChecks_ok` lists held; before any call the program itself had moved exactly `amount`
lamports from the fee vault (the treasury config) to its authority and written nothing else but the time of this
buyback (state `s₁`); and at the end the treasury's $LEAN account held at least `min_out` more than at the start.
The hypotheses are where the loader put the accounts: the two balances apart, the authority's apart from the
config's data, nothing past the end of memory (`buyback_layout_example`). -/
theorem buyback_ok {a : BuybackAccounts} {progId ixPtr : Ptr} {now : UInt64} {s s' : SvmState} {u : Unit}
    (hap : Apart (a.tconfig + 72) (a.auth + 72)) (hfit : a.tconfig.toNat + 88 + 336 < 2 ^ 64)
    (hauth : (a.auth.toNat + 80 ≤ a.tconfig.toNat + 88 ∨ a.tconfig.toNat + 88 + 336 ≤ a.auth.toNat + 72) ∧
      a.auth.toNat + 80 < 2 ^ 64)
    (h : buyback a progId ixPtr now s = .ok u s') :
    s.readU8 (a.authority + 1) ≠ 0 ∧ akey s a.authority = fkey s a.tconfig 40 ∧
    akey s a.leanAcct = fkey s a.tconfig 200 ∧ akey s a.amm = fkey s a.tconfig 104 ∧
    akey s a.pool = fkey s a.tconfig 136 ∧
    0 < s.readU64 (ixPtr + 1) ∧ s.readU64 (ixPtr + 1) ≤ f64 s a.tconfig 280 ∧ 0 < s.readU64 (ixPtr + 9) ∧
    (f64 s a.tconfig 296).toNat + (f64 s a.tconfig 288).toNat ≤ now.toNat ∧
    (f64 s a.tconfig 272).toNat + (s.readU64 (ixPtr + 1)).toNat ≤ (bal s a.tconfig).toNat ∧
    (∃ s₁ : SvmState,
      (bal s₁ a.tconfig).toNat = (bal s a.tconfig).toNat - (s.readU64 (ixPtr + 1)).toNat ∧
      (bal s₁ a.auth).toNat = (bal s a.auth).toNat + (s.readU64 (ixPtr + 1)).toNat ∧
      (∀ x, Outside x (a.tconfig + 72) → Outside x (a.auth + 72) →
        x.toNat < a.tconfig.toNat + 88 + 296 ∨ a.tconfig.toNat + 88 + 304 ≤ x.toNat → s₁.mem x = s.mem x)) ∧
    (tokBal s a.leanAcct).toNat + (s.readU64 (ixPtr + 9)).toNat ≤ (tokBal s' a.leanAcct).toNat := by
  unfold buyback loadU64 loadU8 storeU64 AccountView.readDataU64 AccountView.dataPtr at h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨-, -, hsg, k1, -, k3, k4, k5, -, h0, hmax, hmin, hint, hbase, hs⟩ := buybackChecks_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  simp only [rawStoreU64, SvmStep.ok.injEq] at h2; obtain ⟨-, rfl⟩ := h2
  have h := load8_ok h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨m1, -, m2, -, me, -⟩ := moveLamports_ok hap h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok h
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  obtain ⟨hg, rfl⟩ := requireGain_ok h
  have hst : ∀ x : UInt64, x.toNat < a.tconfig.toNat + 88 + 296 ∨ a.tconfig.toNat + 88 + 304 ≤ x.toNat →
      (s.writeU64 (a.tconfig + ABI.accDataOffset + tLast) now).mem x = s.mem x := fun x hx =>
    mem_writeU64_outside _ _ _ _ (by simp only [ABI.accDataOffset, tLast]; addr_omega)
      (by simp only [ABI.accDataOffset, tLast]; rcases hx with hx | hx <;> addr_omega)
  have b1 : bal (s.writeU64 (a.tconfig + ABI.accDataOffset + tLast) now) a.tconfig = bal s a.tconfig := by
    unfold bal; exact readU64_congr fun k hk => hst _ (by simp only [ABI.accLamportsOffset]; addr_omega)
  have b2 : bal (s.writeU64 (a.tconfig + ABI.accDataOffset + tLast) now) a.auth = bal s a.auth := by
    unfold bal
    exact readU64_congr fun k hk => hst _ (by
      simp only [ABI.accLamportsOffset]; rcases hauth.1 with q | q <;> addr_omega)
  refine ⟨hsg, k1, k3, k4, k5, h0, hmax, hmin, hint, hbase, ⟨s3, ?_, ?_, fun x ox oa od => ?_⟩, ?_⟩
  · rw [m1, b1]
  · rw [m2, b2]
  · rw [me x ox oa, hst x od]
  · simpa [ABI.accDataOffset] using hg

/-! ## Fund -/

/-- Fund: before the transfer, the treasury config was this program's and initialized; the admin signed and is the
recorded one; `lean_acct` and the mint are the recorded ones and the token program is Token-2022; the bounty is
the recorded market program's, 464 bytes, initialized (the v2 magic), of the recorded market config, OPEN, of kind
$LEAN, its refund owner (the key at 80: the owner of the accounts the sponsor's refund may go to) is the account
passed as the treasury's authority, and its vault is `vault`. The transfer then made is the one `fund` names:
`TransferChecked` of the instruction's amount from `lean_acct` to `vault`, signed for the treasury's authority. -/
theorem fund_checks {admin tconfig auth leanAcct bounty vault leanMint token2022 : AccountView} {progId ixPtr : Ptr}
    {s s' : SvmState} {u : Unit}
    (h : fund admin tconfig auth leanAcct bounty vault leanMint token2022 progId ixPtr s = .ok u s') :
    key s (tconfig + 40) = key s progId ∧ s.readU64 (tconfig + 88) = Treasury.magic ∧ s.readU8 (admin + 1) ≠ 0 ∧
    akey s admin = fkey s tconfig 8 ∧ akey s leanAcct = fkey s tconfig 200 ∧ akey s leanMint = fkey s tconfig 232 ∧
    KeyIs s (token2022 + 8) TOKEN_2022_W0 TOKEN_2022_W1 TOKEN_2022_W2 TOKEN_2022_W3 ∧
    key s (bounty + 40) = fkey s tconfig 72 ∧ s.readU64 (bounty + 80) = 464 ∧
    s.readU64 (bounty + 88 + 0) = Treasury.bountyMagic ∧ fkey s bounty 16 = fkey s tconfig 304 ∧
    f8 s bounty 8 = 1 ∧ f8 s bounty 9 = 1 ∧ akey s auth = fkey s bounty 80 ∧ akey s vault = fkey s bounty 112 := by
  unfold fund at h
  obtain ⟨_, s1, h1, -⟩ := bind_ok h
  unfold fundChecks isToken2022 loadU64 loadU8 AccountView.dataLen AccountView.dataPtr AccountView.keyPtr at h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨ho, -, hm, hs⟩ := checkConfig_ok h2; rw [hs] at h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨hsg, hs⟩ := requireSigner_ok h2; rw [hs] at h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨k1, hs⟩ := requireKey_ok h2; rw [hs] at h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨k2, hs⟩ := requireKey_ok h2; rw [hs] at h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨k3, hs⟩ := requireKey_ok h2; rw [hs] at h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; rw [keyIs_eq] at h2; cases h2
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨ht, hs⟩ := require_ok h2; rw [hs] at h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨hbo, hs⟩ := requireOwner_ok h2; rw [hs] at h1
  have h1 := load64_ok h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨hl, hs⟩ := require_ok h2; rw [hs] at h1
  have h1 := load64_ok h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨hbm, hs⟩ := require_ok h2; rw [hs] at h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; rw [pubkeyEq_eq] at h2; cases h2
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨hcf, hs⟩ := require_ok h2; rw [hs] at h1
  have h1 := load8_ok h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨hst, hs⟩ := require_ok h2; rw [hs] at h1
  have h1 := load8_ok h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨hk, hs⟩ := require_ok h2; rw [hs] at h1
  obtain ⟨_, s2, h2, h1⟩ := bind_ok h1; obtain ⟨kr, hs⟩ := requireKey_ok h2; rw [hs] at h1
  obtain ⟨kv, -⟩ := requireKey_ok h1
  exact ⟨ho, hm, hsg, k1, k2, k3, keyIs_true ht, hbo, by simpa [bountySize] using hl, by simpa using hbm, by simpa using hcf,
    by simpa using hst, by simpa using hk, kr, kv⟩

/-! ## Sweep -/

/-- Sweep (anyone): before the transfer, the treasury config was this program's and initialized; the account paid
is the recorded `lean_acct`, the mint the recorded one, the token program Token-2022; and the account emptied is a
Token-2022 account of at least 165 bytes. The transfer then made is the one `sweep` names: `TransferChecked` of that
account's whole balance into `lean_acct`, signed for the treasury's authority with its seeds (so Token-2022 lets
it through only for an account that authority owns: tested, not proven). -/
theorem sweep_checks {tconfig auth src leanAcct leanMint token2022 : AccountView} {progId : Ptr}
    {s s' : SvmState} {u : Unit} (h : sweep tconfig auth src leanAcct leanMint token2022 progId s = .ok u s') :
    key s (tconfig + 40) = key s progId ∧ s.readU64 (tconfig + 88) = Treasury.magic ∧
    akey s leanAcct = fkey s tconfig 200 ∧ akey s leanMint = fkey s tconfig 232 ∧
    KeyIs s (token2022 + 8) TOKEN_2022_W0 TOKEN_2022_W1 TOKEN_2022_W2 TOKEN_2022_W3 ∧
    KeyIs s (src + 40) TOKEN_2022_W0 TOKEN_2022_W1 TOKEN_2022_W2 TOKEN_2022_W3 ∧ 165 ≤ s.readU64 (src + 80) := by
  unfold sweep isToken2022 AccountView.dataLen AccountView.dataPtr AccountView.keyPtr AccountView.ownerPtr at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨ho, -, hm, hs⟩ := checkConfig_ok h2; rw [hs] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨k1, hs⟩ := requireKey_ok h2; rw [hs] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨k2, hs⟩ := requireKey_ok h2; rw [hs] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; rw [keyIs_eq] at h2; cases h2
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨ht, hs⟩ := require_ok h2; rw [hs] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; rw [keyIs_eq] at h2; cases h2
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨hso, hs⟩ := require_ok h2; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨hl, hs⟩ := require_ok h2
  exact ⟨ho, hm, k1, k2, keyIs_true ht, keyIs_true hso, by simpa using hl⟩

/-! ## Set -/

/-- Set: the treasury config is this program's, initialized and writable, and was signed by its recorded admin;
nothing was written outside its data. -/
theorem set_ok {admin tconfig newAdmin buyback : AccountView} {progId ixPtr : Ptr} {s s' : SvmState} {u : Unit}
    (hfit : tconfig.toNat + 88 + 336 < 2 ^ 64)
    (h : Treasury.set admin tconfig newAdmin buyback progId ixPtr s = .ok u s') :
    key s (tconfig + 40) = key s progId ∧ s.readU64 (tconfig + 88) = Treasury.magic ∧ s.readU8 (admin + 1) ≠ 0 ∧
    akey s admin = fkey s tconfig 8 ∧
    (∀ x, x < tconfig + 88 ∨ tconfig + 88 + 336 ≤ x → s'.mem x = s.mem x) := by
  have hw : WritesIn (tconfig + 88) (tconfig + 88 + 336) (Treasury.set admin tconfig newAdmin buyback progId ixPtr) := by
    unfold Treasury.set Treasury.checkConfig
    simp only [tAdmin, tBuyback, tMaxIn, tInterval]
    writes
  have hm := (hw.run h).1
  unfold Treasury.set AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ho, -, hmg, hs⟩ := checkConfig_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsg, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨had, -⟩ := requireKey_ok h1
  exact ⟨ho, hmg, hsg, had, hm⟩

/-! ## Init: the authority is the treasury's -/

/-- Init: the admin and the treasury config signed; the config is this program's, 336 bytes, not initialized; the
market config is the market program's, initialized, for the same mint; the authority did not sign; and, under
Agave's signer rule, the authority is the address of `["trs1", tconfig, bump]` with the treasury's id. Kit's
hypotheses for the zero-byte allocation as in `Market.Proofs.postLean_pda` (`model_alloc`, `stack_example`). -/
theorem init_pda {a : InitAccounts} {progId ixPtr : Ptr} {s s' : SvmState} {u : Unit}
    (hsp : 200 ≤ s.stackSp.toNat) (hsys : AboveStack s.stackSp a.sysProg) (hpda : AboveStack s.stackSp a.auth)
    (hks : AboveStack s.stackSp (a.tconfig + 8)) (hA0 : AllocateZeroSpec s.cpiHandler)
    (h : init a progId ixPtr s = .ok u s') :
    s.readU8 (a.admin + 1) ≠ 0 ∧ s.readU8 (a.tconfig + 1) ≠ 0 ∧ key s (a.tconfig + 40) = key s progId ∧
    s.readU64 (a.tconfig + 88) = 0 ∧ key s (a.marketConfig + 40) = akey s a.market ∧
    s.readU64 (a.marketConfig + 88) = Treasury.configMagic ∧ akey s a.leanMint = fkey s a.marketConfig 104 ∧
    s.readU8 (a.auth + 1) = 0 ∧
    ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
      ¬ cs (bytesAt s.mem (a.auth + 8) 32) →
      createProgramAddress [tagBytes tagAuth, bytesAt s.mem (a.tconfig + 8) 32, ⟨#[s.readU8 (ixPtr + 1)]⟩] pid =
        some (bytesAt s.mem (a.auth + 8) 32) := by
  unfold init loadU8 AccountView.dataLen AccountView.readDataU64 AccountView.dataPtr AccountView.keyPtr at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨has, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hts, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hto, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hz, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hmo, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hmm, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hmint, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  simp only [AccountView.isSigner, bind_apply, rawLoadU8_apply, pure_apply, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨vs, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsk, hs⟩ := checkSystemProg_ok' h1; rw [hs] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨-, -, -, hpd⟩ := systemAllocateSigned_ok hsp hsys hpda hks hA0 hsk h1
  exact ⟨has, hts, hto, by simpa using hz, hmo, by simpa using hmm, hmint, by simpa using vs, hpd⟩

/-- The layout `buyback_ok` asks for holds where the runtime puts a treasury config (336 bytes of data) followed by
the authority (no data): the input's second and third accounts. -/
theorem buyback_layout_example :
    Apart (0x400000008 + 10392 + 72) (0x400000008 + 10392 + 10672 + 72) ∧
    (0x400000008 + 10392 : UInt64).toNat + 88 + 336 < 2 ^ 64 ∧
    (((0x400000008 + 10392 + 10672 : UInt64).toNat + 80 ≤ (0x400000008 + 10392 : UInt64).toNat + 88 ∨
      (0x400000008 + 10392 : UInt64).toNat + 88 + 336 ≤ (0x400000008 + 10392 + 10672 : UInt64).toNat + 72) ∧
      (0x400000008 + 10392 + 10672 : UInt64).toNat + 80 < 2 ^ 64) := by
  unfold Apart; decide

end Treasury.Proofs
