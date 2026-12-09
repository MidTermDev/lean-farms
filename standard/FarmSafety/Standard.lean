import FarmSafety.Chain

/-!
# Farm Safety Standard v1: the slots

Each slot `Pn sem A` is a statement about a whole program `sem` (`ofBuild` of a build's instruction words, or
`ofSource` of a Lean source) and an adapter `A`. Every slot speaks of EVERY step of the program: any instruction
data, any accounts, any signers, from any chain that can come about (`Reach`). And the slots about custody speak
of EVERY token account the program holds (`Held`: an SPL Token account whose token owner is an address derived
from the program), whether or not the adapter names it.

The adapter says only where the program's records keep what the slots read: which accounts are farms and
positions (owned by the program, with a tag and a length), where a position keeps its farm, its owner and its
staked amount, where a farm keeps its two vaults, and three numbers read from the records' bytes (rewards owed,
funded, paid). `standard/README.md` says what a dishonest adapter could still hide and how to read one.
-/

namespace FarmSafety

open LeanSVM Kit

/-- What a protocol tells the standard about its records. Offsets are into an account's data. -/
structure Adapter where
  /-- A farm: an account of the program with this length, whose first word is this tag. -/
  farmTag : UInt64
  farmLen : UInt64
  /-- Where a farm keeps the address of the token account that holds stakes, and of the one that holds rewards. -/
  stakeVaultAt : UInt64
  rewardVaultAt : UInt64
  /-- A position: an account of the program with this length, whose first word is this tag. -/
  posTag : UInt64
  posLen : UInt64
  /-- Where a position keeps its farm's address, its owner's address, and its staked amount (a u64). -/
  posFarmAt : UInt64
  posOwnerAt : UInt64
  posAmountAt : UInt64
  /-- Byte ranges (offset, length) of a farm that never change once it exists: its parameters. -/
  params : List (UInt64 × UInt64)
  /-- The rewards a position is owed at a clock slot, from its farm's record and its own. -/
  owed : Account → Account → UInt64 → Nat
  /-- The reward a farm was funded with, and what it has paid out, from its record. -/
  funded : Account → Nat
  paid : Account → Nat

section
variable (A : Adapter) (pid : Key) (c : Chain)

def IsFarm (f : Key) : Prop := (c f).owner = pid ∧ (c f).len = A.farmLen ∧ (c f).u64 0 = A.farmTag
def stakeVault (f : Key) : Key := (c f).key A.stakeVaultAt
def rewardVault (f : Key) : Key := (c f).key A.rewardVaultAt

def farmOf (p : Key) : Key := (c p).key A.posFarmAt
def ownerOf (p : Key) : Key := (c p).key A.posOwnerAt
def stakeOf (p : Key) : Nat := ((c p).u64 A.posAmountAt).toNat

/-- A position: a tagged account of the program whose farm is a farm. -/
def IsPos (p : Key) : Prop :=
  (c p).owner = pid ∧ (c p).len = A.posLen ∧ (c p).u64 0 = A.posTag ∧ IsFarm A pid c (farmOf A c p)

/-- The rewards the position `p` is owed at `slot`. -/
def owedTo (slot : UInt64) (p : Key) : Nat := A.owed (c (farmOf A c p)) (c p) slot

/-- What the position `p` claims of the token account `v` at `slot`: its stake if `v` is its farm's stake vault,
and the rewards it is owed if `v` is its farm's reward vault. -/
def claimOn (slot : UInt64) (v p : Key) : Nat :=
  (if stakeVault A c (farmOf A c p) = v then stakeOf A c p else 0) +
  (if rewardVault A c (farmOf A c p) = v then owedTo A c slot p else 0)

end

/-- **P1, no admin path.** In every step of the program, whoever signs it:

* every farm stays a farm, with the same vaults, the same funded amount and the same parameter bytes;
* every position whose owner did not sign stays a position of the same farm and the same owner, with the same
  stake, and is owed at that slot no less than before.

So no key can change a farm's terms or lower what another holds. -/
def P1 (sem : Sem) (A : Adapter) : Prop :=
  ∀ (pid : Key) (c c' : Chain) (sg : Key → Prop) (slot : UInt64), Reach sem pid c → Step sem pid sg slot c c' →
    (∀ f, IsFarm A pid c f → IsFarm A pid c' f ∧ stakeVault A c' f = stakeVault A c f ∧
      rewardVault A c' f = rewardVault A c f ∧ A.funded (c' f) = A.funded (c f) ∧
      ∀ r ∈ A.params, ∀ i : UInt64, i < r.2 → (c' f).data (r.1 + i) = (c f).data (r.1 + i)) ∧
    (∀ p, IsPos A pid c p → ¬ sg (ownerOf A c p) →
      IsPos A pid c' p ∧ farmOf A c' p = farmOf A c p ∧ ownerOf A c' p = ownerOf A c p ∧
      stakeOf A c' p = stakeOf A c p ∧ owedTo A c slot p ≤ owedTo A c' slot p)

/-- **P2, custody.** In every step of the program:

* every token account the program holds stays one it holds, of the same mint (no step gives one away, sets a
  delegate or a close authority on it, or closes it);
* whatever leaves a token account the program holds leaves against the claim of a position whose owner signed
  the step: that position's claim on that account goes down by at least as much;
* whatever the step takes from any other token account arrives, all of it, in a token account the program holds,
  and either is added to the stake of a position of the signer whose farm's stake vault that account is, or is
  the funded amount of a farm this step opens whose reward vault that account is. -/
def P2 (sem : Sem) (A : Adapter) : Prop :=
  ∀ (pid : Key) (c c' : Chain) (sg : Key → Prop) (slot : UInt64), Reach sem pid c → Step sem pid sg slot c c' →
    (∀ v, Held pid (c v) → Held pid (c' v) ∧ tokenMint (c' v) = tokenMint (c v)) ∧
    (∀ v, Held pid (c v) → tokenAmount (c' v) < tokenAmount (c v) →
      ∃ p, IsPos A pid c p ∧ sg (ownerOf A c p) ∧
        (tokenAmount (c v) - tokenAmount (c' v)) + claimOn A c' slot v p ≤ claimOn A c slot v p) ∧
    (∀ t, IsToken (c t) → ¬ Held pid (c t) → tokenAmount (c' t) < tokenAmount (c t) →
      ∃ v, Held pid (c' v) ∧ tokenAmount (c' v) = tokenAmount (c v) + (tokenAmount (c t) - tokenAmount (c' t)) ∧
        ((∃ p, IsPos A pid c' p ∧ sg (ownerOf A c' p) ∧ stakeVault A c' (farmOf A c' p) = v ∧
            (IsPos A pid c p → stakeOf A c' p = stakeOf A c p + (tokenAmount (c t) - tokenAmount (c' t))) ∧
            (¬ IsPos A pid c p → stakeOf A c' p = tokenAmount (c t) - tokenAmount (c' t))) ∨
         (∃ f, ¬ IsFarm A pid c f ∧ IsFarm A pid c' f ∧ rewardVault A c' f = v ∧
            A.funded (c' f) = tokenAmount (c t) - tokenAmount (c' t))))

/-- **P3, solvency.** On every chain that can come about, for every token account `v`, every clock slot, and
every list of distinct positions: what those positions claim of `v` (stakes, and rewards owed at that slot) is
together at most `v`'s balance. -/
def P3 (sem : Sem) (A : Adapter) : Prop :=
  ∀ (pid : Key) (c : Chain), Reach sem pid c → ∀ (v : Key) (slot : UInt64) (ps : List Key), ps.Nodup →
    (∀ p ∈ ps, IsPos A pid c p) → (ps.map (claimOn A c slot v)).sum ≤ tokenAmount (c v)

/-- **P5, rewards bounded by what was funded.**

* On every chain that can come about, for every farm, every clock slot and every list of distinct positions of
  that farm: what the farm has paid plus what those positions are owed at that slot is at most what it was funded
  with.
* The funding is real: the step that makes an account a farm leaves its `paid` at 0, its reward vault held by the
  program, and that vault's balance up by exactly its funded amount.
* The count is honest: `paid` never goes down, and whatever leaves a token account the program holds is either
  the stake of a position (which goes down by exactly that) leaving its farm's stake vault, or a payment from a
  farm's reward vault that its `paid` goes up by exactly. -/
def P5 (sem : Sem) (A : Adapter) : Prop :=
  ∀ (pid : Key),
    (∀ c, Reach sem pid c → ∀ (f : Key) (slot : UInt64) (ps : List Key), IsFarm A pid c f → ps.Nodup →
      (∀ p ∈ ps, IsPos A pid c p ∧ farmOf A c p = f) →
      A.paid (c f) + (ps.map (owedTo A c slot)).sum ≤ A.funded (c f)) ∧
    (∀ (c c' : Chain) (sg : Key → Prop) (slot : UInt64), Reach sem pid c → Step sem pid sg slot c c' →
      (∀ f, ¬ IsFarm A pid c f → IsFarm A pid c' f →
        A.paid (c' f) = 0 ∧ Held pid (c' (rewardVault A c' f)) ∧
        tokenAmount (c' (rewardVault A c' f)) = tokenAmount (c (rewardVault A c' f)) + A.funded (c' f)) ∧
      (∀ f, IsFarm A pid c f → A.paid (c f) ≤ A.paid (c' f)) ∧
      (∀ v, Held pid (c v) → tokenAmount (c' v) < tokenAmount (c v) →
        ∃ p, IsPos A pid c p ∧
          ((stakeVault A c (farmOf A c p) = v ∧
              stakeOf A c p = stakeOf A c' p + (tokenAmount (c v) - tokenAmount (c' v))) ∨
           (rewardVault A c (farmOf A c p) = v ∧
              A.paid (c' (farmOf A c p)) = A.paid (c (farmOf A c p)) + (tokenAmount (c v) - tokenAmount (c' v))))))

/-! ## Slots transfer from a source to its build -/

section
variable {p : Spec.Prog} {src : Ptr → SolanaM Unit} {A : Adapter}
  (href : Spec.RefinesOn (fun e => Spec.InputLaidOut e ∧ Spec.CpiSeesContents e.cpiHandler) p src)
  (hne : ∀ s c s', src Spec.inputStart s = .err c s' → c ≠ 0)
include href hne

theorem P1.of_build (h : P1 (ofSource src) A) : P1 (ofBuild p) A :=
  fun pid c c' sg slot hr hs => h pid c c' sg slot (hr.of_build href hne) (hs.of_build href hne)

theorem P2.of_build (h : P2 (ofSource src) A) : P2 (ofBuild p) A :=
  fun pid c c' sg slot hr hs => h pid c c' sg slot (hr.of_build href hne) (hs.of_build href hne)

theorem P3.of_build (h : P3 (ofSource src) A) : P3 (ofBuild p) A :=
  fun pid c hr => h pid c (hr.of_build href hne)

theorem P5.of_build (h : P5 (ofSource src) A) : P5 (ofBuild p) A :=
  fun pid => ⟨fun c hr => (h pid).1 c (hr.of_build href hne),
    fun c c' sg slot hr hs => (h pid).2 c c' sg slot (hr.of_build href hne) (hs.of_build href hne)⟩

end

end FarmSafety
