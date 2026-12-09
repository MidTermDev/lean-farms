import Bounty.FarmSafety.Chain

/-!
# Farm Safety Standard v1.4: the slots

Each slot `Pn sem A` is a statement about a whole program `sem` (`ofBuild` of a build's instruction words, or
`ofSource` of a Lean source) and an adapter `A`. Every slot speaks of EVERY step of the program: any instruction
data, any accounts, any signers, from any chain that can come about (`Reach`). The slots about custody speak of
EVERY token account the program holds (`Held`: a token account, of SPL Token or of Token-2022, whose token owner
is an address derived from the program), whether or not the adapter names it. `P6` says the program moves nothing else: no step changes
the lamports, the owner or the length of any account. `P7` says how rewards reach positions: through one figure
per farm, in proportion to stake.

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
  /-- How `owed` is made up (P7): a position's settled rewards and its mark, from its record; a farm's reward per
  staked unit at a clock slot and the scale that figure is in, from its record. -/
  settled : Account → Nat
  mark : Account → Nat
  perUnit : Account → UInt64 → Nat
  scale : Account → Nat
  /-- The instruction that returns a position's whole stake: its data, and which of its accounts (by index; the
  first `exitCount` are used) are the farm, the position, the position's owner, the token account the stake goes to,
  the stake vault, the stake mint, the vault's authority and the token program. -/
  exitData : List UInt8
  exitCount : Nat
  xFarm : Nat
  xPos : Nat
  xOwner : Nat
  xDest : Nat
  xVault : Nat
  xMint : Nat
  xAuth : Nat
  xToken : Nat
  /-- The reward state: byte ranges (offset, length) of a farm and of a position that an exit must not depend on. -/
  farmRewards : List (UInt64 × UInt64)
  posRewards : List (UInt64 × UInt64)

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

* every token account the program holds stays one it holds, of the same mint, and one without delegate and close
  authority (`Sealed`) stays without (no step gives one away, sets a delegate or a close authority on it, or
  closes it);
* whatever leaves a token account the program holds leaves against the claim of a position whose owner signed
  the step: that position's claim on that account goes down by at least as much;
* whatever the step takes from any other token account arrives, all of it, in a sealed token account the program
  holds, and either is added to the stake of a position of the signer whose farm's stake vault that account is, or is
  the funded amount of a farm this step opens whose reward vault that account is. -/
def P2 (sem : Sem) (A : Adapter) : Prop :=
  ∀ (pid : Key) (c c' : Chain) (sg : Key → Prop) (slot : UInt64), Reach sem pid c → Step sem pid sg slot c c' →
    (∀ v, Held pid (c v) → Held pid (c' v) ∧ tokenMint (c' v) = tokenMint (c v) ∧
      (Sealed pid (c v) → Sealed pid (c' v))) ∧
    (∀ v, Held pid (c v) → tokenAmount (c' v) < tokenAmount (c v) →
      ∃ p, IsPos A pid c p ∧ sg (ownerOf A c p) ∧
        (tokenAmount (c v) - tokenAmount (c' v)) + claimOn A c' slot v p ≤ claimOn A c slot v p) ∧
    (∀ t, IsToken (c t) → ¬ Held pid (c t) → tokenAmount (c' t) < tokenAmount (c t) →
      ∃ v, Sealed pid (c' v) ∧ tokenAmount (c' v) = tokenAmount (c v) + (tokenAmount (c t) - tokenAmount (c' t)) ∧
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
* The funding is real: the step that makes an account a farm leaves its `paid` at 0, its reward vault a sealed
  token account the program holds, and that vault's balance up by exactly its funded amount.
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
        A.paid (c' f) = 0 ∧ Sealed pid (c' (rewardVault A c' f)) ∧
        tokenAmount (c' (rewardVault A c' f)) = tokenAmount (c (rewardVault A c' f)) + A.funded (c' f)) ∧
      (∀ f, IsFarm A pid c f → A.paid (c f) ≤ A.paid (c' f)) ∧
      (∀ v, Held pid (c v) → tokenAmount (c' v) < tokenAmount (c v) →
        ∃ p, IsPos A pid c p ∧
          ((stakeVault A c (farmOf A c p) = v ∧
              stakeOf A c p = stakeOf A c' p + (tokenAmount (c v) - tokenAmount (c' v))) ∨
           (rewardVault A c (farmOf A c p) = v ∧
              A.paid (c' (farmOf A c p)) = A.paid (c (farmOf A c p)) + (tokenAmount (c v) - tokenAmount (c' v))))))

/-- **P6, nothing else is moved.** In every step of the program, on any input: no account's lamports change, no
account's owner changes, and no account's data length changes.

The model assumes nothing of a call to any program but `TransferChecked` of SPL Token, and of Token-2022 on a
mint whose extensions are all on the standard's allow-list (`Mint2022Ok`). Not of the System program, not of any
other instruction of a token program, and not of a Token-2022 transfer of any other mint (one with a transfer
fee, a hook, a permanent delegate, or any extension outside the list): such a call may change the lamports of
every account it is given writable. So a program that makes one with a writable account cannot have this slot,
and a program that has it moves value in one way only: `TransferChecked` between token accounts, of mints that
move exactly what is asked. It holds no SOL it can move, and no token of a mint outside the list. -/
def P6 (sem : Sem) (_A : Adapter) : Prop :=
  ∀ (pid : Key) (c c' : Chain) (sg : Key → Prop) (slot : UInt64), Reach sem pid c → Step sem pid sg slot c c' →
    ∀ k, (c' k).lamports = (c k).lamports ∧ (c' k).owner = (c k).owner ∧ (c' k).len = (c k).len

/-- **P7, rewards per staked unit.**

* The form: what a position is owed is its settled rewards plus its stake times the rise, since its mark, of ONE
  figure of its farm (the reward per staked unit at that slot), divided by the farm's scale and rounded down. Every
  position of a farm is measured against the same figure: rewards accrue to stakes in proportion, each rounded in
  the vault's favour.
* In every step, a position that was there before either keeps its farm, its stake, its mark and its settled
  rewards, or is owed at that slot no more than before. So no step rewrites a position's record in its favour.
* A position that a step brings into being is owed nothing at that slot.

With P1 (nobody's record is rewritten against them) and P3 (no stake without tokens behind it), this leaves one
way for rewards to reach a position: through the farm's one figure, in proportion to stake. How fast that figure
rises, and when, is bounded by P5 and otherwise not fixed by this slot. -/
def P7 (sem : Sem) (A : Adapter) : Prop :=
  (∀ (f p : Account) (slot : UInt64),
    A.owed f p slot = A.settled p + (p.u64 A.posAmountAt).toNat * (A.perUnit f slot - A.mark p) / A.scale f) ∧
  ∀ (pid : Key) (c c' : Chain) (sg : Key → Prop) (slot : UInt64), Reach sem pid c → Step sem pid sg slot c c' →
    (∀ p, IsPos A pid c p → IsPos A pid c' p →
      (farmOf A c' p = farmOf A c p ∧ stakeOf A c' p = stakeOf A c p ∧ A.mark (c' p) = A.mark (c p) ∧
        A.settled (c' p) = A.settled (c p)) ∨
      owedTo A c' slot p ≤ owedTo A c slot p) ∧
    (∀ p, ¬ IsPos A pid c p → IsPos A pid c' p → owedTo A c' slot p = 0)

/-! ## P4 -/

/-- `a` is `b` but for the data bytes in the ranges `rs` (offset, length), which may hold anything. -/
def Except (a b : Account) (rs : List (UInt64 × UInt64)) : Prop :=
  a.owner = b.owner ∧ a.len = b.len ∧
  ∀ i : UInt64, i < a.len → (∀ r ∈ rs, i.toNat < r.1.toNat ∨ r.1.toNat + r.2.toNat ≤ i.toNat) → a.data i = b.data i

/-- A tagged position record of the program (whatever its farm). -/
def IsPosTagged (A : Adapter) (pid : Key) (c : Chain) (p : Key) : Prop :=
  (c p).owner = pid ∧ (c p).len = A.posLen ∧ (c p).u64 0 = A.posTag

/-- `c₂` is `c` with the reward state of every farm and every position replaced by anything at all. -/
def SameButRewards (A : Adapter) (pid : Key) (c c₂ : Chain) : Prop :=
  ∀ k, (IsFarm A pid c k → Except (c₂ k) (c k) A.farmRewards) ∧
    (IsPosTagged A pid c k → Except (c₂ k) (c k) A.posRewards) ∧
    (¬ IsFarm A pid c k → ¬ IsPosTagged A pid c k → c₂ k = c k)

/-- The machine `s` holds an exit of the position `p` to the token account `d`, as the adapter lays the
instruction out: the instruction data; the position, its farm, its owner (who signed), the farm's stake vault, the
vault's mint, the vault's token owner as authority, the vault's token program; `d` an initialized, unfrozen,
non-native token account of the vault's program and mint, without extensions that could refuse a transfer
(`Plain`), that can hold the stake more; the vault unfrozen, non-native and `Plain`; the mint an initialized mint of
the vault's program, under Token-2022 laid out as a mint and with allowed extensions only; farm, position, vault
and `d` writable. -/
structure ExitCall (A : Adapter) (pid : Key) (c : Chain) (s : SvmState) (p d : Key) : Prop where
  full : ∀ i < A.exitCount, Full s i
  roles : A.xFarm < A.exitCount ∧ A.xPos < A.exitCount ∧ A.xOwner < A.exitCount ∧ A.xDest < A.exitCount ∧
    A.xVault < A.exitCount ∧ A.xMint < A.exitCount ∧ A.xAuth < A.exitCount ∧ A.xToken < A.exitCount
  dataLen : (dataLen s).toNat = A.exitData.length
  data : ∀ i (hi : i < A.exitData.length), s.mem (dataPtr s + i.toUInt64) = A.exitData[i]
  pos : keyAt s (entry s A.xPos) = p ∧ IsPos A pid c p
  farm : keyAt s (entry s A.xFarm) = farmOf A c p
  owner : keyAt s (entry s A.xOwner) = ownerOf A c p ∧ s.readU8 (entry s A.xOwner + 1) ≠ 0
  vault : keyAt s (entry s A.xVault) = stakeVault A c (farmOf A c p)
  dest : keyAt s (entry s A.xDest) = d
  mint : keyAt s (entry s A.xMint) = tokenMint (c (stakeVault A c (farmOf A c p)))
  auth : keyAt s (entry s A.xAuth) = tokenOwner (c (stakeVault A c (farmOf A c p)))
  token : keyAt s (entry s A.xToken) = (c (stakeVault A c (farmOf A c p))).owner
  writable : s.readU8 (entry s A.xFarm + 2) ≠ 0 ∧ s.readU8 (entry s A.xPos + 2) ≠ 0 ∧
    s.readU8 (entry s A.xVault + 2) ≠ 0 ∧ s.readU8 (entry s A.xDest + 2) ≠ 0
  destToken : (c d).owner = (c (stakeVault A c (farmOf A c p))).owner ∧
    Plain ((c d).owner = token2022ProgramId) (c d).data (c d).len ∧ (c d).u8 108 = 1 ∧ (c d).u32 109 = 0 ∧
    tokenMint (c d) = tokenMint (c (stakeVault A c (farmOf A c p))) ∧
    tokenAmount (c d) + stakeOf A c p < 2 ^ 64
  vaultLive : Plain ((c (stakeVault A c (farmOf A c p))).owner = token2022ProgramId)
      (c (stakeVault A c (farmOf A c p))).data (c (stakeVault A c (farmOf A c p))).len ∧
    (c (stakeVault A c (farmOf A c p))).u8 108 = 1 ∧ (c (stakeVault A c (farmOf A c p))).u32 109 = 0
  mintLive : (c (tokenMint (c (stakeVault A c (farmOf A c p))))).owner = (c (stakeVault A c (farmOf A c p))).owner ∧
    (c (tokenMint (c (stakeVault A c (farmOf A c p))))).u8 45 = 1 ∧
    (((c (stakeVault A c (farmOf A c p))).owner = tokenProgramId ∧
        (c (tokenMint (c (stakeVault A c (farmOf A c p))))).len = 82) ∨
     ((c (stakeVault A c (farmOf A c p))).owner = token2022ProgramId ∧
        MintLayout2022 (c (tokenMint (c (stakeVault A c (farmOf A c p))))).data
          (c (tokenMint (c (stakeVault A c (farmOf A c p))))).len ∧
        Mint2022Ok (c (tokenMint (c (stakeVault A c (farmOf A c p))))).data
          (c (tokenMint (c (stakeVault A c (farmOf A c p))))).len))

/-- **P4, exit.** Take any chain that can come about, and replace the reward state of every farm and every
position by anything at all. On any machine that holds an exit of a position, signed by its owner, to a token
account that can receive the stake, with a token program that does not refuse a transfer meeting its checks
(`TransferCheckedLive`): the program succeeds, and afterwards the position's stake is 0 and the token account
holds the whole stake more.

So the principal comes back whatever the reward state is: no value of it, reachable or not, can make an exit
fail. The machine is one the program's runs are claimed of (`sem.on`: any machine for a source; for a build, one
that has the build loaded and whose call handler answers from what a call contains), and the chains are the ones
that program itself reaches. This slot asks that a run exists; of a build that needs the build to reach an exit,
which the kit's refinement does not give (`P4.of_build` says what is needed). -/
def P4 (sem : Sem) (A : Adapter) : Prop :=
  ∀ (pid : Key) (c : Chain), Reach sem pid c → ∀ c₂, SameButRewards A pid c c₂ →
    ∀ (s : SvmState) (p d : Key), Machine s pid → sem.on s → Loads c₂ s →
      TransferCheckedLive s.cpiHandler (Signed s) pid → ExitCall A pid c₂ s p d →
      ∃ s', sem.run s s' ∧ ∀ c', Stores c₂ s s' c' →
        stakeOf A c' p = 0 ∧ tokenAmount (c' d) = tokenAmount (c₂ d) + stakeOf A c₂ p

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

theorem P6.of_build (h : P6 (ofSource src) A) : P6 (ofBuild p) A :=
  fun pid c c' sg slot hr hs => h pid c c' sg slot (hr.of_build href hne) (hs.of_build href hne)

theorem P7.of_build (h : P7 (ofSource src) A) : P7 (ofBuild p) A :=
  ⟨h.1, fun pid c c' sg slot hr hs => h.2 pid c c' sg slot (hr.of_build href hne) (hs.of_build href hne)⟩

end

/-- **P4 from a source to its build.** Besides P4 of the source, three things about the build, for a class `Q` of
inputs that holds every exit call of the adapter (`hQ`):

* `hreach`: every chain the build reaches the source reaches (`Reach.of_build` gives it from the refinement of the
  whole build, exit code 0, and a source that never fails with code 0: what the other slots need anyway);
* `hterm`: on every input of the class the build's run reaches an exit, with whatever code. This is the forward
  result, which no refinement gives;
* `href`: on the class the build refines its source, failure exits included (the build's exit code is the
  source's, which P4 of the source shows is success).

Without `hreach` what follows is P4 over the chains the source reaches only, which says nothing of a build that
reaches a chain its source does not: that is not the slot. -/
theorem P4.of_build {p : Spec.Prog} {src : Ptr → SolanaM Unit} {A : Adapter} {Q : SvmState → Prop}
    (hreach : ∀ pid c, Reach (ofBuild p) pid c → Reach (ofSource src) pid c)
    (hQ : ∀ pid c s q d, Machine s pid → ExitCall A pid c s q d → Q s)
    (hterm : ∀ s, Spec.Loaded p s → Spec.InputLaidOut s → Spec.CpiSeesContents s.cpiHandler → Q s →
      ∃ fuel r e, Spec.run p fuel (Spec.start p s) = some (.exit r e))
    (href : Spec.RefinesOn (fun e => Spec.InputLaidOut e ∧ Spec.CpiSeesContents e.cpiHandler ∧ Q e) p src)
    (h : P4 (ofSource src) A) : P4 (ofBuild p) A := by
  intro pid c hr c₂ hsame s q d hm hon hload hlive hcall
  obtain ⟨hld, hsees⟩ := hon
  obtain ⟨t, hsrc, hpost⟩ := h pid c (hreach pid c hr) c₂ hsame s q d hm trivial hload hlive hcall
  have hq := hQ pid c₂ s q d hm hcall
  obtain ⟨fuel, r, e, hrun⟩ := hterm s hld hm.laid hsees hq
  obtain ⟨hcode, hmem⟩ := href s e fuel r hld ⟨hm.laid, hsees, hq⟩ hrun
  have hsrc' : src Spec.inputStart s = .ok () t := hsrc
  simp only [SolanaM.runEntry, hsrc'] at hcode hmem
  subst hcode
  exact ⟨e, ⟨fuel, hrun⟩, fun c' hst => hpost c' (hst.of_agree hm.laid hmem)⟩

end FarmSafety
