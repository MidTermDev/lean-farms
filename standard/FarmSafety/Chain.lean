import Kit
import Spec.RefinesOn
import Spec.Layout
import Spec.Cpi

/-!
# Farm Safety Standard v1.2: the chain, and what a step is

The slots of the standard (`FarmSafety.Standard`) are statements about every sequence of things that can happen to
the accounts of a chain. This file says what those things are.

* A `Chain` gives every address an account: its owner, its lamports, its data length, its data bytes.
* `Step sem pid …`: one successful invocation of the program under test, with ANY instruction data, ANY list of
  accounts and ANY set of signers. The program is given as `sem`: the machines its runs are claimed of and what a
  run does to one, `ofBuild` for a build's instruction words, `ofSource` for a Lean source. The machine is one the
  runtime could have set up (`Machine`), its input shows the chain's accounts (`Loads`), and afterwards the chain
  holds what the run left in them (`Stores`). Nothing here names "the program's instructions": a hidden instruction or a magic input is a
  `Step` like any other.
* `Env pid …`: anything else, between two invocations: other programs, other transactions. What is assumed of
  them is exactly the three fields of `Env`.
* `Reach sem pid c`: `c` comes from a chain on which the program holds no data yet by steps of these two kinds.
-/

namespace FarmSafety

open LeanSVM Kit

/-- An address: 32 bytes. -/
abbrev Key := ByteArray

/-- An account's owner, its lamports, its data length, and its data (byte `i` for `i` below the length; the bytes
past the length mean nothing). -/
structure Account where
  owner : Key
  len : UInt64
  data : UInt64 → UInt8
  lamports : UInt64 := 0

namespace Account

def u8 (a : Account) (o : UInt64) : UInt8 := a.data o
def u32 (a : Account) (o : UInt64) : UInt32 := ({ mem := a.data } : SvmState).readU32 o
def u64 (a : Account) (o : UInt64) : UInt64 := ({ mem := a.data } : SvmState).readU64 o
/-- The 32 bytes at offset `o`, as an address. -/
def key (a : Account) (o : UInt64) : Key := bytesAt a.data o 32

/-- The same account but perhaps for its lamports: owner, length, and every byte below the length. -/
def Same (a b : Account) : Prop := a.owner = b.owner ∧ a.len = b.len ∧ ∀ i : UInt64, i < a.len → a.data i = b.data i

/-- All data bytes zero. -/
def Zero (a : Account) : Prop := ∀ i : UInt64, i < a.len → a.data i = 0

end Account

abbrev Chain := Key → Account

/-! ## SPL Token accounts, read from their bytes -/

/-- The SPL Token program's id (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`). -/
def tokenProgramId : Key := ⟨#[6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180,
  133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169]⟩

/-- An initialized SPL Token account: owned by the token program, 165 bytes, state byte not 0. -/
def IsToken (a : Account) : Prop := a.owner = tokenProgramId ∧ a.len = 165 ∧ a.u8 108 ≠ 0

def tokenMint (a : Account) : Key := a.key 0
def tokenOwner (a : Account) : Key := a.key 32
def tokenAmount (a : Account) : Nat := (a.u64 64).toNat

/-- `k` is an address derived from the program `pid` by some seeds: no key pair signs for it, only `pid` can. -/
def IsPda (pid k : Key) : Prop := ∃ seeds : List ByteArray, createProgramAddress seeds pid = some k

/-- A token account the program holds: its token owner is an address derived from the program. Only the program
can sign for it. -/
def Held (pid : Key) (a : Account) : Prop := IsToken a ∧ IsPda pid (tokenOwner a)

/-- A token account the program holds that has no delegate and no close authority: nobody but the program can
take from it, close it or give it away. -/
def Sealed (pid : Key) (a : Account) : Prop := IsToken a ∧ IsPda pid (tokenOwner a) ∧ a.u32 72 = 0 ∧ a.u32 129 = 0

theorem Sealed.held {pid : Key} {a : Account} (h : Sealed pid a) : Held pid a := ⟨h.1, h.2.1⟩

/-! ## The input of an invocation, as the runtime lays it out -/

/-- How many accounts the instruction names. -/
def count (s : SvmState) : Nat := (s.readU64 0x400000000).toNat
/-- Where the `i`-th account's entry begins. -/
def entry (s : SvmState) (i : Nat) : UInt64 := Spec.skipV s 0x400000008 i
/-- The `i`-th entry is an account in full (not a repeat of an earlier one). -/
def Full (s : SvmState) (i : Nat) : Prop := i < count s ∧ s.readU8 (entry s i) = 0xFF
/-- The address of the account whose entry is at `a`. -/
def keyAt (s : SvmState) (a : UInt64) : Key := bytesAt s.mem (a + 8) 32
/-- The account whose entry is at `a`, as the memory shows it. -/
def view (s : SvmState) (a : UInt64) : Account :=
  ⟨bytesAt s.mem (a + 40) 32, s.readU64 (a + 80), fun i => s.mem (a + 88 + i), s.readU64 (a + 72)⟩
/-- `k` signed: an account in full with that address has its signer flag set. -/
def Signed (s : SvmState) (k : Key) : Prop := ∃ i, Full s i ∧ s.readU8 (entry s i + 1) ≠ 0 ∧ keyAt s (entry s i) = k
/-- Where the instruction data begins, and its length. -/
def dataPtr (s : SvmState) : UInt64 := entry s (count s) + 8
def dataLen (s : SvmState) : UInt64 := s.readU64 (entry s (count s))
/-- The id the program runs under (the runtime puts it after the instruction data). -/
def programId (s : SvmState) : Key := bytesAt s.mem (dataPtr s + dataLen s) 32

/-- A machine the runtime could have set up for an invocation of the program `pid`. What is assumed:

* `laid`: the input is laid out as the runtime serializes it (the kit's `InputLaidOut`);
* `stack`: the stack is where the loader puts it;
* `program`: the program id is `pid`;
* `distinct`: two accounts in full have different addresses (the runtime writes a repeat as a repeat);
* `token`: a `TransferChecked` call of SPL Token that succeeds made its checks and moved exactly the amount
  (the kit's `TransferCheckedSpec`); nothing is assumed of any other call;
* `signers`: a call succeeds only if every account it asks to sign signed this invocation or is derived from the
  seeds passed with `pid` (the kit's `AgaveSigners`);
* `keysHeld`: no signer of this invocation is an address derived from `pid` (no key pair signs for one; only
  `pid` itself could pass one on, by calling itself with seeds). -/
structure Machine (s : SvmState) (pid : Key) : Prop where
  laid : Spec.InputLaidOut s
  stack : s.stackSp = 0x200001000
  program : programId s = pid
  distinct : ∀ i j, Full s i → Full s j → keyAt s (entry s i) = keyAt s (entry s j) → i = j
  token : TransferCheckedSpec s.cpiHandler tokenProgramKey
  signers : AgaveSigners s.cpiHandler (Signed s) pid
  keysHeld : ∀ k, Signed s k → ¬ IsPda pid k

/-- An initialized SPL Token account as a call names it: owned by the token program, 165 bytes, state
"initialized" (not frozen), not a native (wrapped SOL) account. -/
def TokenInfo (mem : Mem) (i : CpiAccountInfo) : Prop :=
  bytesAt mem i.ownerPtr 32 = tokenProgramId ∧ i.dataLen = 165 ∧ mem (i.dataPtr + 108) = 1 ∧
  ({ mem := mem } : SvmState).readU32 (i.dataPtr + 109) = 0

/-- An initialized SPL Token mint as a call names it. -/
def MintInfo (mem : Mem) (i : CpiAccountInfo) : Prop :=
  bytesAt mem i.ownerPtr 32 = tokenProgramId ∧ i.dataLen = 82 ∧ mem (i.dataPtr + 45) = 1

/-- **Assumed for P4 only**: the token program does not refuse a `TransferChecked` that meets its checks. A call
of SPL Token with opcode 12 and the four accounts `[source, mint, destination, authority]`, whose metas name those
accounts (source and destination writable, the authority signing), succeeds when: source and destination are
initialized, unfrozen, non-native token accounts of the mint, and two different accounts, both writable; the mint
is initialized and has the decimals given; the source's token owner is the authority; the source holds the amount
and the destination's balance does not overflow; and the authority signed the invocation or is derived from the
seeds passed with the program's id. (What the compute budget or the runtime's checks of the call's pointers
might refuse is not modelled.) -/
def TransferCheckedLive (h : Mem → CpiInvocation → UInt64 × Mem) (signed : Key → Prop) (pid : Key) : Prop :=
  ∀ (mem : Mem) (inv : CpiInvocation) (src mint dst auth : CpiAccountInfo),
    Kit.key { mem := mem } inv.progKeyPtr = tokenProgramKey → inv.dataLen = 10 → mem inv.dataPtr = 12 →
    inv.infos = [src, mint, dst, auth] →
    (decodeMetas mem inv.metasPtr inv.metasLen.toNat).map (fun m => (bytesAt mem m.keyPtr 32, m.isWritable, m.isSigner)) =
      [(bytesAt mem src.keyPtr 32, true, false), (bytesAt mem mint.keyPtr 32, false, false),
        (bytesAt mem dst.keyPtr 32, true, false), (bytesAt mem auth.keyPtr 32, false, true)] →
    src.isWritable = true → dst.isWritable = true →
    TokenInfo mem src → TokenInfo mem dst → MintInfo mem mint →
    bytesAt mem src.dataPtr 32 = bytesAt mem mint.keyPtr 32 → bytesAt mem dst.dataPtr 32 = bytesAt mem mint.keyPtr 32 →
    mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9) →
    bytesAt mem (src.dataPtr + 32) 32 = bytesAt mem auth.keyPtr 32 →
    bytesAt mem src.keyPtr 32 ≠ bytesAt mem dst.keyPtr 32 →
    (rd mem (inv.dataPtr + 1)).toNat ≤ (rd mem (src.dataPtr + 64)).toNat →
    (rd mem (dst.dataPtr + 64)).toNat + (rd mem (inv.dataPtr + 1)).toNat < 2 ^ 64 →
    (signed (bytesAt mem auth.keyPtr 32) ∨ Derived mem inv pid (bytesAt mem auth.keyPtr 32)) →
    (h mem inv).1 = 0

/-! ## Programs -/

/-- A program as the standard sees it: the machines its runs are claimed of (`on`), and what a successful run does
(`run s s'`: from the machine `s` it ends in `s'`). A step of the program is a run on a machine it is claimed of;
a slot that asks for a run to exist (P4) asks it of those machines only. -/
structure Sem where
  on : SvmState → Prop
  run : SvmState → SvmState → Prop

/-- A Lean source: its entrypoint, run on the input, succeeds. Claimed of every machine. -/
def ofSource (entrypoint : Ptr → SolanaM Unit) : Sem where
  on := fun _ => True
  run := fun s s' => entrypoint Spec.inputStart s = .ok () s'

/-- A build: its instruction words, run by the kit's sBPF semantics, exit with code 0. Claimed of machines that
have the build loaded (its constants in memory, the stack where the loader puts it) and whose call handler answers
from what a call contains (`CpiSeesContents`, the assumption under which the kit relates a build to its source). -/
def ofBuild (p : Spec.Prog) : Sem where
  on := fun s => Spec.Loaded p s ∧ Spec.CpiSeesContents s.cpiHandler
  run := fun s s' => ∃ fuel, Spec.run p fuel (Spec.start p s) = some (.exit 0 s')

/-! ## Steps -/

/-- The machine's input shows the chain: every account in full is the chain's account at its address. -/
def Loads (c : Chain) (s : SvmState) : Prop := ∀ i, Full s i → (c (keyAt s (entry s i))).Same (view s (entry s i))

/-- The chain after: the accounts of the input are as the run left them (none longer than Solana's 10 MiB: the
runtime refuses that), every other account is untouched. -/
def Stores (c : Chain) (s s' : SvmState) (c' : Chain) : Prop :=
  (∀ i, Full s i → (s'.readU64 (entry s i + 80)).toNat ≤ 10485760 ∧
    (c' (keyAt s (entry s i))).Same (view s' (entry s i))) ∧
  (∀ k, (∀ i, Full s i → keyAt s (entry s i) ≠ k) → c' k = c k)

/-- The lamports of the input's accounts: as the chain has them before, and as the run left them after. -/
def Lamports (c : Chain) (s s' : SvmState) (c' : Chain) : Prop :=
  ∀ i, Full s i → (c (keyAt s (entry s i))).lamports = s.readU64 (entry s i + 72) ∧
    (c' (keyAt s (entry s i))).lamports = s'.readU64 (entry s i + 72)

/-- One successful invocation of the program, signed by exactly the addresses `sg`, at clock slot `slot`, taking
the chain from `c` to `c'`. Any instruction data, any accounts. -/
def Step (sem : Sem) (pid : Key) (sg : Key → Prop) (slot : UInt64) (c c' : Chain) : Prop :=
  ∃ s s', Machine s pid ∧ (∀ k, sg k ↔ Signed s k) ∧ s.slot = slot ∧ Loads c s ∧ sem.on s ∧ sem.run s s' ∧
    Stores c s s' c' ∧ Lamports c s s' c'

/-- What everything else may do between two invocations of the program `pid`:

* `owned`: an account the program owns keeps its owner, its length and its data (only the owner writes them);
* `fresh`: an account that becomes the program's has all its data zero (the runtime lets an account change owner
  only so);
* `held`: a token account the program holds, with no delegate and no close authority, stays one, of the same mint
  and the same token owner, and its balance does not go down (the token program takes from an account, sets a
  delegate or a close authority, or closes it, only with the signature of its token owner, which only the program
  can give).

Lamports may change freely here: anyone can send lamports to any account. -/
structure Env (pid : Key) (c c' : Chain) : Prop where
  owned : ∀ k, (c k).owner = pid → (c' k).Same (c k)
  fresh : ∀ k, (c k).owner ≠ pid → (c' k).owner = pid → (c' k).Zero
  held : ∀ k, Sealed pid (c k) → Sealed pid (c' k) ∧ tokenMint (c' k) = tokenMint (c k) ∧
    tokenOwner (c' k) = tokenOwner (c k) ∧ tokenAmount (c k) ≤ tokenAmount (c' k)

/-- The chains that can come about: from one on which every account the program owns is still all zero (as before
its first instruction ever ran), by the program's steps and by anything else. -/
inductive Reach (sem : Sem) (pid : Key) : Chain → Prop
  | init (c : Chain) : (∀ k, (c k).owner = pid → (c k).Zero) → Reach sem pid c
  | step {c c' : Chain} {sg : Key → Prop} {slot : UInt64} : Reach sem pid c → Step sem pid sg slot c c' →
      Reach sem pid c'
  | env {c c' : Chain} : Reach sem pid c → Env pid c c' → Reach sem pid c'

/-! ## From a source to its build

A build proven to refine its source (the kit's `RefinesOn`, under `InputLaidOut` and `CpiSeesContents`) takes no
step its source does not take, provided the source never fails with code 0 (a build exits with one number; the
source's failures carry theirs). So what is proven of every step and every reachable chain of the source holds
of the build. -/

/-- The chain a run leaves is the same for two final machines that agree from the input region up. -/
theorem Stores.of_agree {c c' : Chain} {s s' t : SvmState} (hlaid : Spec.InputLaidOut s)
    (hmem : ∀ a, a ≥ Spec.inputStart → t.mem a = s'.mem a) (hst : Stores c s s' c') : Stores c s t c' := by
  refine ⟨fun i hi => ?_, hst.2⟩
  obtain ⟨hmax, h1, h2, h3⟩ := hst.1 i hi
  have hreg := (hlaid.2 i (Nat.le_of_lt hi.1)).1
  have hlo : 0x400000000 ≤ (entry s i).toNat := hreg.1
  have hhi : (entry s i).toNat + 2 ^ 24 < 2 ^ 64 := hreg.2
  have eqm : ∀ x : UInt64, (entry s i).toNat ≤ x.toNat → t.mem x = s'.mem x := fun x hx =>
    hmem x (UInt64.le_iff_toNat_le.mpr (by show (0x400000000 : UInt64).toNat ≤ x.toNat; simp; omega))
  have eb : bytesAt t.mem (entry s i + 40) 32 = bytesAt s'.mem (entry s i + 40) 32 :=
    bytesAt_congr fun j hj => eqm _ (by
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat']; simp; omega)
  have er : t.readU64 (entry s i + 80) = s'.readU64 (entry s i + 80) := readU64_congr fun k hk => eqm _ (by
    have := UInt64.lt_iff_toNat_lt.mp hk
    rw [UInt64.toNat_add, UInt64.toNat_add]; simp at this ⊢; omega)
  refine ⟨by rw [er]; exact hmax, ?_, ?_, fun j hj => ?_⟩
  · rw [h1]; exact eb.symm
  · rw [h2]; exact er.symm
  · rw [h3 j hj]
    have hj' : j.toNat < 10485760 := by
      have := UInt64.lt_iff_toNat_lt.mp hj
      rw [h2] at this
      exact Nat.lt_of_lt_of_le this hmax
    exact (eqm _ (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)).symm

theorem Step.of_build {p : Spec.Prog} {src : Ptr → SolanaM Unit}
    (href : Spec.RefinesOn (fun e => Spec.InputLaidOut e ∧ Spec.CpiSeesContents e.cpiHandler) p src)
    (hne : ∀ s c s', src Spec.inputStart s = .err c s' → c ≠ 0)
    {pid : Key} {sg : Key → Prop} {slot : UInt64} {c c' : Chain}
    (h : Step (ofBuild p) pid sg slot c c') : Step (ofSource src) pid sg slot c c' := by
  obtain ⟨s, s', hm, hsg, hslot, hl, ⟨hld, hsees⟩, ⟨fuel, hrun⟩, hst, hlam⟩ := h
  obtain ⟨hcode, hmem⟩ := href s s' fuel 0 hld ⟨hm.laid, hsees⟩ hrun
  cases hsrc : src Spec.inputStart s with
  | err code t =>
    simp only [SolanaM.runEntry, hsrc] at hcode
    exact absurd hcode (hne s code t hsrc)
  | ok u t =>
    simp only [SolanaM.runEntry, hsrc] at hmem
    refine ⟨s, t, hm, hsg, hslot, hl, trivial, hsrc, hst.of_agree hm.laid hmem, fun i hi => ⟨(hlam i hi).1, ?_⟩⟩
    rw [(hlam i hi).2]
    have reg : 0x400000000 ≤ (entry s i).toNat ∧ (entry s i).toNat + 2 ^ 24 < 2 ^ 64 :=
      (hm.laid.2 i (Nat.le_of_lt hi.1)).1
    obtain ⟨hlo, hhi⟩ := reg
    exact (readU64_congr fun k hk => hmem _ (UInt64.le_iff_toNat_le.mpr (by
      have := UInt64.lt_iff_toNat_lt.mp hk
      show (0x400000000 : UInt64).toNat ≤ _
      rw [UInt64.toNat_add, UInt64.toNat_add]; simp at this ⊢; omega))).symm

theorem Reach.of_build {p : Spec.Prog} {src : Ptr → SolanaM Unit}
    (href : Spec.RefinesOn (fun e => Spec.InputLaidOut e ∧ Spec.CpiSeesContents e.cpiHandler) p src)
    (hne : ∀ s c s', src Spec.inputStart s = .err c s' → c ≠ 0) {pid : Key} {c : Chain}
    (h : Reach (ofBuild p) pid c) : Reach (ofSource src) pid c := by
  induction h with
  | init c h0 => exact .init c h0
  | step _ hs ih => exact .step ih (Step.of_build href hne hs)
  | env _ he ih => exact .env ih he

end FarmSafety
