import LeanFarms.Exit

/-!
# The hypotheses can be met

Theorems with hypotheses nothing satisfies say nothing. This file shows what can be shown cheaply:

* `layout_example`: the layout the instruction theorems assume holds at the addresses the runtime uses;
* `machine_example`: a machine meets every assumption of `FarmSafety.Machine`;
* `model_spec`, `model_signers`, `model_live`: one call handler meets the three assumptions made of the token
  program and the runtime together (`TransferCheckedSpec`, `AgaveSigners`, `TransferCheckedLive`): it accepts
  exactly the transfers that meet the checks and moves exactly the amount;
* `step_source_iff`, `p4_source_iff`: for a source, a step and slot P4 of the standard v1.2 are what v1.1 wrote
  (nothing is assumed of the machine beyond `Machine`);
* `round_up_breaks`: the rounding matters: with the accumulator rounded up instead of down, the lemma that rewards
  handed out stay within what the schedule released is false.

A concrete machine on which a whole instruction runs to success under these assumptions (a witness that `Step`
is inhabited) is in `LeanFarms/Witness.lean`: a successful Open, with this file's `tokenModel` as the token program.
-/

namespace LeanFarms

open LeanSVM Kit LeanSVM.CPI FarmSafety

/-- The layout the instruction theorems ask for, where the runtime puts eight accounts with at most 165 bytes of
data each: the first at `0x400000008`, each next one 10,504 bytes on; the stack at `0x200001000`. -/
theorem layout_example : Layout { mem := fun _ => 0 } 0x400000008 (0x400000008 + 10504) (0x400000008 + 2 * 10504)
    (0x400000008 + 3 * 10504) (0x400000008 + 4 * 10504) (0x400000008 + 5 * 10504) (0x400000008 + 6 * 10504)
    (0x400000008 + 7 * 10504) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_⟩ <;> exact UInt64.le_iff_toNat_le.mpr (by show (0 : UInt64).toNat ≤ _; decide)

theorem one_ne : (1 : UInt64) ≠ 0 := by decide

/-- A machine with no accounts and a call handler that refuses every call. -/
def emptyMachine : SvmState := { mem := fun _ => 0, cpiHandler := fun mem _ => (1, mem) }

/-- Every assumption of `Machine` holds of it (for the program id its memory shows). -/
theorem machine_example : Machine emptyMachine (programId emptyMachine) := by
  have hc : count emptyMachine = 0 := rfl
  have nf : ∀ i, ¬ Full emptyMachine i := fun i h => by have := h.1; rw [hc] at this; omega
  refine ⟨⟨fun h => by rw [show (emptyMachine.readU64 0x400000000).toNat = 0 from rfl] at h; omega, fun k hk => ?_⟩, rfl, rfl,
    fun i _ hi => absurd hi (nf i), ?_, ?_, fun k ⟨i, hi, _⟩ => absurd hi (nf i)⟩
  · have : k = 0 := by rw [show (emptyMachine.readU64 0x400000000).toNat = 0 from rfl] at hk; omega
    subst this
    exact ⟨⟨by decide, by decide⟩, fun h => by rw [show (emptyMachine.readU64 0x400000000).toNat = 0 from rfl] at h; omega⟩
  · intro mem inv src mint dst auth rest _ _ _ _ _ h0
    exact absurd (h0 : (1 : UInt64) = 0) one_ne
  · intro mem inv h0
    exact absurd (h0 : (1 : UInt64) = 0) one_ne

/-! ## A token program that meets all three assumptions -/

/-- The checks of a `TransferChecked` (those of `TransferCheckedLive`). -/
def Accepts (signed : Key → Prop) (pid : Key) (mem : Mem) (inv : CpiInvocation) (src mint dst auth : CpiAccountInfo) :
    Prop :=
  Kit.key { mem := mem } inv.progKeyPtr = tokenProgramKey ∧ inv.dataLen = 10 ∧ mem inv.dataPtr = 12 ∧
  (decodeMetas mem inv.metasPtr inv.metasLen.toNat).map (fun m => (bytesAt mem m.keyPtr 32, m.isWritable, m.isSigner)) =
    [(bytesAt mem src.keyPtr 32, true, false), (bytesAt mem mint.keyPtr 32, false, false),
      (bytesAt mem dst.keyPtr 32, true, false), (bytesAt mem auth.keyPtr 32, false, true)] ∧
  src.isWritable = true ∧ dst.isWritable = true ∧ TokenInfo mem src ∧ TokenInfo mem dst ∧ MintInfo mem mint ∧
  bytesAt mem src.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧ bytesAt mem dst.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧
  mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9) ∧
  bytesAt mem (src.dataPtr + 32) 32 = bytesAt mem auth.keyPtr 32 ∧
  bytesAt mem src.keyPtr 32 ≠ bytesAt mem dst.keyPtr 32 ∧
  (rd mem (inv.dataPtr + 1)).toNat ≤ (rd mem (src.dataPtr + 64)).toNat ∧
  (rd mem (dst.dataPtr + 64)).toNat + (rd mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
  (signed (bytesAt mem auth.keyPtr 32) ∨ Derived mem inv pid (bytesAt mem auth.keyPtr 32))

open Classical in
/-- A call handler that lets through exactly the transfers that meet the checks, moving exactly the amount, and
refuses every other call. -/
noncomputable def tokenModel (signed : Key → Prop) (pid : Key) : Mem → CpiInvocation → UInt64 × Mem := fun mem inv =>
  match inv.infos with
  | [src, mint, dst, auth] =>
    if Accepts signed pid mem inv src mint dst auth then
      (0, ((({ mem := mem } : SvmState).writeU64 (src.dataPtr + 64)
        (rd mem (src.dataPtr + 64) - rd mem (inv.dataPtr + 1))).writeU64 (dst.dataPtr + 64)
        (rd mem (dst.dataPtr + 64) + rd mem (inv.dataPtr + 1))).mem)
    else (1, mem)
  | _ => (1, mem)

theorem model_spec (signed : Key → Prop) (pid : Key) : TransferCheckedSpec (tokenModel signed pid) tokenProgramKey := by
  intro mem inv src mint dst auth rest _ _ _ hinfos _ h0
  unfold tokenModel at h0 ⊢
  rw [hinfos] at h0 ⊢
  cases rest with
  | cons a l => exact absurd (h0 : (1 : UInt64) = 0) one_ne
  | nil =>
    simp only at h0 ⊢
    split at h0
    · rename_i hacc
      rw [if_pos hacc]
      obtain ⟨-, -, -, -, w1, w2, t1, t2, -, m1, m2, hdec, hown, -, hle, hov, -⟩ := hacc
      exact ⟨m1, m2, hown, hdec, w1, w2, by rw [t1.2.1]; decide, by rw [t2.2.1]; decide, hle, hov, rfl⟩
    · exact absurd (h0 : (1 : UInt64) = 0) one_ne

theorem model_signers (signed : Key → Prop) (pid : Key) : AgaveSigners (tokenModel signed pid) signed pid := by
  intro mem inv h0 k hk
  unfold tokenModel at h0
  split at h0
  · rename_i src mint dst auth _
    split at h0
    · rename_i hacc
      obtain ⟨-, -, -, hmetas, -, -, -, -, -, -, -, -, -, -, -, -, hsig⟩ := hacc
      unfold signerKeys at hk
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
      obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
      have : (bytesAt mem m.keyPtr 32, m.isWritable, m.isSigner) ∈
          (decodeMetas mem inv.metasPtr inv.metasLen.toNat).map
            (fun m => (bytesAt mem m.keyPtr 32, m.isWritable, m.isSigner)) := List.mem_map.mpr ⟨m, hm1, rfl⟩
      rw [hmetas, hm2] at this
      simp only [List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or, List.not_mem_nil, or_false,
        and_true] at this
      rw [this.1]; exact hsig
    · exact absurd (h0 : (1 : UInt64) = 0) one_ne
  · exact absurd (h0 : (1 : UInt64) = 0) one_ne

theorem model_live (signed : Key → Prop) (pid : Key) : TransferCheckedLive (tokenModel signed pid) signed pid := by
  intro mem inv src mint dst auth h1 h2 h3 hinfos h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  unfold tokenModel
  rw [hinfos]
  simp only
  rw [if_pos ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩]

/-! ## The rounding matters -/

/-- With `acc` rounded up (`⌈r * scale / total⌉` instead of `⌊r * scale / total⌋`), stakers holding the whole total
would together be handed more than was released: the bound `accrueSpec_budget` rests on fails. -/
theorem round_up_breaks : ¬ ∀ r scale total : Nat, 0 < total → (r * scale + total - 1) / total * total ≤ scale * r :=
  fun h => absurd (h 1 1 2 (by decide)) (by decide)

/-- For a source, a step is what the standard v1.1 called one: the machine `sem.on` adds nothing. -/
theorem step_source_iff (e : Ptr → SolanaM Unit) (pid : Key) (sg : Key → Prop) (slot : UInt64) (c c' : Chain) :
    Step (ofSource e) pid sg slot c c' ↔
      ∃ s s', Machine s pid ∧ (∀ k, sg k ↔ Signed s k) ∧ s.slot = slot ∧ Loads c s ∧
        e Spec.inputStart s = .ok () s' ∧ Stores c s s' c' ∧ Lamports c s s' c' :=
  ⟨fun ⟨s, s', hm, hsg, hslot, hl, _, hrun, hst, hlam⟩ => ⟨s, s', hm, hsg, hslot, hl, hrun, hst, hlam⟩,
    fun ⟨s, s', hm, hsg, hslot, hl, hrun, hst, hlam⟩ => ⟨s, s', hm, hsg, hslot, hl, trivial, hrun, hst, hlam⟩⟩

/-- For a source, slot P4 is the statement of the standard v1.1: on every machine, with no assumption added. -/
theorem p4_source_iff (e : Ptr → SolanaM Unit) (A : Adapter) :
    P4 (ofSource e) A ↔
      ∀ (pid : Key) (c : Chain), Reach (ofSource e) pid c → ∀ c₂, SameButRewards A pid c c₂ →
        ∀ (s : SvmState) (p d : Key), Machine s pid → Loads c₂ s →
          TransferCheckedLive s.cpiHandler (Signed s) pid → ExitCall A pid c₂ s p d →
          ∃ s', e Spec.inputStart s = .ok () s' ∧ ∀ c', Stores c₂ s s' c' →
            stakeOf A c' p = 0 ∧ tokenAmount (c' d) = tokenAmount (c₂ d) + stakeOf A c₂ p :=
  ⟨fun h pid c hr c₂ hs s p d hm hl hlive hc => h pid c hr c₂ hs s p d hm trivial hl hlive hc,
    fun h pid c hr c₂ hs s p d hm _ hl hlive hc => h pid c hr c₂ hs s p d hm hl hlive hc⟩

end LeanFarms
