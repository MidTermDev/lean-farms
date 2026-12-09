import LeanFarms.Exit

/-!
# The hypotheses can be met

Theorems with hypotheses nothing satisfies say nothing. This file shows what can be shown cheaply:

* `layout_example`: the layout the instruction theorems assume holds at the addresses the runtime uses;
* `machine_example`: a machine meets every assumption of `FarmSafety.Machine`;
* `model_spec`, `model_spec2022`, `model_signers`, `model_live`: one call handler meets the four assumptions made
  of the token programs and the runtime together (`TransferCheckedSpec`, `TransferChecked2022Spec`, `AgaveSigners`,
  `TransferCheckedLive`): it accepts exactly the transfers that meet the checks, of SPL Token or of Token-2022, and
  moves exactly the amount;
* `lean_mint_allowed`, `fee_mint_refused`, `lean_mint_checked`: the standard's allow-list on real bytes: the
  mainnet mint account of $LEAN (Token-2022, extensions 18 and 19) is allowed, and the program's own check accepts
  it under Token-2022; a mint with a transfer fee is not allowed;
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
    ?_, ?_, ?_, ?_⟩ <;> exact UInt64.le_iff_toNat_le.mpr (by show (0 : UInt64).toNat ≤ _; decide)

theorem one_ne : (1 : UInt64) ≠ 0 := by decide

/-- A machine with no accounts and a call handler that refuses every call. -/
def emptyMachine : SvmState := { mem := fun _ => 0, cpiHandler := fun mem _ => (1, mem) }

/-- Every assumption of `Machine` holds of it (for the program id its memory shows). -/
theorem machine_example : Machine emptyMachine (programId emptyMachine) := by
  have hc : count emptyMachine = 0 := rfl
  have nf : ∀ i, ¬ Full emptyMachine i := fun i h => by have := h.1; rw [hc] at this; omega
  refine ⟨⟨fun h => by rw [show (emptyMachine.readU64 0x400000000).toNat = 0 from rfl] at h; omega, fun k hk => ?_⟩, rfl, rfl,
    fun i _ hi => absurd hi (nf i), ?_, ?_, ?_, fun k ⟨i, hi, _⟩ => absurd hi (nf i)⟩
  · have : k = 0 := by rw [show (emptyMachine.readU64 0x400000000).toNat = 0 from rfl] at hk; omega
    subst this
    exact ⟨⟨by decide, by decide⟩, fun h => by rw [show (emptyMachine.readU64 0x400000000).toNat = 0 from rfl] at h; omega⟩
  · intro mem inv src mint dst auth rest _ _ _ _ _ h0
    exact absurd (h0 : (1 : UInt64) = 0) one_ne
  · intro mem inv src mint dst auth rest _ _ _ _ _ h0
    exact absurd (h0 : (1 : UInt64) = 0) one_ne
  · intro mem inv h0
    exact absurd (h0 : (1 : UInt64) = 0) one_ne

/-! ## A token program that meets all three assumptions -/

/-- The checks of a `TransferChecked` (those of `TransferCheckedLive`), of the token program the call names. -/
def Accepts (signed : Key → Prop) (pid : Key) (mem : Mem) (inv : CpiInvocation) (src mint dst auth : CpiAccountInfo) :
    Prop :=
  IsTokenProgram (bytesAt mem inv.progKeyPtr 32) ∧ inv.dataLen = 10 ∧ mem inv.dataPtr = 12 ∧
  InInput src ∧ InInput mint ∧ InInput dst ∧ InInput auth ∧
  (decodeMetas mem inv.metasPtr inv.metasLen.toNat).map (fun m => (bytesAt mem m.keyPtr 32, m.isWritable, m.isSigner)) =
    [(bytesAt mem src.keyPtr 32, true, false), (bytesAt mem mint.keyPtr 32, false, false),
      (bytesAt mem dst.keyPtr 32, true, false), (bytesAt mem auth.keyPtr 32, false, true)] ∧
  src.isWritable = true ∧ dst.isWritable = true ∧ TokenInfo (bytesAt mem inv.progKeyPtr 32) mem src ∧
  TokenInfo (bytesAt mem inv.progKeyPtr 32) mem dst ∧ MintInfo (bytesAt mem inv.progKeyPtr 32) mem mint ∧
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

/-- A call the model lets through did what `TransferCheckedDone` says, whatever program and mint it named. -/
theorem model_done (signed : Key → Prop) (pid : Key) {mem : Mem} {inv : CpiInvocation} {src mint dst auth : CpiAccountInfo}
    {rest : List CpiAccountInfo} (hinfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (h0 : (tokenModel signed pid mem inv).1 = 0) :
    TransferCheckedDone mem inv src mint dst auth (tokenModel signed pid mem inv).2 := by
  unfold tokenModel at h0 ⊢
  rw [hinfos] at h0 ⊢
  cases rest with
  | cons a l => exact absurd (h0 : (1 : UInt64) = 0) one_ne
  | nil =>
    simp only at h0 ⊢
    split at h0
    · rename_i hacc
      rw [if_pos hacc]
      obtain ⟨-, -, -, -, -, -, -, -, w1, w2, t1, t2, -, m1, m2, hdec, hown, -, hle, hov, -⟩ := hacc
      exact ⟨m1, m2, hown, hdec, w1, w2, UInt64.le_iff_toNat_le.mpr (Plain.le t1.2.1).1,
        UInt64.le_iff_toNat_le.mpr (Plain.le t2.2.1).1, hle, hov, rfl⟩
    · exact absurd (h0 : (1 : UInt64) = 0) one_ne

theorem model_spec (signed : Key → Prop) (pid : Key) : TransferCheckedSpec (tokenModel signed pid) tokenProgramKey :=
  fun _ _ _ _ _ _ _ _ _ _ hinfos _ h0 => model_done signed pid hinfos h0

/-- The same handler meets the assumption made of Token-2022. -/
theorem model_spec2022 (signed : Key → Prop) (pid : Key) : TransferChecked2022Spec (tokenModel signed pid) :=
  fun _ _ _ _ _ _ _ _ _ _ hinfos _ h0 => model_done signed pid hinfos h0

theorem model_signers (signed : Key → Prop) (pid : Key) : AgaveSigners (tokenModel signed pid) signed pid := by
  intro mem inv h0 k hk
  unfold tokenModel at h0
  split at h0
  · rename_i src mint dst auth _
    split at h0
    · rename_i hacc
      obtain ⟨-, -, -, -, -, -, -, hmetas, -, -, -, -, -, -, -, -, -, -, -, -, hsig⟩ := hacc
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
  intro mem inv src mint dst auth prog h1 hp h2 h3 hinfos i1 i2 i3 i4 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  subst hp
  unfold tokenModel
  rw [hinfos]
  simp only
  rw [if_pos ⟨h1, h2, h3, i1, i2, i3, i4, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩]

/-! ## The allow-list on real bytes -/

/-- The data of the mainnet mint account of $LEAN (`B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111`, a Token-2022
mint: 400 bytes, extensions 18 and 19), as fetched into `tests/fixtures/`. -/
def leanMint : List UInt8 := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 94, 24,
  177, 207, 121, 141, 3, 0, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 18, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 145, 66, 131, 224, 164, 8, 252, 227, 188, 87, 177, 213, 82, 66, 145,
  175, 89, 24, 135, 216, 28, 25, 85, 43, 241, 157, 151, 18, 90, 117, 48, 19, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 145, 66, 131, 224, 164, 8, 252, 227, 188, 87,
  177, 213, 82, 66, 145, 175, 89, 24, 135, 216, 28, 25, 85, 43, 241, 157, 151, 18, 90, 117, 48, 11, 0, 0, 0, 76, 101,
  97, 110, 32, 67, 108, 105, 101, 110, 116, 4, 0, 0, 0, 76, 69, 65, 78, 67, 0, 0, 0, 104, 116, 116, 112, 115, 58, 47,
  47, 105, 112, 102, 115, 46, 105, 111, 47, 105, 112, 102, 115, 47, 81, 109, 99, 112, 85, 110, 56, 113, 49, 68, 89,
  86, 122, 56, 122, 120, 118, 50, 87, 87, 97, 54, 115, 71, 83, 84, 101, 89, 122, 104, 69, 71, 78, 106, 111, 86, 120,
  52, 104, 120, 120, 72, 52, 55, 69, 110, 0, 0, 0, 0]

/-- The standard allows it. -/
theorem lean_mint_allowed : Mint2022Ok (fun i => leanMint.getD i.toNat 0) 400 := by unfold Mint2022Ok; decide

/-- A Token-2022 mint with a transfer fee (extension 1, 108 bytes, at byte 166) is not allowed. -/
theorem fee_mint_refused : ¬ Mint2022Ok (fun i => if i = 166 then 1 else if i = 168 then 108 else 0) 278 := by
  unfold Mint2022Ok; decide

/-- A memory holding Token-2022's id as the key of an account at 0 (bytes 8 to 40) and the $LEAN mint as an
account at 88 (its length, 400, at byte 168; its data from byte 176). -/
def leanMem (a : UInt64) : UInt8 :=
  if a < 8 then 0
  else if a < 40 then [6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77, 131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252].getD (a - 8).toNat 0
  else if a = 168 then 144 else if a = 169 then 1
  else if 176 ≤ a then leanMint.getD (a - 176).toNat 0 else 0

set_option maxRecDepth 8192 in
/-- The program's own check accepts the real mint under Token-2022: `checkToken` succeeds. -/
theorem lean_mint_checked : checkToken 0 88 { mem := leanMem } = .ok () { mem := leanMem } :=
  checkToken_run ⟨Or.inr (by decide), by unfold Mint2022Ok; decide⟩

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
