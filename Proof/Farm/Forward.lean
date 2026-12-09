import FarmSafety
import Proof.Farm.Term

/-!
# From "the build reaches an exit" to slot P4 of a build

The standard's P4 asks that a run exists. For a source that is proven directly (`LeanFarms.p4`). For a build the
kit's refinement cannot give it: it speaks only of runs that finish. This file states what is needed besides and
puts the pieces together, for any program:

* `ExitsOn`: on every laid-out input of a class `Q`, the build's run reaches an `exit` (stepping forward:
  Proof/Farm/Term.lean);
* the build refines its source on that class (the kit's `RefinesOn`, failure exits included: the build's exit code
  is the source's);
* the source has P4, and every input holding the adapter's exit call is in the class.

Then on such an input the build reaches an exit, with the source's code, which is 0 because the source succeeds, and
leaves the accounts as the source does: `P4Build`.

`P4Build p A` is the standard's `P4 (ofBuild p) A` with one more hypothesis: the machine's call handler answers
from what a call contains (`Spec.CpiSeesContents`). `ofBuild` claims a run only of such machines (it is the
assumption under which the kit relates a build to its source), so `P4 (ofBuild p) A` as the standard writes it
would ask to prove that assumption of every machine, which is false; with the hypothesis added it is the same
statement. `reach` is how the chains P4 speaks of are obtained: `P4Build` takes it as a parameter, so that it can be
stated for the chains the source reaches (`Reach (ofSource src)`) or, where the whole build is proven to refine its
source, for the chains the build reaches.
-/

namespace FarmSafety
open LeanSVM Kit Spec.Farm
open Spec (Insn Mach Out Halts runI Prog start InputLaidOut inputStart Loaded RefinesOn CpiSeesContents)

/-- A run that finishes, as a number of steps. -/
theorem halts_run {is : Array Insn} {m : Mach} {o : Out} (h : Halts is m o) : ∃ fuel, runI is fuel m = some o := by
  induction h with
  | next hs _ ih => obtain ⟨f, hf⟩ := ih; exact ⟨f + 1, by simp [runI, hs, hf]⟩
  | @stop m o hs hn =>
    refine ⟨1, ?_⟩
    unfold runI
    cases o with
    | running m' => exact absurd rfl (hn m')
    | exit r e => rw [hs]
    | fault pc => rw [hs]

/-- The chain a run leaves is the same for two final machines that agree from the input region up. -/
theorem Stores.of_agree {c c' : Chain} {s s' t : SvmState} (hlaid : InputLaidOut s)
    (hmem : ∀ a, a ≥ inputStart → t.mem a = s'.mem a) (hst : Stores c s s' c') : Stores c s t c' := by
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

/-- On every laid-out input of the class `Q`, the build's run reaches an `exit`. -/
def ExitsOn (Q : SvmState → Prop) (p : Prog) : Prop :=
  ∀ env, InputLaidOut env → Q env → Exits p.insns (start p env)

/-- **P4 for a build**, over the chains `reach` gives: the standard's P4 with `ofBuild p` as the program and the
hypothesis that the machine's handler is one `ofBuild` speaks of (see the module doc). -/
def P4Build (reach : Key → Chain → Prop) (p : Prog) (A : Adapter) : Prop :=
  ∀ (pid : Key) (c : Chain), reach pid c → ∀ c₂, SameButRewards A pid c c₂ →
    ∀ (s : SvmState) (q d : Key), Machine s pid → Loads c₂ s → TransferCheckedLive s.cpiHandler (Signed s) pid →
      CpiSeesContents s.cpiHandler → ExitCall A pid c₂ s q d →
      ∃ s', ofBuild p s s' ∧ ∀ c', Stores c₂ s s' c' →
        stakeOf A c' q = 0 ∧ tokenAmount (c' d) = tokenAmount (c₂ d) + stakeOf A c₂ q

/-- P4 of a source, a build that reaches an exit on the inputs holding an exit call and refines the source there:
P4 of the build, over the chains the source reaches. -/
theorem P4Build.of_source {p : Prog} {src : Ptr → SolanaM Unit} {A : Adapter} {Q : SvmState → Prop}
    (hro : p.ro.size = 0)
    (hQ : ∀ pid c s q d, Machine s pid → ExitCall A pid c s q d → Q s)
    (hterm : ExitsOn Q p)
    (href : RefinesOn (fun e => InputLaidOut e ∧ CpiSeesContents e.cpiHandler ∧ Q e) p src)
    (h4 : P4 (ofSource src) A) : P4Build (Reach (ofSource src)) p A := by
  intro pid c hr c₂ hsame s q d hm hload hlive hsees hcall
  obtain ⟨t, hsrc, hpost⟩ := h4 pid c hr c₂ hsame s q d hm hload hlive hcall
  have hq := hQ pid c₂ s q d hm hcall
  have hld : Loaded p s := ⟨fun i hi => by rw [hro] at hi; exact absurd hi (Nat.not_lt_zero _), hm.stack⟩
  obtain ⟨r, e, hh⟩ := hterm s hm.laid hq
  obtain ⟨fuel, hrun⟩ := halts_run hh
  obtain ⟨hcode, hmem⟩ := href s e fuel r hld ⟨hm.laid, hsees, hq⟩ hrun
  have hsrc' : src inputStart s = .ok () t := hsrc
  simp only [SolanaM.runEntry, hsrc'] at hcode hmem
  subst hcode
  exact ⟨e, ⟨hld, hsees, fuel, hrun⟩, fun c' hst => hpost c' (hst.of_agree hm.laid hmem)⟩

/-- The same over the chains the build reaches, where every chain the build reaches the source reaches (which a
refinement of the whole build gives: `Reach.of_build`). -/
theorem P4Build.mono {reach reach' : Key → Chain → Prop} {p : Prog} {A : Adapter}
    (h : ∀ pid c, reach' pid c → reach pid c) (h4 : P4Build reach p A) : P4Build reach' p A :=
  fun pid c hr => h4 pid c (h pid c hr)

end FarmSafety
