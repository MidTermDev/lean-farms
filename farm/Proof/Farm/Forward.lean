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

`P4Build reach p A` is the standard's `P4 (ofBuild p) A` (v1.2) with the chains it speaks of as a parameter: over
the chains the build reaches it is the slot itself (`P4Build.slot`); over the chains the source reaches
(`Reach (ofSource src)`) it is what follows without the refinement of the whole build, and is not the slot. The
standard's `P4.of_build` is the same argument with the step from one to the other (`hreach`) as a premise.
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

/-- On every laid-out input of the class `Q`, the build's run reaches an `exit`. -/
def ExitsOn (Q : SvmState → Prop) (p : Prog) : Prop :=
  ∀ env, InputLaidOut env → Q env → Exits p.insns (start p env)

/-- **P4 for a build**, over the chains `reach` gives: the standard's P4 with `ofBuild p` as the program (see the
module doc). -/
def P4Build (reach : Key → Chain → Prop) (p : Prog) (A : Adapter) : Prop :=
  ∀ (pid : Key) (c : Chain), reach pid c → ∀ c₂, SameButRewards A pid c c₂ →
    ∀ (s : SvmState) (q d : Key), Machine s pid → (ofBuild p).on s → Loads c₂ s →
      TransferCheckedLive s.cpiHandler (Signed s) pid → ExitCall A pid c₂ s q d →
      ∃ s', (ofBuild p).run s s' ∧ ∀ c', Stores c₂ s s' c' →
        stakeOf A c' q = 0 ∧ tokenAmount (c' d) = tokenAmount (c₂ d) + stakeOf A c₂ q

/-- Over the chains the build reaches, it is slot P4 of the build. -/
theorem P4Build.slot {p : Prog} {A : Adapter} : P4Build (Reach (ofBuild p)) p A ↔ P4 (ofBuild p) A := Iff.rfl

/-- P4 of a source, a build that reaches an exit on the inputs holding an exit call and refines the source there:
P4 of the build, over the chains the source reaches. -/
theorem P4Build.of_source {p : Prog} {src : Ptr → SolanaM Unit} {A : Adapter} {Q : SvmState → Prop}
    (hQ : ∀ pid c s q d, Machine s pid → ExitCall A pid c s q d → Q s)
    (hterm : ExitsOn Q p)
    (href : RefinesOn (fun e => InputLaidOut e ∧ CpiSeesContents e.cpiHandler ∧ Q e) p src)
    (h4 : P4 (ofSource src) A) : P4Build (Reach (ofSource src)) p A := by
  intro pid c hr c₂ hsame s q d hm hon hload hlive hcall
  obtain ⟨hld, hsees⟩ := hon
  obtain ⟨t, hsrc, hpost⟩ := h4 pid c hr c₂ hsame s q d hm trivial hload hlive hcall
  have hq := hQ pid c₂ s q d hm hcall
  obtain ⟨r, e, hh⟩ := hterm s hm.laid hq
  obtain ⟨fuel, hrun⟩ := halts_run hh
  obtain ⟨hcode, hmem⟩ := href s e fuel r hld ⟨hm.laid, hsees, hq⟩ hrun
  have hsrc' : src inputStart s = .ok () t := hsrc
  simp only [SolanaM.runEntry, hsrc'] at hcode hmem
  subst hcode
  exact ⟨e, ⟨fuel, hrun⟩, fun c' hst => hpost c' (hst.of_agree hm.laid hmem)⟩

/-- The same over the chains the build reaches, where every chain the build reaches the source reaches (which a
refinement of the whole build gives: `Reach.of_build`). -/
theorem P4Build.mono {reach reach' : Key → Chain → Prop} {p : Prog} {A : Adapter}
    (h : ∀ pid c, reach' pid c → reach pid c) (h4 : P4Build reach p A) : P4Build reach' p A :=
  fun pid c hr => h4 pid c (h pid c hr)

end FarmSafety
