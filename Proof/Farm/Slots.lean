import Proof.Farm.ExitTerm
import Proof.Farm.Forward
import LeanFarms.Exit
import LeanFarms.NoZero

/-!
# What is proven of the built program `build/lean_farms.so`

Kept apart from the stepping proofs so that it can be re-applied when the standard changes.

* `exit_exits` (Proof/Farm/ExitTerm.lean): on every input laid out as the runtime lays it out whose instruction data
  begins with 3, the build's run reaches an `exit`.
* `exit_input`: a machine holding the adapter's exit call (the standard's `ExitCall`) is such an input.
* `lean_farms_p4_of_exit_refines`: slot P4 of the BUILD (`FarmSafety.P4Build`, over the chains the source reaches)
  FROM ONE HYPOTHESIS that is not proven: that the build refines its source on Exit inputs (the kit's `RefinesOn`,
  failure exits included). Everything else P4 of a build needs is proven: the run exists (`exit_exits`), the source
  has P4 (`LeanFarms.p4`), and the two fit together (`P4Build.of_source`).

So slot P4 is NOT proven of the build. PROVING.md says how far the missing refinement got (30 of the 32 exits of
an Exit check; the two that pass through the call of the token program do not, within 40 GB) and what P1, P2, P3,
P5, P6 and P7 of the build need.
-/

namespace Spec.Farm
open LeanSVM FarmSafety Spec.Built

/-- A machine holding the adapter's exit call has instruction data beginning with 3. -/
theorem exit_input {pid : Key} {c : Chain} {s : SvmState} {q d : Key}
    (hc : ExitCall LeanFarms.adapter pid c s q d) : ixTag s = 3 := by
  have h := hc.data 0 (by decide)
  have e : FarmSafety.dataPtr s + (0 : Nat).toUInt64 = FarmSafety.dataPtr s := UInt64.add_zero _
  rw [e] at h
  exact h

/-- **Slot P4 of the build, over the chains the source reaches, if the build refines its source on Exit inputs.**
The hypothesis is the part that is not proven. -/
theorem lean_farms_p4_of_exit_refines
    (href : RefinesOn (fun e => InputLaidOut e ∧ CpiSeesContents e.cpiHandler ∧ ixTag e = 3) lean_farms
      LeanFarms.entrypoint) :
    P4Build (Reach (ofSource LeanFarms.entrypoint)) lean_farms LeanFarms.adapter :=
  P4Build.of_source (Q := fun e => ixTag e = 3) (fun _ _ _ _ _ _ hc => exit_input hc)
    (fun env hP hT => exit_exits env hP hT) href LeanFarms.p4

/-- **Slot P4 of the build** (the standard's `P4 (ofBuild lean_farms)`, over the chains the build reaches), **if the
whole build refines its source**, failure exits included. The hypothesis is not proven. It is the one the other six
slots of the build need (`FarmSafety.Pn.of_build`); what P4 needs besides, the forward result, is `exit_exits`. -/
theorem lean_farms_p4_of_refines
    (href : RefinesOn (fun e => InputLaidOut e ∧ CpiSeesContents e.cpiHandler) lean_farms LeanFarms.entrypoint) :
    P4 (ofBuild lean_farms) LeanFarms.adapter :=
  P4.of_build (Q := fun e => ixTag e = 3) (fun _ _ h => h.of_build href LeanFarms.entrypoint_nz)
    (fun _ _ _ _ _ _ hc => exit_input hc)
    (fun s _ hl _ hq => by
      obtain ⟨r, e, hh⟩ := exit_exits s hl hq
      obtain ⟨f, hf⟩ := halts_run hh
      exact ⟨f, r, e, hf⟩)
    (fun env env' fuel r0 hld hP hrun => href env env' fuel r0 hld ⟨hP.1, hP.2.1⟩ hrun) LeanFarms.p4

end Spec.Farm
