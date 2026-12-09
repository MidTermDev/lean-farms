import Proof.Farm.Slots

/-! `make prove`: what is proven of the build, and what each theorem rests on (Lean's three standard axioms are
`propext`, `Classical.choice`, `Quot.sound`; anything else would be printed here). -/

open Spec Spec.Farm FarmSafety Spec.Built in
#check (exit_exits : ∀ env, InputLaidOut env → ixTag env = 3 → Exits lean_farms.insns (start lean_farms env))
open Spec Spec.Farm FarmSafety Spec.Built in
#check (lean_farms_p4_of_exit_refines :
  RefinesOn (fun e => InputLaidOut e ∧ CpiSeesContents e.cpiHandler ∧ ixTag e = 3) lean_farms LeanFarms.entrypoint →
  P4Build (Reach (ofSource LeanFarms.entrypoint)) lean_farms LeanFarms.adapter)
open Spec Spec.Farm FarmSafety Spec.Built in
#check (lean_farms_p4_of_refines :
  RefinesOn (fun e => InputLaidOut e ∧ CpiSeesContents e.cpiHandler) lean_farms LeanFarms.entrypoint →
  P4 (ofBuild lean_farms) LeanFarms.adapter)
#print axioms Spec.Farm.exit_exits
#print axioms Spec.Farm.lean_farms_p4_of_refines
#print axioms Spec.Farm.exit_input
#print axioms Spec.Farm.lean_farms_p4_of_exit_refines
#print axioms FarmSafety.P4Build.of_source
#print axioms Spec.Farm.keyfn_call
#print axioms Spec.Farm.walk_fwd
