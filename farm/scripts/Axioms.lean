import LeanFarms.Exit
import LeanFarms.Sanity
import LeanFarms.NoZero
import LeanFarms.Witness

/-! `make proofs`: the five slots as the standard states them, and what each theorem rests on (Lean's three standard
axioms are `propext`, `Classical.choice`, `Quot.sound`; anything else would be printed here). -/

#check (LeanFarms.p1 : FarmSafety.P1 (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter)
#check (LeanFarms.p2 : FarmSafety.P2 (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter)
#check (LeanFarms.p3 : FarmSafety.P3 (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter)
#check (LeanFarms.p4 : FarmSafety.P4 (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter)
#check (LeanFarms.p5 : FarmSafety.P5 (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter)
#check (LeanFarms.p6 : FarmSafety.P6 (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter)
#check (LeanFarms.p7 : FarmSafety.P7 (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter)
#print axioms LeanFarms.p1
#print axioms LeanFarms.p2
#print axioms LeanFarms.p3
#print axioms LeanFarms.p4
#print axioms LeanFarms.p5
#print axioms LeanFarms.p6
#print axioms LeanFarms.p7
#print axioms LeanFarms.open_ok
#print axioms LeanFarms.stake_ok
#print axioms LeanFarms.claim_ok
#print axioms LeanFarms.exit_ok
#print axioms LeanFarms.entrypoint_ok
#print axioms LeanFarms.lift
#print axioms LeanFarms.inv_reach
#print axioms LeanFarms.transferSigned_runs
#print axioms FarmSafety.P1.of_build
#print axioms FarmSafety.P2.of_build
#print axioms FarmSafety.P3.of_build
#print axioms FarmSafety.P4.of_build
#print axioms FarmSafety.P5.of_build
#print axioms FarmSafety.P6.of_build
#print axioms FarmSafety.P7.of_build
#print axioms LeanFarms.machine_example
#print axioms LeanFarms.model_spec
#print axioms LeanFarms.model_spec2022
#print axioms LeanFarms.lean_mint_allowed
#print axioms LeanFarms.fee_mint_refused
#print axioms LeanFarms.lean_mint_checked
#print axioms LeanFarms.model_signers
#print axioms LeanFarms.model_live
#print axioms LeanFarms.layout_example
#print axioms LeanFarms.round_up_breaks
#print axioms LeanFarms.pace
#print axioms LeanFarms.earned_pace_upper
#print axioms LeanFarms.step_source_iff
#print axioms LeanFarms.p4_source_iff
#print axioms LeanFarms.entrypoint_nz
#print axioms LeanFarms.Witness.machine
#print axioms LeanFarms.Witness.run
#print axioms LeanFarms.Witness.step
#print axioms LeanFarms.Witness.reach
#print axioms LeanFarms.Witness.farm
