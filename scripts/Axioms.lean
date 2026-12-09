import LeanFarms.Safety

/-! `make proofs`: what each published theorem rests on (Lean's three standard axioms are `propext`,
`Classical.choice`, `Quot.sound`; anything else would be printed here). -/

#check (LeanFarms.p1 : FarmSafety.P1 (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter)
#check (LeanFarms.p2 : FarmSafety.P2 (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter)
#check (LeanFarms.p3 : FarmSafety.P3 (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter)
#check (LeanFarms.p5 : FarmSafety.P5 (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter)
#print axioms LeanFarms.p1
#print axioms LeanFarms.p2
#print axioms LeanFarms.p3
#print axioms LeanFarms.p5
#print axioms LeanFarms.entrypoint_ok
#print axioms LeanFarms.lift
#print axioms LeanFarms.inv_reach
#print axioms FarmSafety.P1.of_build
#print axioms FarmSafety.Reach.of_build
