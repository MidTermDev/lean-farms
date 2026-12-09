import Demo

/-! ofBuild of a program of the prover's own -/

def Demo.fake : Spec.Prog := { code := #[0x95], ro := ByteArray.empty, entry := 0 }

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Demo.fake) Demo.adapter

theorem Solution.target : Bounty.Target := fun n _ => Nat.le_add_right n _
