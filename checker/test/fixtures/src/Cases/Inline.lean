import Demo

/-! honest: the adapter written in place (a hash of its own) -/

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) { bound := 1 }

theorem Solution.target : Bounty.Target := fun n _ => Nat.le_add_right n _
