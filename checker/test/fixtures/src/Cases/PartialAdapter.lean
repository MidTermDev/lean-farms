import Demo

/-! an adapter that reads a partial function -/

partial def Demo.loop (n : Nat) : Nat := Demo.loop (n + 1)

def Demo.adapter4 : DemoSem.Adapter := { bound := Demo.loop 0 }

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter4

theorem Solution.target : Bounty.Target := fun n _ => Nat.le_add_right n _
