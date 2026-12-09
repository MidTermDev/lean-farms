import Demo

/-! an adapter that reads an opaque constant -/

opaque Demo.hidden : Nat

def Demo.adapter2 : DemoSem.Adapter := { bound := Demo.hidden }

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter2

theorem Solution.target : Bounty.Target := fun n _ => Nat.le_add_right n _
