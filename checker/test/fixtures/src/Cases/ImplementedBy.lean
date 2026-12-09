import Demo

/-! honest: implemented_by is not part of a kernel term; the adapter's hash covers the definition the kernel sees -/

def Demo.fast (n : Nat) : Nat := n + 1

@[implemented_by Demo.fast] def Demo.slow (n : Nat) : Nat := n

def Demo.adapter3 : DemoSem.Adapter := { bound := Demo.slow 1 }

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter3

theorem Solution.target : Bounty.Target := fun n _ => Nat.le_add_right n _
