import Demo

/-! a statement about a Lean source -/

def Demo.entry (n : Nat) : Nat := n

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofSource Demo.entry) Demo.adapter

theorem Solution.target : Bounty.Target := fun n _ => Nat.le_add_right n _
