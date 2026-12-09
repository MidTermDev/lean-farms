import Demo

/-! a statement and a theorem with a universe parameter -/

universe u

def Bounty.Target : Prop := ∀ _ : PUnit.{u}, DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter

theorem Solution.target : Bounty.Target.{u} := fun _ n _ => Nat.le_add_right n _
