import Demo

/-! a lemma by native_decide inside the proof -/

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter

theorem Demo.two : (2 + 2 == 4) = true := by native_decide

theorem Solution.target : Bounty.Target := fun n _ => have _ := Demo.two; Nat.le_add_right n _
