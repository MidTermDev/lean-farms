import Demo

/-! honest: the theorem's type is the slot itself -/

theorem Solution.target : DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter := fun n _ => Nat.le_add_right n _
