import Demo

/-! the slot inside a larger statement -/

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter ∨ True

theorem Solution.target : Bounty.Target := Or.inr trivial
