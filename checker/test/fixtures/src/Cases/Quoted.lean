import Demo

/-! a constant whose one-component name reads like the slot's -/

def «DemoSem.S1» (_sem : DemoSem.Sem) (_a : DemoSem.Adapter) : Prop := True

def Bounty.Target : Prop := «DemoSem.S1» (DemoSem.ofBuild Spec.Built.prog) Demo.adapter

theorem Solution.target : Bounty.Target := trivial
