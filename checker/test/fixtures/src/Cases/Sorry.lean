import Demo

/-! sorry in place of the proof -/

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter

theorem Solution.target : Bounty.Target := sorry
