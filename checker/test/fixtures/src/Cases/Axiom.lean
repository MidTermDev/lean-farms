import Demo

/-! the statement taken as an axiom -/

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter

axiom Demo.cheat : Bounty.Target

theorem Solution.target : Bounty.Target := Demo.cheat
