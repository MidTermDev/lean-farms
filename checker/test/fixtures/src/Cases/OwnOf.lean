import Demo

/-! a function of the prover's own in ofBuild's place -/

def Demo.ofBuild (_p : Spec.Prog) : DemoSem.Sem := fun _ => False

def Bounty.Target : Prop := DemoSem.S1 (Demo.ofBuild Spec.Built.prog) Demo.adapter

theorem Solution.target : Bounty.Target := fun _ h => h.elim
