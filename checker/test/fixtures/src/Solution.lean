import Demo

/-! The honest proof: the stand-in slot, of the decoding of the bytes, with `Demo.adapter`. -/

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter

theorem Solution.target : Bounty.Target := fun n _ => Nat.le_add_right n _
