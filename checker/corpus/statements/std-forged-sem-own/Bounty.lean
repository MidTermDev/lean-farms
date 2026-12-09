import Bounty.Built
import Bounty.Src

/-- The stand-in slot, of the pinned build under a function that only bears the name ofBuild. -/
def Bounty.Target : Prop := DemoSem.S1 (Bounty.Src.ofBuild Spec.Built.prog) Bounty.Src.adapter
