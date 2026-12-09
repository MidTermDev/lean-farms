import Bounty.Built
import Bounty.Src

/-- The stand-in slot, of the pinned build. -/
def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Bounty.Src.adapter
