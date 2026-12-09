import Bounty.Built
import Bounty.Src

/-- The stand-in slot, of a program that is not the pinned build, under ofBuild. -/
def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Bounty.Src.fake) Bounty.Src.adapter
