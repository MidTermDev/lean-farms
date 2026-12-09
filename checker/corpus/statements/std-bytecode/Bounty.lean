import Bounty.Built
import Bounty.DemoStd.Slots

/-- The stand-in standard's slot 2, of the pinned build. -/
def Bounty.Target : Prop := DemoStd.S2 Spec.Built.prog { bound := 3 }
