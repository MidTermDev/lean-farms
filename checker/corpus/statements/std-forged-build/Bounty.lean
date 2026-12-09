import Bounty.Built
import Bounty.DemoStd.Slots

/-- The stand-in standard's slot 2, of a program that is not the pinned build. -/
def Bounty.Target : Prop := DemoStd.S2 { code := #[0x95], ro := ByteArray.empty, entry := 0 } { bound := 3 }
