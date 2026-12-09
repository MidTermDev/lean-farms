import Bounty.Other

/-- DemoStd.S1 by name; the pinned files are in the package, and this imports none of them. -/
def Bounty.Target : Prop := DemoStd.S1 { code := #[0x95], ro := ByteArray.empty, entry := 0 } { bound := 1 }
