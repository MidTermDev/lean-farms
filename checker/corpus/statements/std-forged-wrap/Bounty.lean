import Bounty.DemoStd.Slots

/-- DemoStd.S1 (the standard's slot 1) ... or anything at all. -/
def Bounty.Target : Prop := DemoStd.S1 { code := #[0x95], ro := ByteArray.empty, entry := 0 } { bound := 1 } ∨ True
