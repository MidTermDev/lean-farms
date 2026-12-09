import Bounty.DemoStd.Slots

/-- Looks like the stand-in standard's slot 1; the folder's Slots.lean is not the pinned one. -/
def Bounty.Target : Prop := DemoStd.S1 { code := #[0x95], ro := ByteArray.empty, entry := 0 } { bound := 1 }
