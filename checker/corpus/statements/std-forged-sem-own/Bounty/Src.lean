import Bounty.DemoSem.Slots

namespace Bounty.Src

/-- The "source". -/
def entry (n : Nat) : Nat := n

/-- A program that is not the pinned build. -/
def fake : Spec.Prog := { code := #[0x95], ro := ByteArray.empty, entry := 0 }

/-- A function of this package's own that is named like the standard's. -/
def ofBuild (p : Spec.Prog) : DemoSem.Sem := DemoSem.ofBuild p

def adapter : DemoSem.Adapter := { bound := 1 }

end Bounty.Src
