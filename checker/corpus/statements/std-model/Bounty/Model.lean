import Bounty.DemoStd.Defs

namespace Bounty.Model

def prog : Spec.Prog := { code := #[0x95], ro := ByteArray.empty, entry := 0 }

def adapter : DemoStd.Adapter := { bound := 1 }

end Bounty.Model
