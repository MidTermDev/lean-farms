import Bounty.DemoSem.Slots
import Bounty.Built

/-! What a prover (or a sponsor) writes beside the stand-in standard: an adapter. -/

namespace Demo

/-- The adapter (a stand-in: one number). -/
def adapter : DemoSem.Adapter := { bound := 1 }

end Demo
