import Bounty.Src

/-- The stand-in slot, of a Lean source; the package pins a build beside it. -/
def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofSource Bounty.Src.entry) Bounty.Src.adapter
