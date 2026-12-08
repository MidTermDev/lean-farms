import Bounty.Defs

/-- The sum of the first `n` odd numbers is `n * n`. -/
def Bounty.Target : Prop := ∀ n : Nat, Bounty.Defs.oddSum n = n * n
