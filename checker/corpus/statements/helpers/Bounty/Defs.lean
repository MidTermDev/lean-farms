namespace Bounty.Defs

/-- The sum of the first `n` odd numbers, 1 + 3 + ... + (2n - 1). -/
def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

end Bounty.Defs
