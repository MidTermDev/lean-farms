import Bounty

namespace Bounty.Sanity

/-- The property holds of a concrete input. -/
theorem satisfiable : ∃ n, Bounty.Defs.oddSum n = n * n ∧ n = 3 := ⟨3, by decide, rfl⟩

/-- The same property fails for a deliberately broken definition. -/
theorem discriminates : ¬ ∀ n : Nat, Bounty.Defs.oddSum n + 1 = n * n := fun h => by have := h 0; simp at this

end Bounty.Sanity
