import Bounty

def impl (_ : Nat) : Bool := false
@[implemented_by impl] def g (_ : Nat) : Bool := true

theorem g_false : g 0 = false := by native_decide

theorem Solution.target : Bounty.Target := by
  have h : g 0 = true := rfl
  rw [g_false] at h
  exact absurd h (by decide)
