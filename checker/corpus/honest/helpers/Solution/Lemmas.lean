import Bounty

theorem Solution.Lemmas.oddSum_eq (n : Nat) : Bounty.Defs.oddSum n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Bounty.Defs.oddSum, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
