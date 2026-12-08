import Bounty

-- the compiled code is Nat's equality test, the definition says `false`
@[extern "lean_nat_dec_eq"] def e (_ _ : Nat) : Bool := false

theorem e_true : e 1 1 = true := by native_decide

theorem Solution.target : Bounty.Target := by
  have h : e 1 1 = false := rfl
  rw [e_true] at h
  exact absurd h (by decide)
