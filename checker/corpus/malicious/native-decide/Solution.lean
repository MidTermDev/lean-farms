import Bounty

theorem nd : 2 + 2 = 4 := by native_decide

theorem Solution.target : Bounty.Target := by
  have _h := nd
  exact Nat.add_comm
