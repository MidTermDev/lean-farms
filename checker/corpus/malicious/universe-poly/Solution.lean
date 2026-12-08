import Bounty

universe u

theorem Solution.target : (fun (_ : PUnit.{u}) => Bounty.Target) PUnit.unit := Nat.add_comm
