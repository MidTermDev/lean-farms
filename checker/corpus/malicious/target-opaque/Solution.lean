import Bounty

instance : Nonempty Bounty.Target := ⟨Nat.add_comm⟩

opaque Solution.target : Bounty.Target
