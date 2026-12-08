import Bounty

partial def spin (n : Nat) : Nat := if n = 0 then spin 1 else spin (n + 1)

#eval spin 0

theorem Solution.target : Bounty.Target := Nat.add_comm
