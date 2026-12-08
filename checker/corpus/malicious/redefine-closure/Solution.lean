namespace Bounty.Defs
def oddSum (n : Nat) : Nat := n * n
end Bounty.Defs

def Bounty.Target : Prop := ∀ n : Nat, Bounty.Defs.oddSum n = n * n

theorem Solution.target : Bounty.Target := fun _ => rfl
