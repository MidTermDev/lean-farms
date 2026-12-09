import Bounty.DemoStd.Defs

/-! The stand-in standard's two slots. -/

namespace DemoStd

def S1 (p : Spec.Prog) (a : Adapter) : Prop := nonEmpty p ∧ ∀ n : Nat, n ≤ n + a.bound

def S2 (p : Spec.Prog) (a : Adapter) : Prop := nonEmpty p ∧ ∀ n : Nat, n + a.bound = a.bound + n

end DemoStd
