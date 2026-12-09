import Spec.Sbpf

/-! A second stand-in standard for the checker's tests (not a real one), shaped like the Farm Safety Standard: a
slot takes a semantics, which is `ofBuild` of a build or `ofSource` of a Lean function. -/

namespace DemoSem

abbrev Sem := Nat → Prop

/-- A build, as a semantics. -/
def ofBuild (p : Spec.Prog) : Sem := fun n => n < p.code.size

/-- A Lean source, as a semantics. -/
def ofSource (f : Nat → Nat) : Sem := fun n => f n = n

/-- What a protocol tells the standard about itself. -/
structure Adapter where
  bound : Nat

def S1 (sem : Sem) (a : Adapter) : Prop := ∀ n : Nat, sem n → n ≤ n + a.bound

end DemoSem
