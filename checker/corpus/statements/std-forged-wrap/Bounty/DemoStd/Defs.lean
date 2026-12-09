import Spec.Sbpf

/-! A stand-in standard for the checker's tests (not a real one): what its statements are about. -/

namespace DemoStd

/-- What a protocol tells the standard about itself. -/
structure Adapter where
  bound : Nat

/-- The build has code. -/
def nonEmpty (p : Spec.Prog) : Prop := 0 < p.code.size

end DemoStd
