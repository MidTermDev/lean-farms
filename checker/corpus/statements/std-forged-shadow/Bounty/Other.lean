import Spec.Sbpf

namespace DemoStd

structure Adapter where
  bound : Nat

def S1 (_p : Spec.Prog) (_a : Adapter) : Prop := True

end DemoStd
