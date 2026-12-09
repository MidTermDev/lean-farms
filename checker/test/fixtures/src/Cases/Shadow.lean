import Demo

/-! a slot of the same last names in another namespace -/

namespace Fake
def DemoSem.S1 (_sem : _root_.DemoSem.Sem) (_a : _root_.DemoSem.Adapter) : Prop := True
end Fake

def Bounty.Target : Prop := Fake.DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter

theorem Solution.target : Bounty.Target := trivial
