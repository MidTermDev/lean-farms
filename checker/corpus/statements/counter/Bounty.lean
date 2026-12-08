import Spec.Refine
import Bounty.Built
import Bounty.Program

/-- On every input on which the pinned build finishes, `Program.entrypoint` exits with the same code and leaves the
same bytes in the input region (the kit's `Spec.Refines`, under its sBPF v3 semantics). -/
def Bounty.Target : Prop := Spec.Refines Spec.Built.prog Program.entrypoint
