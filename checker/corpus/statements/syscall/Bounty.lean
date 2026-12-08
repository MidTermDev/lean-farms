import Spec.RefinesOn
import Spec.Layout
import Spec.Cpi
import Bounty.Built
import Bounty.Program

/-- About a build whose run stops at an unmodelled system call. -/
def Bounty.Target : Prop :=
  Spec.RefinesOn (fun env => Spec.InputLaidOut env ∧ Spec.CpiSeesContents env.cpiHandler) Spec.Built.prog Program.entrypoint
