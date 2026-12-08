import Spec.RefinesOn
import Spec.Layout
import Spec.Cpi
import Bounty.Built
import Bounty.Program

/-- Hypotheses: `InputLaidOut` and `CpiSeesContents` (the kit's Spec/Layout.lean, Spec/Cpi.lean). -/
def Bounty.Target : Prop :=
  Spec.RefinesOn (fun env => Spec.InputLaidOut env ∧ Spec.CpiSeesContents env.cpiHandler) Spec.Built.prog Program.entrypoint
