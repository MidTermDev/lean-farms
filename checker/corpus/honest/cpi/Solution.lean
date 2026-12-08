import Spec.Auto
import Bounty.Built
import Bounty.Program
import Bounty

/-! prog: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem prog_loop_36 : SkipLoopAt Built.progIs 36 49 2 4 3 := by simp [SkipLoopAt]
theorem prog_inv_171 : InvokeAt Built.progIs 171 := by simp [InvokeAt]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem prog_refines : RefinesOn (fun env => InputLaidOut env ∧ CpiSeesContents env.cpiHandler) Built.prog Program.entrypoint := by
  refine_auto prog Program [prog_loop_36, prog_inv_171]
    [5 => 15, 16 => 26, 27 => 35, 38 => 46] cpi_calls

end Spec.Auto

theorem Solution.target : Bounty.Target := Spec.Auto.prog_refines
