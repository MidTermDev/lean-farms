import Spec.Auto
import Bounty.Built
import Bounty.Program
import Bounty

/-! prog: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem prog_loop_24 : SkipLoopAt Built.progIs 24 37 2 5 3 := by simp [SkipLoopAt]
theorem prog_key_60 : KeyEqAt Built.progIs 60 3 4 6 4 3 1 5 0x30 0x0 := by simp [KeyEqAt]
theorem prog_keyr_60 : KeyRegs 3 4 6 4 3 1 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem prog_refines : Refines Built.prog Program.entrypoint := by
  refine_auto prog Program [prog_loop_24, prog_key_60]
    [5 => 14, 15 => 23, 26 => 34]

end Spec.Auto

theorem Solution.target : Bounty.Target := Spec.Auto.prog_refines
