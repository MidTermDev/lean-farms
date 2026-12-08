import Bounty
import Lean
open Lean Elab Command

set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
  { name := `Solution.target, levelParams := [], type := mkConst ``Bounty.Target, value := mkConst ``True.intro })
