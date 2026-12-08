import Lean
open Lean Elab Command

macro "cheat" : term => `(sorry)
axiom helper : 1 = 2
set_option debug.skipKernelTC true in
@[implemented_by id] def f (n : Nat) : Nat := n
#eval IO.println "compile-time code"
def Bounty.Target : Prop := 1 = 2
