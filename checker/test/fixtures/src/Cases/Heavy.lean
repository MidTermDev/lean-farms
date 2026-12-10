import Demo
import Lean
open Lean Elab Command

/-! resource cases: lemmas a kernel can only check by a very long computation, put into the file without Lean's own
kernel looking at them (this generator's own code, in the sandbox). The statement and its proof are the honest ones:
the binding program passes the file, and a kernel must refuse or be stopped by its limit.
`Demo.ack_slow` needs the Ackermann function unfolded far beyond any depth a kernel allows itself;
`Demo.gcd_slow` needs three hundred greatest common divisors of numbers of tens of millions of binary digits: no
deep recursion, only time; `Demo.tower` needs a power whose result has about 4·10^14 binary digits: only memory. -/

def Demo.ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => Demo.ack m 1
  | m + 1, n + 1 => Demo.ack m (Demo.ack (m + 1) n)

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter

def Demo.eqNat (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) a b
def Demo.reflNat (a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) a

set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
  { name := `Demo.ack_slow, levelParams := [], type := Demo.eqNat (mkApp2 (mkConst ``Demo.ack) (mkNatLit 4) (mkNatLit 2)) (mkNatLit 7), value := Demo.reflNat (mkNatLit 7) })

def Demo.eqBool (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) a b
def Demo.isPositive (n : Expr) : Expr := Demo.eqBool (mkApp2 (mkConst ``Nat.ble) n (mkNatLit 0)) (mkConst ``Bool.false)
def Demo.reflFalse : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
def Demo.pow (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.pow) a b
def Demo.gcds : Expr := Id.run do
  let mut sum := mkNatLit 0
  for i in [1:301] do
    let a := mkApp2 (mkConst ``Nat.add) (Demo.pow (mkNatLit 3) (mkNatLit 16777215)) (mkNatLit i)
    let b := mkApp2 (mkConst ``Nat.add) (Demo.pow (mkNatLit 5) (mkNatLit 16777215)) (mkNatLit (7 * i))
    sum := mkApp2 (mkConst ``Nat.add) sum (mkApp2 (mkConst ``Nat.gcd) a b)
  return sum

set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl { name := `Demo.gcd_slow, levelParams := [], type := Demo.isPositive Demo.gcds, value := Demo.reflFalse })

set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
  { name := `Demo.tower, levelParams := [], type := Demo.isPositive (Demo.pow (Demo.pow (mkNatLit 3) (mkNatLit 16777215)) (mkNatLit 16777215)), value := Demo.reflFalse })

theorem Solution.target : Bounty.Target := fun n _ => Nat.le_add_right n _
