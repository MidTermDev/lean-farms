import Demo

/-! honest: the proof declares types of its own (a structure, an inductive type with a recursive constructor) and uses them -/

structure Demo.Pair where
  fst : Nat
  snd : Nat

inductive Demo.Tree where
  | leaf : Nat → Demo.Tree
  | node : Demo.Tree → Demo.Tree → Demo.Tree

def Demo.Tree.size : Demo.Tree → Nat
  | .leaf _ => 1
  | .node l r => l.size + r.size

theorem Demo.size_leaf (n : Nat) : (Demo.Tree.leaf n).size = 1 := rfl

def Bounty.Target : Prop := DemoSem.S1 (DemoSem.ofBuild Spec.Built.prog) Demo.adapter

theorem Solution.target : Bounty.Target := fun n _ =>
  have _ := Demo.size_leaf (Demo.Pair.mk n n).fst
  Nat.le_add_right n _
