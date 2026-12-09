import Proof.Built.lean_farms

/-! `lake env lean --run scripts/CheckBuilt.lean build/lean_farms.so`: the file's sha256 (lean-svm's SHA-256) is the one
stated in Proof/Built/lean_farms.lean, and the kit's reader of a program file (`Spec.ofElf`) gives exactly the
words, constants and entry of `Spec.Built.lean_farms`, the program the theorems are about. A test (compiled
evaluation), not a kernel proof. -/

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

def main (args : List String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile (args.headD "build/lean_farms.so")
  let sha := hex (LeanSVM.Sha256.hash bytes.toList)
  let p := Spec.ofElf bytes
  let b := Spec.Built.lean_farms
  let ok := sha == Spec.Built.lean_farms_sha256 && p.code == b.code && p.ro.data == b.ro.data && p.entry == b.entry
  IO.println s!"sha256 {sha} ({bytes.size} bytes), {p.code.size} instruction words: {if ok then "is" else "IS NOT"} Spec.Built.lean_farms"
  return if ok then 0 else 1
