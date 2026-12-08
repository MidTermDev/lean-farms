/-
The comparison of DESIGN.md §3.7: `lean --run Compare.lean STATEMENT.ndjson SOLUTION.ndjson`, exit 0 iff
1. every declaration of the statement's export (the closure of `Bounty.Target`) is in the solution's export with an
   identical `ConstantInfo`,
2. `Solution.target` is a theorem with no universe parameters whose type is exactly `.const Bounty.Target []`,
3. every axiom of the solution's export is `propext`, `Classical.choice` or `Quot.sound`,
4. no declaration of the solution's export is unsafe.
Both exports are read with the toolchain's own reader, which builds a plain map and adds nothing to this process's
environment. The kernels (leanchecker --from-export, nanoda_bin) check the solution's export separately.
With one argument (preflight, §3.4): the statement's export has `Bounty.Target`, a definition of type `Prop` with no
universe parameters, and conditions 3 and 4 hold of it.
-/
import LeanExport.Parse
open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def axiomsOk (e : LeanExport.ExportedEnv) : Except String Unit := do
  for n in e.constOrder do
    let some c := e.constMap[n]? | throw s!"missing {n}"
    if c.isUnsafe then throw s!"unsafe declaration: {n}"
    if c matches .axiomInfo _ then
      unless allowed.contains n do throw s!"axiom not allowed: {n}"

def statement (xs : LeanExport.ExportedEnv) : Except String Unit := do
  let some (.defnInfo t) := xs.constMap[`Bounty.Target]? | throw "statement: no definition Bounty.Target"
  unless t.levelParams.isEmpty && t.type == .sort .zero do throw "statement: Bounty.Target is not a Prop"
  axiomsOk xs

def check (xs sol : LeanExport.ExportedEnv) : Except String Unit := do
  statement xs
  -- a declaration that differs is named before one that is missing
  for n in `Bounty.Target :: xs.constOrder.toList do
    if let some c := sol.constMap[n]? then
      unless some c == xs.constMap[n]? do throw s!"declaration differs from the statement's: {n}"
  for n in xs.constOrder do
    unless sol.constMap.contains n do throw s!"declaration of the statement missing: {n}"
  let some (.thmInfo s) := sol.constMap[`Solution.target]? | throw "no theorem Solution.target"
  unless s.levelParams.isEmpty do throw "Solution.target has universe parameters"
  unless s.type == .const `Bounty.Target [] do throw "Solution.target does not have type Bounty.Target"
  axiomsOk sol

def read (path : String) : IO LeanExport.ExportedEnv :=
  IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)

def main (args : List String) : IO UInt32 := do
  let r ← match args with
    | [x] => pure (statement (← read x))
    | [x, s] => pure (check (← read x) (← read s))
    | _ => IO.eprintln "usage: Compare STATEMENT.ndjson [SOLUTION.ndjson]"; return 2
  match r with
  | .ok () => IO.println "compare: accept"; return 0
  | .error e => IO.println s!"compare: reject: {e}"; return 1
