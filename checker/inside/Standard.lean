/-
What `Bounty.Target` is an application of (DESIGN.md §9.4), for the recognition of standard statements. Trusted
checker code, run inside the sandbox only; it prints one line of JSON:
  {"head": NAME, "head_module": NAME|null, "args": [ARG, ...]}
  ARG = {"const": NAME|null, "module": NAME|null}                      a constant applied to nothing, or neither
      | {"const": null, "module": null, "app": {"head": NAME, "head_module": NAME|null, "args": [{"const", "module"}, ...]}}
where a NAME is the list of a name's components (strings, or numbers), so that no escaping can make two names look
alike; "head" is the constant at the head of the definition's value (null: the value is not an application of a
constant), and each argument is named when it is a constant applied to nothing. An argument that is itself a
constant applied to arguments is reported one level deep ("app"): a standard may take its program as
`ofBuild Spec.Built.prog` or `ofSource entrypoint`, and which of the two it is decides the property's level.

  lean --run Standard.lean env             the built `Bounty` library (run under `lake env`): with the module that
                                           declares each constant
  lean --run Standard.lean export X.ndjson the statement's export, as the kernels checked it: names only
-/
import Lean
import LeanExport.Parse
open Lean

def nameJson (n : Name) : Json :=
  Json.arr <| n.components.toArray.map fun
    | .str _ s => Json.str s
    | .num _ k => Json.num k
    | .anonymous => Json.null

def report (value : Expr) (moduleOf : Name → Option Name) : Json :=
  let v := value.consumeMData
  let modJson (n : Name) : Json := match moduleOf n with | some m => nameJson m | none => Json.null
  let leaf (a : Expr) : Json := match a.consumeMData with
    | .const c _ => Json.mkObj [("const", nameJson c), ("module", modJson c)]
    | _ => Json.mkObj [("const", Json.null), ("module", Json.null)]
  match v.getAppFn.consumeMData with
  | .const h _ =>
    let args := v.getAppArgs.map fun a =>
      let a := a.consumeMData
      match a, a.getAppFn.consumeMData with
      | .app .., .const f _ => Json.mkObj [("const", Json.null), ("module", Json.null),
          ("app", Json.mkObj [("head", nameJson f), ("head_module", modJson f), ("args", Json.arr (a.getAppArgs.map leaf))])]
      | _, _ => leaf a
    Json.mkObj [("head", nameJson h), ("head_module", modJson h), ("args", Json.arr args)]
  | _ => Json.mkObj [("head", Json.null), ("head_module", Json.null), ("args", Json.arr #[])]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["env"] =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := `Bounty }] {} (loadExts := false)
    let some (.defnInfo d) := env.find? `Bounty.Target | IO.eprintln "standard: no definition Bounty.Target"; return 1
    let moduleOf (n : Name) : Option Name := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
    IO.println (report d.value moduleOf).compress
    return 0
  | ["export", path] =>
    let xs ← IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)
    let some (.defnInfo d) := xs.constMap[`Bounty.Target]? | IO.eprintln "standard: no definition Bounty.Target"; return 1
    IO.println (report d.value fun _ => none).compress
    return 0
  | _ => IO.eprintln "usage: Standard env | export X.ndjson"; return 2
