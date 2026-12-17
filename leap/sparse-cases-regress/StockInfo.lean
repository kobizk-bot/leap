import Lean
open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  for mod in args do
    let (data, _) ← readModuleData (← findOLean mod.toName)
    let env ← importModules #[{ module := mod.toName, importAll := true }] {} (loadExts := true)
    for c in data.constants do
      IO.println <| Json.compress <| Json.mkObj [
        ("name", c.name.toString),
        ("form", match c with | .axiomInfo _ => "axiom" | _ => "as-is")]
    let some idx := env.getModuleIdx? mod.toName | throw <| IO.userError s!"module not imported: {mod}"
    for (n, _) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        if let some info := Meta.getSparseCasesOnInfoCore env n then
          IO.println <| Json.compress <| Json.mkObj [
            ("sparseCasesOn", n.toString), ("indName", info.indName.toString),
            ("majorPos", info.majorPos), ("arity", info.arity),
            ("ctors", toJson (info.insterestingCtors.map Name.toString))]
