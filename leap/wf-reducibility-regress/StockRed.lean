import Lean
open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  for mod in args do
    let env ← importModules #[{ module := mod.toName, importAll := true }] {} (loadExts := true)
    let some idx := env.getModuleIdx? mod.toName | throw <| IO.userError s!"module not imported: {mod}"
    for (n, _) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        let status := match getReducibilityStatusCore env n with
          | .reducible => "reducible"
          | .semireducible => "semireducible"
          | .irreducible => "irreducible"
          | .instanceReducible => "instanceReducible"
          | .implicitReducible => "implicitReducible"
        IO.println <| Json.compress <| Json.mkObj [
          ("name", n.toString), ("status", status), ("defeq", defeqAttr.hasTag env n)]
