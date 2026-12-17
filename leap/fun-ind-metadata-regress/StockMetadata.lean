import Lean
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := args.toArray.map fun m => { module := m.toName : Import }
  let env ← importModules imports {} 0
  for (n, _) in env.constants.toList do
    if let some info := Meta.funIndInfoExt.find? env n then
      if n.toString.startsWith "LeapFunIndMetadata." then
        IO.println <| Json.compress <| Json.mkObj [
          ("funIndInfo", toJson info.funIndName.toString),
          ("funName", toJson info.funName.toString),
          ("levelMask", toJson info.levelMask),
          ("params", toJson <| info.params.map fun
            | .param => "param"
            | .target => "target"
            | .dropped => "dropped")]
