/- Prints the export form of every constant of fixture modules compiled by stock Lean 4.35 (`stock-forms.jsonl`). -/
import Lean
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for mod in args do
    let (data, _) ← readModuleData (← findOLean mod.toName)
    for c in data.constants do
      let form := match c with
        | .axiomInfo _ => "axiom"
        | _ => "as-is"
      IO.println <| Json.compress <| Json.mkObj [("module", mod), ("name", c.name.toString), ("form", form)]
