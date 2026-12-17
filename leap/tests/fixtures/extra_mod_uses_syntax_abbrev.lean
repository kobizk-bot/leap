module

public meta import Lean.Parser.Term
import all Lean.ExtraModUses
meta import Lean.CoreM

/-! `syntax_abbrev` elaborates its parsers in the exporting view of its visibility (the scope's without one): a
parser a public abbreviation names is an exported `meta` dependency. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

public section

syntax attrItemProbe := " (" &"attr" " := " Lean.Parser.Term.attrInstance,* ")"

end

/--
info: Init.Coe false false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.Notation true false
Lean.Parser.Term true true
-/
#guard_msgs in
#eval dumpExtraModUses
