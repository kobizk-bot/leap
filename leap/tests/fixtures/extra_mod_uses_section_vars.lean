module

public import Mathlib.Data.Rat.Init
import all Lean.ExtraModUses
meta import Lean.CoreM

/-! A declaration elaborates the section variables in the scope's exporting view (`elabDeclaration`'s
`withExporting`), before its own: in a public section, the macro `ℚ≥0` a variable's type expands with is an exported
dependency even of a private example. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

public section

variable {q : ℚ≥0}

example (_h : q = q) : True := trivial

end

/--
info: Init.Coe false false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Mathlib.Data.Rat.Init false false
Mathlib.Data.Rat.Init true false
-/
#guard_msgs in
#eval dumpExtraModUses
