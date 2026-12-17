module

meta import Lean.CoreM
import all Lean.ExtraModUses

/-! A `do` block's `if` elaborates the term `if c then t else e` (`if h : c then t else e`), whose macro
`expandMacroImpl?` records: in an exposed definition's body, as an exported dependency on `Init.Notation`. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

@[expose] public section

def doIfProbe (b : Bool) : IO Unit := do
  if b then pure ()

def doDiteProbe (p : Prop) [Decidable p] : IO Unit := do
  if _ : p then pure () else pure ()

end

/--
info: Init.Coe false false
Init.Coe true false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.Notation true false
Init.Prelude true false
Init.System.ST true false
-/
#guard_msgs in
#eval dumpExtraModUses
