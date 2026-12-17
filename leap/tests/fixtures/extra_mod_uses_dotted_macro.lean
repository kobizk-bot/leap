module

import all Lean.ExtraModUses
meta import Lean.CoreM

/-! A macro is recorded by its declaration: `Rat.«_aux_Init_Data_Rat_Basic___macroRules_Rat_term_/.__1»`, of the
scoped notation `/.`, has a component containing a dot. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

open Rat in
public theorem divIntProbe (a b : Int) : a /. b = Rat.divInt a b := rfl

/--
info: Init.Coe false false
Init.Data.List.Basic false false
Init.Data.Rat.Basic false false
Init.Data.Rat.Basic true false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.Notation true false
-/
#guard_msgs in
#eval dumpExtraModUses
