module

import all Lean.ExtraModUses
meta import Lean.CoreM

/-! The `ext` attribute evaluates its priority, `default` when it has none (`evalPrio (prio.getD (← `(prio| default)))`):
the macro `default` is recorded, as an exported dependency of a public structure's attribute. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

public section

@[ext] structure ExtProbe where
  val : Nat

end

/--
info: Init.Coe false false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Ext false false
Init.Notation false false
Init.Notation true false
Init.Tactics false false
-/
#guard_msgs in
#eval dumpExtraModUses
