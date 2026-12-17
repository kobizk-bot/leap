module

import all Lean.ExtraModUses
meta import Lean.CoreM

/-! A priority is evaluated by expanding its macros (`evalPrio`): `low` (`Init.Notation`'s `prioLow`) of a public
instance is an exported dependency. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

public section

class PrioProbe (α : Type) where
  x : α

instance (priority := low) : PrioProbe Nat := ⟨0⟩

end

/--
info: Init.Coe false false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.Notation true false
-/
#guard_msgs in
#eval dumpExtraModUses
