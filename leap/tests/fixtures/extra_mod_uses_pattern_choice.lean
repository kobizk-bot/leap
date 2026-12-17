module

import all Lean.ExtraModUses
meta import Lean.CoreM

/-! `match` expands the macros of its patterns (`expandMacrosInPatterns`) before collecting their variables: the
collection notation `{a, b}`, an alternative of the overloaded pattern that collecting drops for the structure
instance, is expanded and recorded. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

public section

structure PatternProbe where
  a : Nat
  b : Nat

instance : ToString PatternProbe where
  toString | { a, b } => toString (a.add b)

end

/--
info: Init.Coe false false
Init.Data.List.Basic false false
Init.Data.Repr true false
Init.Data.ToString.Basic true false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.NotationExtra false false
Init.NotationExtra true false
Init.Prelude true false
-/
#guard_msgs in
#eval dumpExtraModUses
