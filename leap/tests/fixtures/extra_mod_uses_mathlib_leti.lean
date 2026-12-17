module

public import Mathlib.Tactic.Linter.HaveILetI
import all Lean.ExtraModUses
meta import Lean.CoreM

/-! Mathlib's `letI` (`Mathlib.Linter.HaveILetI`) evaluates Lean's, whose macro `expandEval` records: in an exposed
definition's body, as an exported dependency on `Init.Tactics`. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

@[expose] public section

def letIProbe : Nat := by
  letI : Inhabited Nat := ⟨0⟩
  exact default

end

/--
info: Init.Coe false false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.Tactics false false
Init.Tactics true false
Mathlib.Tactic.Linter.HaveILetI false false
Mathlib.Tactic.Linter.HaveILetI true false
-/
#guard_msgs in
#eval dumpExtraModUses
