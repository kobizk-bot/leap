module

import all Lean.ExtraModUses
meta import Lean.CoreM

/-! A conv tactic records the handler `expandEval` runs for its kind: conv's `rw`, a macro of `Init.Conv`, in an
exposed definition's proof as an exported dependency. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

@[expose] public def convProbe : {n : Nat // 0 + n = 0} := by
  refine ⟨0, ?_⟩
  conv => lhs; rw [Nat.zero_add]

/--
info: Init.Coe false false
Init.Conv false false
Init.Conv true false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.Notation true false
Init.Tactics false false
Init.Tactics true false
-/
#guard_msgs in
#eval dumpExtraModUses
