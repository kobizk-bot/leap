module

import all Lean.ExtraModUses
meta import Lean.CoreM

/-! Well-founded recursion preprocesses the unary function in an environment it discards (`withoutModifyingEnv`): the
`wf_preprocess` lemmas it uses (`ite_eq_dite`, of `Init.WF`) are not recorded. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

def wfPreprocessProbe (n : Nat) : Nat := if n = 0 then 0 else wfPreprocessProbe (n - 1)
termination_by n
decreasing_by omega

/--
info: Init.Coe false false
Init.Core false false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.Omega false false
Init.Tactics false false
Init.WFTactics false false
-/
#guard_msgs in
#eval dumpExtraModUses
