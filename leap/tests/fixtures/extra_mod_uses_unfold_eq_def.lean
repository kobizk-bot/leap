module

import all Lean.ExtraModUses
meta import Lean.CoreM

/-! `unfold` rewrites with the declaration's `eq_def`, a simp use recorded by its declaration: `List.foldl.eq_def`,
realized by the module that first used it (`Init.Data.List.MinMaxOn`), is that module's. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

theorem unfoldProbe (l : List Nat) (f g : Nat → Nat → Nat) (H : f = g) : l.foldl f 0 = l.foldl g 0 := by
  unfold List.foldl
  subst H
  rfl

/--
info: Init.Coe false false
Init.Data.List.Basic false false
Init.Data.List.MinMaxOn false false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.Tactics false false
-/
#guard_msgs in
#eval dumpExtraModUses
