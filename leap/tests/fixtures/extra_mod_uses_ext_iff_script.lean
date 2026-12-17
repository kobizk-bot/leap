module

import all Lean.ExtraModUses
meta import Lean.CoreM

/-! The `ext` attribute proves the `ext_iff` theorem by elaborating Lean's tactic script (`realizeExtIffTheorem`): the
macros it expands are recorded, privately, those of a failing alternative backtracked with it. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

public abbrev PredProbe (α : Type) := α → Prop

@[ext] public theorem PredProbe.ext {α : Type} {a b : PredProbe α} (h : ∀ x, a x ↔ b x) : a = b :=
  funext fun x => propext (h x)

/--
info: Init.Coe false false
Init.Core false false
Init.Core true false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Ext false false
Init.Notation false false
Init.Notation true false
Init.Tactics false false
-/
#guard_msgs in
#eval dumpExtraModUses
