module

public import Mathlib.Order.Basic
import all Lean.ExtraModUses
meta import Lean.CoreM

/-! A simproc runs in its caller's `Simp.State`: the theorems a `simp` of its own uses (`iffComm` simplifies the
commuted iff without itself, here by `ne_iff_gt_iff_ge`) are recorded as the caller's. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

theorem simprocNestedProbe {α : Type} [PartialOrder α] (a b : α) (h : b ≤ a) : (b < a ↔ a ≠ b) := by
  simp only [iffComm, ne_iff_gt_iff_ge, h]

/--
info: Init.Coe false false
Init.Core false false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.Tactics false false
Mathlib.Basic.Logic.Basic false false
Mathlib.Order.Basic false false
-/
#guard_msgs in
#eval dumpExtraModUses
