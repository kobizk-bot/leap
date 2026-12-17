module

public import Mathlib.Tactic.Attr.Register
public import CompPoly.Bivariate.Bytes
import all Lean.ExtraModUses
meta import Lean.CoreM

/-! A simp set argument records the module declaring its extension (`getSimpExtension?`), and a theorem `simp` uses
records the module that gave it the set's attribute (`indirectModUseExt`): `functor_norm` is registered in
`Mathlib.Tactic.Attr.Register` and given to `Nat.add_zero` in the imported fixture module. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

theorem simpSetProbe (x : Nat) : x + 0 = x := by
  simp only [functor_norm]

/--
info: CompPoly.Bivariate.Bytes false false
Init.Coe false false
Init.Core false false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.SimpLemmas false false
Init.Tactics false false
Mathlib.Tactic.Attr.Register false false
-/
#guard_msgs in
#eval dumpExtraModUses
