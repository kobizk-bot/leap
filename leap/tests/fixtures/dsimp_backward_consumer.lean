import Lean.Elab.Term
import Lean.Meta.Tactic.Simp.Main
import CompPoly.Bivariate.Bytes

open Lean Meta Elab Term

/-- The type of a term after `dsimp` with the default simp set, as Mathlib's `dsimp%` computes it. -/
elab "dsimpType% " t:term : term => do
  let e ← elabTerm t none
  let ty ← instantiateMVars (← inferType e)
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
  let (ty, _) ← dsimp ty ctx
  logInfo m!"{ty}"
  return e

theorem wrap_le (n : Nat) : wrap n ≤ wrap n + 1 := Nat.le_succ _

-- `wrap.eq_1` is `@[backward_defeq]` only: its simp theorem is `backwardRfl`.
attribute [local simp] wrap.eq_1

/-- info: wrap 3 ≤ wrap 3 + 1 -/
#guard_msgs in
example := dsimpType% wrap_le 3

/-- info: 3 ≤ 3 + 1 -/
#guard_msgs in
set_option backward.defeqAttrib.useBackward true in
example := dsimpType% wrap_le 3
