import Lean

open Lean Meta Elab Tactic

elab "contextual" : tactic => withMainContext do
  let ctx ← Simp.mkContext { contextual := true } #[← getSimpTheorems] (← getSimpCongrTheorems)
  let methods : Simp.Methods := {
    post := Simp.rewritePost
    discharge? := Simp.dischargeGround }
  let g ← getMainGoal
  let (r, _) ← Simp.main (← g.getType) ctx (methods := methods)
  unless r.expr.isTrue do throwError "failed to simplify {r.expr}"
  g.assign (← mkOfEqTrue (← r.getProof))
  replaceMainGoal []

axiom f : Nat → Nat
@[simp] axiom f_zero (n : Nat) (h : n ≠ 0) : f n = 0

example (n : Nat) : n ≠ 0 → f n = 0 := by contextual
