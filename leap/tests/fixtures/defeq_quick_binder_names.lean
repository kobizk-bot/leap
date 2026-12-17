import Lean

open Lean Meta

-- Terms equal up to binder names are equal as Lean's `Expr.eqv` sees them: one node, no binding problem.
/-- trace: [Meta.isDefEq] ✅️ fun x => x =?= fun y => y -/
#guard_msgs in
run_meta do
  let t := mkLambda `x .default (mkConst ``Nat) (.bvar 0)
  let s := mkLambda `y .default (mkConst ``Nat) (.bvar 0)
  withOptions (·.setBool `trace.Meta.isDefEq true) do
    discard <| isDefEq t s
