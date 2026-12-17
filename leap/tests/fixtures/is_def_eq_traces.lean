import Lean

/-! `isExprDefEqAuxImpl`'s `Meta.isDefEq` trace node for each unification, around its quick checks, with the
assignability of a metavariable application and `withImplicitConfig`'s raised transparency. -/

open Lean Meta Elab Tactic

elab "unify_traced" : tactic => do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let t := mkApp2 (mkConst ``Prod.mk [1, 1]) (mkConst ``Nat) (mkConst ``Nat)
  withOptions (fun o => (o.setBool `trace.Meta.isDefEq true).setBool `pp.mvars false) do
    discard <| isDefEq (mkApp2 t m (mkNatLit 1)) (mkApp2 t (mkNatLit 2) (mkNatLit 1))
    discard <| isDefEq (mkNatLit 3) (mkNatLit 4)

/--
trace: [Meta.isDefEq] ✅️ (?_, 1) =?= (2, 1)
  [Meta.isDefEq] ✅️ ?_ =?= 2
    [Meta.isDefEq] ?_ [assignable] =?= 2 [nonassignable]
    [Meta.isDefEq] ✅️ Nat =?= Nat
  [Meta.isDefEq] ✅️ 1 =?= 1
  [Meta.isDefEq] ✅️ Nat =?= Nat
  [Meta.isDefEq] ✅️ Nat =?= Nat
[Meta.isDefEq] ❌️ 3 =?= 4
  [Meta.isDefEq] ✅️ Nat =?= Nat
-/
#guard_msgs in
example : True := by
  unify_traced
  trivial
