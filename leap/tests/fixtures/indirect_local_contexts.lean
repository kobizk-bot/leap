import Lean.Elab.BuiltinCommand
import Lean.Meta.InferType

open Lean Meta

-- Neither application mentions g directly. Its declaration is read through
-- the assignment of m and through the type of h, respectively.
run_meta do
  let α ← mkFreshExprMVar (mkSort 1)
  let nat := mkConst ``Nat
  let g ← mkFreshFVarId
  let ty ← mkArrow nat (mkSort 1)
  let value := mkLambda `x .default nat (← mkArrow nat α)
  let original := (← getLCtx).mkLetDecl g `g ty value
  let (m, h) ← withLCtx' original do
    let m ← mkFreshExprMVar ty
    m.mvarId!.assign (mkFVar g)
    let h ← mkFreshExprMVar (mkApp (mkFVar g) (mkNatLit 0))
    return (m, h)
  let saved ← getMCtx
  α.mvarId!.assign nat
  let resolved ← instantiateLCtxMVars original
  let check (ctx : LocalContext) (expected : Expr) := withLCtx' ctx do
    let arg := mkNatLit 1
    let arrow ← mkArrow nat expected
    unless (← inferType (mkApp h arg)) == expected do
      throwError "inferred a result type from a different local context"
    unless (← whnf (mkApp m arg)) == arrow do
      throwError "unfolded an assignment in a different local context"
    unless (← whnfCore (mkApp m arg)) == arrow do
      throwError "whnfCore unfolded an assignment in a different local context"
  check original α
  check resolved nat
  check original α
  setMCtx saved
  check resolved nat
  check original α
  -- Type-checking this assignment must unfold g in the resolved context.
  withLCtx' resolved do
    unless ← isDefEq h (mkLambda `n .default nat (mkBVar 0)) do
      throwError "could not assign the identity"
    if ← α.mvarId!.isAssigned then
      throwError "assigned a metavariable in the original declaration of g"
  α.mvarId!.assign nat

-- Read-only metavariables with the same type are equal by proof irrelevance
-- exactly when that type is a proposition in the active context.
run_meta do
  let nat := mkConst ``Nat
  let f ← mkFreshFVarId
  let ctx := (← getLCtx).mkLocalDecl f `f (← mkArrow nat (mkSort 0))
  let other := (← getLCtx).mkLocalDecl f `f (← mkArrow nat (mkSort 1))
  let (x, y) ← withLCtx' ctx do
    let ty := mkApp (mkFVar f) (mkNatLit 0)
    let x ← mkFreshExprMVar ty
    let y ← mkFreshExprMVar ty
    unless ← isProof x do throwError "expected a proof"
    return (x, y)
  let check (lc : LocalContext) (expected : Bool) := withLCtx' lc do
    withNewMCtxDepth do
      unless (← isDefEq x y) == expected do
        throwError "used proof irrelevance in the wrong local context"
  check other false
  check ctx true
  check other false

-- Here the entire function type is only visible after unfolding g.
run_meta do
  let nat := mkConst ``Nat
  let g ← mkFreshFVarId
  let α ← mkFreshExprMVar (mkSort 1)
  let family ← mkArrow nat (mkSort 1)
  let original := (← getLCtx).mkLetDecl g `g family (mkLambda `i .default nat α)
  let h ← withLCtx' original do
    let h ← mkFreshExprMVar (mkApp (mkFVar g) (mkNatLit 0))
    discard <| whnf (← inferType h)
    return h
  let saved ← getMCtx
  α.mvarId!.assign (← mkArrow nat nat)
  let resolved ← instantiateLCtxMVars original
  setMCtx saved
  withLCtx' resolved do
    let ok ← withConfig (fun c => { c with constApprox := true }) <| isDefEq (mkApp h (mkNatLit 1)) (mkNatLit 2)
    unless ok do throwError "could not abstract the constant function"
    if ← α.mvarId!.isAssigned then throwError "assigned a metavariable in the old type"
  α.mvarId!.assign (← mkArrow nat nat)
