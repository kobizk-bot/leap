import Lean.Elab.BuiltinCommand
import Lean.Meta.InferType

open Lean Meta

-- The two contexts share free variable IDs. Only one has substituted the assignment
-- in the type of f and the value of g.
run_meta do
  let α ← mkFreshExprMVar (mkSort 1)
  let nat := mkConst ``Nat
  let f ← mkFreshFVarId
  let g ← mkFreshFVarId
  let body (t : Expr) := mkLambda `y .default nat t
  let lctx := (← getLCtx).mkLocalDecl f `f (← mkArrow nat α)
  let original := lctx.mkLetDecl g `g (← mkArrow nat (← mkArrow nat (mkSort 1))) (mkLambda `x .default nat (body α))
  let saved ← getMCtx
  α.mvarId!.assign nat
  let resolved ← instantiateLCtxMVars original

  -- Use distinct applications so each call reads its own declaration.
  let check (ctx : LocalContext) (i : Nat) (expected : Expr) := withLCtx' ctx do
    let arg := mkNatLit i
    unless (← inferType (mkApp (mkFVar f) arg)) == expected do
      throwError "unexpected result type for f {i}"
    unless (← whnf (mkApp (mkFVar g) arg)) == body expected do
      throwError "unexpected value for g {i}"
  check original 0 α
  check resolved 1 nat
  check original 2 α
  setMCtx saved
  check resolved 3 nat
  check original 4 α
  α.mvarId!.assign nat
