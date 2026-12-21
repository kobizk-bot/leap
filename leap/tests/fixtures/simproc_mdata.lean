import Lean

open Lean Meta Simp

/- Native `let_expr`-based simprocs (`reduceIte`, `reduceDIte`, `reduceCtorEq`, `USize.reduceToNat`,
`Nat.reducePow`, `Int.reduceNeg`, ...) match through outer `MData` annotations, matching stock Lean. -/
#eval show MetaM Unit from do
  let m : MData := ({} : KVMap).insert `save_info (.ofBool true)
  let eIte := mkApp5 (mkConst ``ite [1]) (mkConst ``String)
    (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst ``Bool.false) (mkConst ``Bool.true))
    (mkApp2 (mkConst ``instDecidableEqBool) (mkConst ``Bool.false) (mkConst ``Bool.true))
    (mkStrLit "lam") (mkStrLit "forallE")
  let eWrapped := Expr.mdata m eIte
  let eqExpr := mkApp3 (mkConst ``Eq [1]) (mkConst ``String) eWrapped (mkStrLit "bvar")
  let ctx ← Simp.mkContext
  let methods ← Simp.mkDefaultMethods
  let (r1, _) ← Simp.main eWrapped ctx (methods := methods)
  let (r2, _) ← Simp.main eqExpr ctx (methods := methods)
  -- Over-applied `ite` under outer `MData` keeps the outer `MData` (stock `getMatchWithExtra` checks `e.isApp`).
  let fnIte := mkApp5 (mkConst ``ite [1]) (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
    (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst ``Bool.true) (mkConst ``Bool.true))
    (mkApp2 (mkConst ``instDecidableEqBool) (mkConst ``Bool.true) (mkConst ``Bool.true))
    (mkLambda `x .default (mkConst ``Nat) (mkBVar 0))
    (mkLambda `x .default (mkConst ``Nat) (mkNatLit 0))
  let overOuter := Expr.mdata m (mkApp fnIte (mkNatLit 7))
  let overInner := mkApp (Expr.mdata m fnIte) (mkNatLit 7)
  let (r3, _) ← Simp.main overOuter ctx (methods := methods)
  let (r4, _) ← Simp.main overInner ctx (methods := methods)
  -- `reduceCtorEq` under `MData`.
  let ctorEq := Expr.mdata m (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst ``Bool.true) (mkConst ``Bool.false))
  let (r5, _) ← Simp.main ctorEq ctx (methods := methods)
  -- `USize.reduceToNat` under `MData`.
  let usizeToNat := Expr.mdata m (mkApp (mkConst ``USize.toNat) (toExpr (5 : USize)))
  let (r6, _) ← Simp.main usizeToNat ctx (methods := methods)
  -- `Nat.reducePow` under `MData`.
  let natPow := Expr.mdata m (mkApp6 (mkConst ``HPow.hPow [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
    (mkApp2 (mkConst ``instHPow [0, 0]) (mkConst ``Nat) (mkConst ``instPowNat))
    (toExpr (2 : Nat)) (toExpr (3 : Nat)))
  let (r7, _) ← Simp.main natPow ctx (methods := methods)
  -- `Nat.reduceAdd` uses `isAppOfArity` in stock Lean, so outer `MData` is preserved around the result.
  let natAdd := Expr.mdata m (mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
    (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat))
    (toExpr (2 : Nat)) (toExpr (3 : Nat)))
  let (r8, _) ← Simp.main natAdd ctx (methods := methods)
  -- Operand-level `MData`: `getNatValue?`, `getOfNatValue?`, and `getIntValue?` consume `MData` on operands.
  let natAddOp := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
    (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat))
    (toExpr (2 : Nat)) (Expr.mdata m (toExpr (3 : Nat)))
  let (r9, _) ← Simp.main natAddOp ctx (methods := methods)
  let usizeOp := mkApp (mkConst ``USize.toNat) (Expr.mdata m (toExpr (5 : USize)))
  let (r10, _) ← Simp.main usizeOp ctx (methods := methods)
  let intNegOp := mkApp3 (mkConst ``Neg.neg [0]) (mkConst ``Int) (mkConst ``Int.instNegInt)
    (Expr.mdata m (toExpr (3 : Int)))
  let (r11, _) ← Simp.main intNegOp ctx (methods := methods)
  let intNegZeroOp := mkApp3 (mkConst ``Neg.neg [0]) (mkConst ``Int) (mkConst ``Int.instNegInt)
    (Expr.mdata m (toExpr (0 : Int)))
  let (r12, _) ← Simp.main intNegZeroOp ctx (methods := methods)
  IO.println s!"r1={repr r1.expr}"
  IO.println s!"r2={repr r2.expr}"
  IO.println s!"r3_mdata={r3.expr.isMData} r4_mdata={r4.expr.isMData}"
  IO.println s!"r5={repr r5.expr}"
  IO.println s!"r6_mdata={r6.expr.isMData}"
  IO.println s!"r7_mdata={r7.expr.isMData}"
  IO.println s!"r8_mdata={r8.expr.isMData}"
  IO.println s!"r9={repr r9.expr}"
  IO.println s!"r10={repr r10.expr}"
  IO.println s!"r11={repr r11.expr}"
  IO.println s!"r12={repr r12.expr}"
