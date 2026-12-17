module
public meta import Lean.Elab.Command
public section

open Lean

structure WideProjectionPair where
  first : Nat
  second : Nat

run_meta do
  let env ← getEnv
  let pair := mkApp2 (mkConst ``WideProjectionPair.mk) (mkRawNatLit 7) (mkRawNatLit 9)
  for index in [0, 1] do
    let .ok type := Kernel.check env {} (mkProj ``WideProjectionPair index pair)
      | throwError "kernel refused field index {index}"
    unless type == mkConst ``Nat do
      throwError "unexpected type of field index {index}"
  for index in [4294967296, 4294967297, 18446744073709551616] do
    let projection := mkProj ``WideProjectionPair index pair
    let .error (.invalidProj _ _ rejected) := Kernel.check env {} projection
      | throwError "expected invalid projection at field index {index}"
    unless rejected == projection do
      throwError "kernel changed the rejected projection"
    let .ok stuck := Kernel.whnf env {} projection
      | throwError "kernel failed to normalize field index {index}"
    unless stuck == projection do
      throwError "kernel changed the stuck projection"
    let .ok true := Kernel.isDefEq env {} projection projection
      | throwError "kernel did not recognize the same wide projection"
    let distinct := mkProj ``WideProjectionPair (index + 1) pair
    let .error (.invalidProj ..) := Kernel.isDefEq env {} projection distinct
      | throwError "kernel compared distinct wide projections without rejecting their index"

  let ty := mkConst ``WideProjectionPair
  let operand := .letE `x ty pair (.bvar 0) false
  let body := mkProj ``WideProjectionPair (2 ^ 80) (.bvar 0)
  let application := mkApp (.lam `x ty body .default) operand
  let .ok stuck := Kernel.whnf env {} application
    | throwError "kernel failed to substitute the operand of a wide projection"
  unless stuck == mkProj ``WideProjectionPair (2 ^ 80) operand do
    throwError "kernel reduced the operand of a wide projection"
