import CompPoly.Bivariate.Bytes
import Lean.Meta.Basic

/-! Imported definitions and theorems hold lazy value roots (`K_LAZY_EXPR`). Building an `Expr.app`, taking
`getAppFn` / `getAppFn'`, or searching with `find?` / `findExt?` must preserve the root's pointer identity (and for
composite roots, match their projected children), as `AlphaShareCommon` and `grind`'s pointer-keyed E-graph require. -/

open Lean Meta in
run_meta do
  let env ← getEnv
  for name in [``LazyValueIdentity.TagAlias, ``LazyValueIdentity.trivialProof] do
    let some info := env.find? name | throwError "missing {name}"
    let val ← match info with
      | .defnInfo v => pure v.value
      | .thmInfo v => pure v.value
      | _ => throwError "no value for {name}"
    let f := mkConst ``List [.zero]
    let a := mkConst ``Nat []
    unless ptrEq (mkApp f val).appArg! val do
      throwError "{name}: (mkApp f val).appArg! lost lazy root identity"
    unless ptrEq (mkApp val a).appFn! val do
      throwError "{name}: (mkApp val a).appFn! lost lazy root identity"
    unless ptrEq val.getAppFn val do
      throwError "{name}: val.getAppFn lost lazy root identity"
    unless ptrEq val.getAppFn' val do
      throwError "{name}: val.getAppFn' lost lazy root identity"
    match val.find? (fun _ => true) with
    | some found =>
      unless ptrEq found val do
        throwError "{name}: val.find? lost lazy root identity"
    | none =>
      throwError "{name}: val.find? returned none"
  let some (.defnInfo appInfo) := env.find? ``LazyValueIdentity.appVal | throwError "missing appVal"
  let appVal := appInfo.value
  unless ptrEq appVal.getAppFn appVal.appFn! do
    throwError "appVal.getAppFn does not match appVal.appFn!"
  match appVal.find? (fun e => e.isConstOf ``Nat.succ) with
  | some found =>
    unless ptrEq found appVal.appFn! do
      throwError "appVal.find? child does not match appVal.appFn!"
  | none =>
    throwError "appVal.find? missed Nat.succ"

theorem lazy_abbrev_grind_congr
    (f : LazyValueIdentity.Wrapped LazyValueIdentity.Tag → Nat)
    (a : LazyValueIdentity.Wrapped LazyValueIdentity.TagAlias)
    (b : LazyValueIdentity.Wrapped LazyValueIdentity.Tag)
    (h : a = b) : f a = f b := by
  grind
