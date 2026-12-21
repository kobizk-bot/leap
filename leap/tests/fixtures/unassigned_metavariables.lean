import Lean.Elab.BuiltinCommand
import Lean.Meta.Basic

open Lean Meta

run_meta do
  let u ← mkFreshLevelMVar
  let v ← mkFreshLevelMVar
  let .mvar uid := u | failure
  let .mvar vid := v | failure
  let x ← mkFreshExprMVar (mkSort u)
  let original ← getMCtx
  guard ((← instantiateMVars x) == x)
  guard ((← instantiateLevelMVars u) == u)
  let list := mkConst ``List [u]
  guard ((← instantiateMVars list) == list)
  assignLevelMVar uid v
  assignLevelMVar vid Level.one
  x.mvarId!.assign (mkConst ``Nat)
  guard ((instantiateExprMVarsImp original x).2 == x)
  guard ((instantiateLevelMVarsImp original u).2 == u)
  guard ((← instantiateMVars x) == mkConst ``Nat)
  guard ((← instantiateLevelMVars u) == Level.one)
  guard ((← instantiateMVars list) == mkConst ``List [Level.one])
  let nat := mkConst ``Nat
  let delayed ← mkFreshExprMVar (← mkArrow nat nat)
  withLocalDeclD `a nat fun a => do
    let pending ← mkFreshExprMVar nat
    assignDelayedMVar delayed.mvarId! #[a] pending.mvarId!
    let waiting ← getMCtx
    guard ((← instantiateMVars delayed) == delayed)
    let app := mkApp delayed (mkNatLit 3)
    guard ((← instantiateMVars app) == app)
    pending.mvarId!.assign a
    guard ((← instantiateMVars app) == mkNatLit 3)
    guard ((instantiateExprMVarsImp waiting app).2 == app)
