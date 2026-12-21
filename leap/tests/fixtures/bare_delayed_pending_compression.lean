import Lean.Elab.BuiltinCommand
import Lean.Meta.Basic

open Lean Meta

-- A bare delayed metavariable `?delayed #[] := ?pending` survives `instantiateMVars`
-- unchanged, but Pass 1 (`instantiate_direct_fn::visit_mvar`) still compresses its
-- pending assignment `?pending := ?x` (`?x := Nat`) back into `mctx.eAssignment`,
-- on both the active context (`instantiateMVars`) and a saved context (`instantiateMVarsCore`).
run_meta do
  let checkPath (savedPath : Bool) (label : String) : MetaM Unit := do
    let saved ← getMCtx
    let u ← mkFreshLevelMVar
    let x ← mkFreshExprMVar (mkSort u)
    let pending ← mkFreshExprMVar (mkSort u)
    let delayed ← mkFreshExprMVar (mkSort u)
    if savedPath then
      for _ in [:70] do
        let _ ← mkFreshExprMVar (mkSort u)
    assignDelayedMVar delayed.mvarId! #[] pending.mvarId!
    guard ((← instantiateMVars delayed) == delayed)
    x.mvarId!.assign (mkConst ``Nat)
    pending.mvarId!.assign x
    let pCtx ← getMCtx
    let (res, mctxOut) ←
      if savedPath then
        setMCtx saved
        for _ in [:70] do
          let _ ← mkFreshExprMVar (mkSort u)
        pure (instantiateMVarsCore pCtx delayed)
      else
        let r ← instantiateMVars delayed
        pure (r, ← getMCtx)
    unless res == delayed do
      throwError "{label}: expected bare delayed mvar {delayed}, got {res}"
    let some actual := mctxOut.eAssignment.find? pending.mvarId!
      | throwError "{label}: missing pending assignment"
    unless actual == mkConst ``Nat do
      throwError "{label}: expected Nat, got {actual}"
    logInfo m!"{label}: ok"
    setMCtx saved
  checkPath false "active"
  checkPath true "saved"
