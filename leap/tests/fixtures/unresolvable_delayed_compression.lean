import Lean.Elab.BuiltinCommand
import Lean.Meta.Basic

open Lean Meta

-- An unresolvable delayed metavariable `?d1 [x] := ?p` whose pending assignment
-- `?p := (?d2 Prop) (?q ?u)` has both a pass-1 direct assignment (`?q := Prop`),
-- a pass-2 resolvable inner delayed assignment (`?d2 [y] := ?p2`, `?p2 := y`),
-- and an unassigned metavariable `?u`. Pass-2 outer-mode normalization must
-- apply both pass-1 and pass-2 before writing `?p`'s assignment back to the
-- `MetavarContext` (`Prop (Prop ?u)`), on both the synced and disjoint-context paths.
run_meta do
  let prop := mkSort 0
  let type0 := mkSort 1
  let checkPath (disjoint : Bool) (label : String) : MetaM Unit := do
    let saved ← getMCtx
    let fx ← mkFreshFVarId
    let fy ← mkFreshFVarId
    let lctx := ((← getLCtx).mkLocalDecl fx `x type0).mkLocalDecl fy `y type0
    let (d1, p, u, pCtx) ← withLCtx' lctx do
      let d1 ← mkFreshExprMVar (← mkArrow type0 type0)
      let p ← mkFreshExprMVar type0
      let d2 ← mkFreshExprMVar (← mkArrow type0 type0)
      let p2 ← mkFreshExprMVar type0
      let q ← mkFreshExprMVar type0
      let u ← mkFreshExprMVar type0
      if disjoint then
        for _ in [:70] do
          let _ ← mkFreshExprMVar type0
      q.mvarId!.assign prop
      p2.mvarId!.assign (mkFVar fy)
      assignDelayedMVar d2.mvarId! #[mkFVar fy] p2.mvarId!
      p.mvarId!.assign (mkApp (mkApp d2 prop) (mkApp q u))
      assignDelayedMVar d1.mvarId! #[mkFVar fx] p.mvarId!
      return (d1, p, u, ← getMCtx)
    let mctxOut ←
      if disjoint then
        -- Switch the active `MetavarContext` back to `saved` and declare >64 fresh mvars
        -- so `pCtx` is disjoint from the active top version and takes the unsynced path.
        setMCtx saved
        withLCtx' lctx do
          for _ in [:70] do
            let _ ← mkFreshExprMVar type0
          pure ()
        let (_, mctxOut) := instantiateMVarsCore pCtx (mkApp d1 prop)
        pure mctxOut
      else
        let _ ← instantiateMVars (mkApp d1 prop)
        getMCtx
    let expected := mkApp prop (mkApp prop u)
    let some actual := mctxOut.eAssignment.find? p.mvarId!
      | throwError "{label}: missing pending assignment"
    unless actual == expected do
      throwError "{label}: expected {expected}, got {actual}"
    logInfo m!"{label}: ok"
    setMCtx saved
  checkPath false "synced"
  checkPath true "unsynced"
