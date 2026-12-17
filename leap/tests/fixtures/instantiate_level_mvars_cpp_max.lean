import Lean
open Lean Meta

universe u

-- Metavariables Lean code assigns, instantiated in a term Lean code made: the changed `max` is rebuilt as the C++
-- `mk_max` of `instantiateMVars` builds it, which keeps `max 1 (u+1)` (`mkLevelMax'` would give `u+1`).
/-- info: [max 1 (u + 1)] -/
#guard_msgs in
run_meta do
  let v ← mkFreshLevelMVar
  let m ← mkFreshExprMVar (mkConst ``Nat)
  m.mvarId!.assign (mkNatLit 0)
  assignLevelMVar v.mvarId! (mkLevelSucc (mkLevelParam `u))
  let e := mkApp (mkConst ``id [mkLevelMax Level.one v]) m
  let e ← instantiateMVars e
  logInfo m!"{e.getAppFn.constLevels!}"
