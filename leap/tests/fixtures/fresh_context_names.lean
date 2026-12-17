module
public meta import Lean.Elab.Command

open Lean Meta

/-! Lean code that runs a `MetaM` on a fresh metavariable context, as `#eval` and `run_meta` do, names the
metavariables it makes from that context's counters: the first is `?m.1` and `?u.1`, also after native steps and
next to metavariables a native step makes. -/

meta def freshNames : MetaM Unit := do
  let u ← mkFreshLevelMVar
  let a ← mkFreshExprMVar (mkSort u)
  let b ← mkFreshExprMVar a
  discard <| isDefEq (← inferType b) a
  let c ← mkFreshExprMVar (mkConst ``Nat)
  let (xs, _, _) ← forallMetaTelescope (← inferType (mkConst ``Nat.add_comm))
  let d ← mkFreshExprMVar (mkConst ``Nat)
  logInfo m!"{a} {b} {c} {xs} {d} {mkSort u}"

/-- info: ?m.1 ?m.2 ?m.3 [?n, ?m] ?m.6 Sort ?u.1 -/
#guard_msgs in
#eval freshNames

/-- info: ?m.1 ?m.2 ?m.3 [?n, ?m] ?m.6 Sort ?u.1 -/
#guard_msgs in
run_meta freshNames
