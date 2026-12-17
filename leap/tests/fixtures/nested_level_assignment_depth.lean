import Lean

open Lean Meta

run_meta do
  let outer ← mkFreshLevelMVar
  withNewMCtxDepth do
    let inner ← mkFreshLevelMVar
    withNewMCtxDepth (allowLevelAssignments := true) do
      guard !(← isLevelDefEq outer .zero)
      guard (← isLevelDefEq inner .zero)
    guard !(← isLevelDefEq outer .zero)
  guard (← isLevelDefEq outer .zero)
