import Lean
open Lean Elab Meta Command

/-!
A non-reducing `whnf` (such as descending a chain of stuck `PProd` projections during `isDefEq` and `getStuckMVar?`)
allocates far fewer heartbeats in stock Lean than a reducing step (~7 vs ~200+ raw heartbeats). Checking `isDefEq` on
deep `PProdN.proj` chains stays within stock's heartbeat budget.
-/

set_option maxHeartbeats 2500 in
run_cmd liftTermElabM do
  let fTy ← mkArrow (.const ``Nat []) (.const ``Nat [])
  let types := Array.replicate 70 fTy
  let bigTy ← PProdN.pack (.succ .zero) types
  withLocalDeclD `fs bigTy fun fs => do
    let p61 := PProdN.proj 70 61 bigTy fs
    let p63 := PProdN.proj 70 63 bigTy fs
    let p66 := PProdN.proj 70 66 bigTy fs
    if (← isDefEq p61 p63) then
      throwError "expected distinct projections to be unequal"
    if (← withTransparency .instances <| isDefEq p63 p66) then
      throwError "expected distinct projections to be unequal at instances transparency"
