module

public meta import Lean.Meta.Tactic.Simp.Simproc
public import CompPoly.Bivariate.Bytes

public meta section

open Lean Meta

/-! One `attribute` command adds several simprocs to a simproc set its Lean code registered: each addition's
frame takes up the records the earlier ones logged, which hold the simprocs themselves. -/

def simprocSetFixtureProc : Simp.Simproc := fun _ => return .continue

simproc_decl simprocSetFixtureEq (Eq _ _) := simprocSetFixtureProc
simproc_decl simprocSetFixtureLe (LE.le _ _) := simprocSetFixtureProc
simproc_decl simprocSetFixtureLt (LT.lt _ _) := simprocSetFixtureProc

attribute [simproc_set_fixture] simprocSetFixtureEq simprocSetFixtureLe simprocSetFixtureLt

/-- info: [simprocSetFixtureEq, simprocSetFixtureLe, simprocSetFixtureLt] -/
#guard_msgs in
run_meta do
  let some ext ← Simp.getSimprocExtension? `simproc_set_fixture | throwError "no simproc set"
  let names := (ext.getState (← getEnv)).simprocNames
  logInfo m!"{[``simprocSetFixtureEq, ``simprocSetFixtureLe, ``simprocSetFixtureLt].filter names.contains}"
