module

public import CompPoly.Bivariate.Bytes
public meta import Lean.Elab.Command

open Lean in
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  return ((← getEnv).getModuleIdxFor? `heldFixtureBound.congr_simp).isSome
