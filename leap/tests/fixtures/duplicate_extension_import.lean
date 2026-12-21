import CompPoly.Bivariate.Bytes

open Lean

run_cmd do
  unless independent.getState (← getEnv) == 0 do
    throwError "failed registration changed the installed extension"
