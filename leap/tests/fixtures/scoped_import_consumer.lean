import CompPoly.Bivariate.CMvEquiv

open Lean
/-- info: before 4 1002 14 -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo m!"before {delayedScope.getState env} {customScope.getState env} {customFullScope.getState env}"
section
open scoped LateOpen
/-- info: active 435 100213 1490 -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo m!"active {delayedScope.getState env} {customScope.getState env} {customFullScope.getState env}"
end
/-- info: after 4 1002 14 -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo m!"after {delayedScope.getState env} {customScope.getState env} {customFullScope.getState env}"
