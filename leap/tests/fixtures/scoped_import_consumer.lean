import CompPoly.Bivariate.Kronecker

open Lean
/-- info: before 52 12126 14 -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo m!"before {delayedScope.getState env} {customScope.getState env} {customFullScope.getState env}"
section
open scoped LateOpen
/-- info: active 55022 12126136 14913 -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo m!"active {delayedScope.getState env} {customScope.getState env} {customFullScope.getState env}"
end
/-- info: after 52 12126 14 -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo m!"after {delayedScope.getState env} {customScope.getState env} {customFullScope.getState env}"

/-- info: summaries 17 212 -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo m!"summaries {independent.getState env} {summarized.getState env}"
