import CompPoly.Bivariate.CMvEquiv

open Lean
/-- info: before 4 1102 14 -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo m!"before {delayedScope.getState env} {customScope.getState env} {customFullScope.getState env}"
section
open scoped LateOpen
/-- info: active 435 110213 1490 -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo m!"active {delayedScope.getState env} {customScope.getState env} {customFullScope.getState env}"
end

namespace LateOpen
run_cmd delayedScope.add 6 .scoped
run_cmd customScope.add 6 .scoped
run_cmd customFullScope.add 6 .scoped
end LateOpen
run_cmd delayedScope.add 4 .global
run_cmd customScope.add 4 .global
run_cmd customFullScope.add 4 .global

/-- info: summaries 17 105 -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  logInfo m!"summaries {independent.getState env} {summarized.getState env}"
run_cmd summarized.add 7 .global
