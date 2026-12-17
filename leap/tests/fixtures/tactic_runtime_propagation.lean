import Lean.Elab.Tactic.Basic

open Lean Elab Tactic

elab "logAndFail" : tactic => do
  logInfo "ordinary-attempt-log"
  throwError "ordinary failure"

elab "logAndTimeout" : tactic => do
  logInfo "before-heartbeat-limit"
  Core.throwMaxHeartbeat `tactic_runtime_propagation `maxHeartbeats 1000

elab "logAndRecDepth" : tactic => do
  logInfo "before-rec-depth-limit"
  throwMaxRecDepthAt (← getRef)

elab "spin" : tactic => do
  let _ := (List.range 200).map (· + 1)
  pure ()

/--
info: ordinary-ok
-/
#guard_msgs in
theorem ordinary_backtracking : True ∧ True := by
  constructor
  · repeat' logAndFail
    repeat logAndFail
    try logAndFail
    exact trivial
  · exact trivial
  run_tac logInfo "ordinary-ok"

#guard_msgs in
theorem any_goals_ordinary_backtracking : True ∧ True := by
  constructor
  any_goals (first | exact trivial | logAndFail)

/--
info: before-heartbeat-limit
---
error: (deterministic) timeout at `tactic_runtime_propagation`, maximum number of heartbeats (1) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
theorem repeat_prime_heartbeat : True := by
  repeat' logAndTimeout

/--
info: before-heartbeat-limit
---
error: (deterministic) timeout at `tactic_runtime_propagation`, maximum number of heartbeats (1) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
theorem repeat_heartbeat : True := by
  repeat logAndTimeout

/--
info: before-heartbeat-limit
---
error: (deterministic) timeout at `tactic_runtime_propagation`, maximum number of heartbeats (1) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
theorem any_goals_heartbeat : True ∧ True := by
  constructor
  any_goals logAndTimeout

/--
info: before-heartbeat-limit
---
error: (deterministic) timeout at `tactic_runtime_propagation`, maximum number of heartbeats (1) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
theorem repeat_prime_second_goal_heartbeat : (1 = 1) ∧ True := by
  constructor
  repeat' (first | (guard_target =ₛ (1 = 1); rfl) | logAndTimeout)

/--
info: before-rec-depth-limit
---
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
theorem repeat_prime_rec_depth : True := by
  repeat' logAndRecDepth

/--
info: before-rec-depth-limit
---
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
theorem repeat_rec_depth : True := by
  repeat logAndRecDepth

/--
info: before-rec-depth-limit
---
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
theorem any_goals_rec_depth : True ∧ True := by
  constructor
  any_goals logAndRecDepth

/--
info: before-rec-depth-limit
---
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
theorem try_rec_depth : True := by
  try logAndRecDepth

/--
error: (deterministic) timeout at `«tactic execution»`, maximum number of heartbeats (20) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 20 in
theorem real_repeat_prime_heartbeat : True := by
  repeat' spin

/--
error: (deterministic) timeout at `«tactic execution»`, maximum number of heartbeats (20) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 20 in
theorem real_repeat_heartbeat : True := by
  repeat spin
