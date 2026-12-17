module
public meta import Lean.DocString
public meta import Lean.Elab.Command
public section

open Lean Elab Command

/-! Restoring a saved state brings back the pending synthetic metavariables it was saved with, also when the native
steps since left the metavariable context as it was: `#eval` of a term in an unknown monad fails to synthesize its
instances, restores the state and retries with `CommandElabM`, which synthesizes them. -/

def documented := 0

#eval addDocStringCore ``documented "Documented."

/-- info: Documented. -/
#guard_msgs in
#eval show CommandElabM Unit from do
  (← findDocString? (← getEnv) ``documented).forM (logInfo ·)

/-- info: hinted -/
#guard_msgs in
#eval logInfo m!"hinted"
