module
public meta import Lean.Elab.Command

open Lean Elab Command Meta Term

elab "logFreshHole" : term => do
  let hole ← mkFreshExprMVar (mkConst ``Nat)
  logInfo m!"{hole}"
  pure (mkNatLit 0)

/--
info: ?m.1
---
info: ?m.1
-/
#guard_msgs in
run_cmd do
  elabCommand (← `(example : Nat := logFreshHole))
  elabCommand (← `(example : Nat := logFreshHole))
