import Lean.Elab.Syntax
import Lean.Elab.Tactic.BuiltinTactic

open Lean Elab Command in
elab "#command_order " cmd:command : command => do
  elabCommand cmd
  logInfo "outer command"

set_option Elab.async true in
/--
info: outer command
---
info: theorem body
-/
#guard_msgs in
#command_order theorem nestedTaskOrder : True := by
  run_tac Lean.logInfo "theorem body"
  trivial
