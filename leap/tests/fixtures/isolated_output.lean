import Lean
open Lean Elab Tactic

elab "write_parts" : tactic => do
  IO.print "first"
  dbg_trace " second"
  logInfo "logged"

/--
@ +2:30...41
info: logged
---
@ +1:0...*
info: first second
-/
#guard_msgs (positions := true) in
/-- A proof elaborated in its own snapshot task. -/
theorem example₁ : True := by write_parts; trivial

example : True := by write_parts; trivial

set_option stderrAsMessages false
example : True := by write_parts; trivial
