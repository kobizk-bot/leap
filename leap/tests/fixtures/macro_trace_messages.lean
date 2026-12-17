import Lean

/-! A macro's `Macro.trace` messages are traced after its expansion, as `liftMacroM` adds them. -/

open Lean in
macro "tstMacroTrace" : term => do
  Macro.trace[Meta.debug] "macro tst executed"
  `(0)

/--
info: 0 : Nat
---
trace: [Meta.debug] macro tst executed
-/
#guard_msgs in
set_option trace.Meta.debug true in
#check tstMacroTrace

/-- info: 0 : Nat -/
#guard_msgs in
#check tstMacroTrace
