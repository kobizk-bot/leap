module
public meta import Lean.Elab.Tactic.BuiltinTactic
public meta import Lean.Elab.Command
public section

/-! Without `Elab.async`, a command's linters run in place, before the snapshot tasks of the theorems it elaborates
under `set_option Elab.async true in` are done: they see their proofs' info trees as `elabAsync`'s holes, and report
before the proofs' messages. -/

open Lean Elab Command in
elab "asyncOptionWrap " c:command : command => elabCommand c

open Lean Elab Command in
elab "asyncOptionTwice " c1:command " then " c2:command : command => do elabCommand c1; elabCommand c2

-- Commands Lean code elaborates keep their proofs' trees behind holes of their own, filled when the linters wait.
asyncOptionTwice theorem asyncOptionFirst (h : True) : True := by exact h
  then theorem asyncOptionSecond (k : True) (j : True) : True := by exact k

set_option Elab.async false

asyncOptionWrap set_option Elab.async true in theorem asyncOptionWrapped (h : True) : True := by exact h

set_option Elab.async true in
theorem asyncOptionHole (h : True) : True := by exact h

set_option Elab.async true in
theorem asyncOptionOrder (h : True) : True := by
  run_tac do Lean.logWarning "proof"
  trivial

set_option Elab.async true in
theorem asyncOptionFrozen (h : True) (b : Bool) : True := match b with | true => h | false => h

/--
warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
set_option Elab.async true in
theorem asyncOptionGuard (h : True) : True := by exact h
