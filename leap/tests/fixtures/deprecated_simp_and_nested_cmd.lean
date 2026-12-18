import Lean

/-! Deprecated declarations suppress deprecation warnings while elaborating both their bodies
and their deferred attributes (e.g. `@[simp]`), and nested commands elaborated via `elabCommand`
preserve outer declaration compile work (`SavedCommandWork`). -/

@[deprecated "use newFn" (since := "2026-01-01")]
def oldFn (n : Nat) : Nat := n

#guard_msgs in
@[deprecated "use newThm" (since := "2026-01-01"), simp]
theorem oldThm (n : Nat) : oldFn n = n := rfl

/--
warning: `oldFn` has been deprecated: use newFn
-/
#guard_msgs in
theorem nonDeprecatedUsesOld (n : Nat) : oldFn n = n := rfl

open Lean Elab Command in
elab "#run_nested_def" : command => do
  let id := mkIdent `nestedHelper
  elabCommand (← `(command| def $id : Nat := 7))

#run_nested_def

example : nestedHelper = 7 := rfl
