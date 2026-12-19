import Batteries.Linter.UnnecessarySeqFocus
import Mathlib.Tactic.Linter.UnusedTactic
import Mathlib.Tactic.Use
import Mathlib.Util.Notation3
import Mathlib.Data.Set.Insert
import Qq

-- The linters reading info trees see stock's: `<;>`'s nodes on the path Batteries' linter walks (the macro's node
-- names it, the `focus` token and the separators have nodes of their own), and the tactic blocks Lean code's terms
-- postpone, which fill the holes of its trees.

set_option linter.unusedTactic true

/--
warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
---
warning: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : True := by apply id <;> trivial

/--
warning: Code element could be more specific.

Hint: Insert a role to document it:

  - local notation3 "ONE" => (⟨1, by decide⟩ : {n : Nat // n < 2})
  + {kw (of := Mathlib.Notation3.notation3)}local notation3 "ONE" => (⟨1, by decide⟩ : {n : Nat // n < 2})

  - local notation3 "ONE" => (⟨1, by decide⟩ : {n : Nat // n < 2})
  + {lit}local notation3 "ONE" => (⟨1, by decide⟩ : {n : Nat // n < 2})
-/
#guard_msgs (whitespace := lax) in
local notation3 "ONE" => (⟨1, by decide⟩ : {n : Nat // n < 2})

#guard_msgs in
example : ∃ n ∈ ({1} : Set Nat), n = 1 := by
  use 1, by simp

-- A term Lean code postponed and elaborated again keeps the tree of the elaboration that succeeded in its hole: the
-- binder's use in the quotation stays visible to the unused variables linter.
open Qq Lean Meta in
#guard_msgs in
def quotedMatchBinder (e : Q(Nat)) : MetaM Q(Nat) := do
  match e with
  | ~q($a + 1) =>
    let some p ← pure (some a) | return e
    return q($p * 2)
  | _ => return e

-- A command's `cmdPos` is where the top-level command begins: its first token, the guard's for a guarded command.
open Lean Elab Command in
#eval (addLinter { name := `cmdPosProbe, run := fun stx => do
  if stx.isOfKind ``Lean.Parser.Command.declaration then
    logInfo m!"cmdPos is the command's first token: {(← read).cmdPos == stx.getPos?.getD 0}" } : IO Unit)

/-- A documented definition. -/
def documented : Nat := 1

/-- info: cmdPos is the command's first token: false -/
#guard_msgs in
def guarded : Nat := 1
