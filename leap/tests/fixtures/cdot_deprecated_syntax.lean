/-! The `·` function of a parenthesized term rebuilds each node it passes through at the node's own position, as
synthetic (`expandCDot?`): a deprecated syntax inside it is reported at the macro that made it. -/

syntax (name := oldSkip) "old_skip" : tactic
macro_rules | `(tactic| old_skip) => `(tactic| skip)
deprecated_syntax oldSkip "use `skip`" (since := "2026-12-05")

/--
@ +1:23...45
warning: macro 'Lean.Parser.Term.paren' produces deprecated syntax 'oldSkip': use `skip`

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs (positions := true) in
example : Nat → Nat := (by old_skip; exact ·)

/--
@ +1:35...43
warning: syntax 'oldSkip' has been deprecated: use `skip`

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs (positions := true) in
example : Nat → Nat := fun x => by old_skip; exact x
