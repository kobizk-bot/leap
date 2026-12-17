import Lean

/-! `deprecated_syntax`'s `linter.deprecated.syntax` warning at every elaboration step of a deprecated kind: at the
syntax the user wrote, else at the macro that produced it (`expandParen` among them), in terms, tactics and commands;
not inside a `@[deprecated]` declaration. -/

syntax "oldThing" : term
macro_rules | `(oldThing) => `(42)
deprecated_syntax termOldThing "use `42` instead" (since := "2026-03-24")
syntax "wrapper" : term
macro_rules | `(wrapper) => `(oldThing)

/--
@ +1:7...15
warning: syntax 'termOldThing' has been deprecated: use `42` instead

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
---
@ +1:0...6
info: 42 : Nat
-/
#guard_msgs (positions := true) in
#check oldThing

/--
@ +1:8...15
warning: macro 'termWrapper' (expanded from 'Lean.Parser.Term.paren') produces deprecated syntax 'termOldThing': use `42` instead

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
---
@ +1:0...6
info: 42 : Nat
-/
#guard_msgs (positions := true) in
#check (wrapper)

syntax "myDepTac" : tactic
macro_rules | `(tactic| myDepTac) => `(tactic| trivial)
deprecated_syntax tacticMyDepTac "use `trivial` instead" (since := "2026-03-24")
deprecated_syntax Lean.Parser.Tactic.exact "use `apply` instead" (since := "2026-03-24")

/--
@ +1:21...29
warning: syntax 'tacticMyDepTac' has been deprecated: use `trivial` instead

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs (positions := true) in
example : True := by myDepTac

/--
@ +1:21...34
warning: syntax 'Lean.Parser.Tactic.exact' has been deprecated: use `apply` instead

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs (positions := true) in
example : True := by exact trivial

syntax "myDepCmd" : command
macro_rules | `(myDepCmd) => `(example : True := trivial)
deprecated_syntax commandMyDepCmd "use `example` instead" (since := "2026-03-24")
syntax "myWrapperCmd" : command
macro_rules | `(myWrapperCmd) => `(myDepCmd)

/--
@ +1:0...8
warning: syntax 'commandMyDepCmd' has been deprecated: use `example` instead

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs (positions := true) in
myDepCmd

/--
@ +1:0...12
warning: macro 'commandMyWrapperCmd' produces deprecated syntax 'commandMyDepCmd': use `example` instead

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs (positions := true) in
myWrapperCmd

#guard_msgs in
@[deprecated "use something else" (since := "2026-07-24")]
theorem deprecatedUsesOldTac : True := by exact trivial

#guard_msgs in
@[deprecated "use something else" (since := "2026-07-24")]
def deprecatedUsesOldTerm : Nat := oldThing

#guard_msgs in
set_option linter.deprecated.syntax false in
example : True := by exact trivial
