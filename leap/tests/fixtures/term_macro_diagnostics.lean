import Lean

syntax (name := oldStep) "old_step" : tactic
macro_rules | `(tactic| old_step) => `(tactic| skip)
deprecated_syntax oldStep "use skip" (since := "2026-03-24")
macro "via_old" : tactic => `(tactic| old_step)
macro (name := wrapped) "wrapped " t:term : command => `(example : True := $t)

/--
@ +1:8...29
warning: macro 'Lean.Parser.Term.paren' (expanded from 'wrapped') produces deprecated syntax 'oldStep': use skip

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs (positions := true) in
wrapped (by via_old; trivial)

/--
@ +1:8...37
warning: macro 'Lean.Parser.Term.show' (expanded from 'wrapped') produces deprecated syntax 'oldStep': use skip

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs (positions := true) in
wrapped show True by via_old; trivial

/--
@ +1:48...77
warning: macro 'Lean.Parser.Term.show' (expanded from 'Lean.Parser.Term.fun') produces deprecated syntax 'oldStep': use skip

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs (positions := true) in
example : (True ∧ True) → True := fun ⟨x, _⟩ => show True by via_old; exact x

/--
@ +2:3...36
warning: macro 'Lean.Parser.Term.fun' (expanded from 'Lean.Parser.Term.anonymousCtor') produces deprecated syntax 'oldStep': use skip

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs (positions := true) in
example : ((True ∧ True) → True) ∧ True :=
  ⟨fun ⟨x, _⟩ => by via_old; exact x, trivial⟩

/--
@ +1:10...52
warning: macro 'Lean.Parser.Term.forall' produces deprecated syntax 'oldStep': use skip

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs (positions := true) in
example : ∀ _ : Nat, (by via_old; exact True : Prop) := by intro; trivial
