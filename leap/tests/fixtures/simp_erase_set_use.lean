module

public import CompPoly.Bivariate.Bytes

@[expose] public section

def wrap (n : Nat) := 0 + n
theorem wrap_eq (n : Nat) : wrap n = n := Nat.zero_add n

attribute [first_rules, second_rules] wrap_eq

section

attribute [-first_rules] wrap_eq

open Lean Meta in
run_meta do
  let some ext ← getSimpExtension? `first_rules | failure
  let rules ← ext.getTheorems
  guard (rules.erased.contains (.decl ``wrap_eq))
  guard (!rules.isLemma (.decl ``wrap_eq))

example (n : Nat) : wrap n = n := by
  fail_if_success simp only [first_rules]
  simp only [second_rules]

attribute [local first_rules] wrap_eq
example (n : Nat) : wrap n = n := by
  fail_if_success simp only [first_rules]
  exact wrap_eq n

theorem eq_wrap (n : Nat) : n = wrap n := (wrap_eq n).symm
attribute [local first_rules ←] eq_wrap
example (n : Nat) : wrap n = n := by simp only [first_rules]

attribute [-first_rules] eq_wrap
example (n : Nat) : wrap n = n := by
  fail_if_success simp only [first_rules]
  exact wrap_eq n

end

example (n : Nat) : wrap n = n := by simp only [first_rules]

def shifted (n : Nat) := 0 + n
namespace Extra
attribute [scoped first_rules] shifted
end Extra

/-- warning: `shifted` does not have the `[simp]` attribute -/
#guard_msgs in
attribute [-first_rules] shifted

section
open scoped Extra

example (n : Nat) : shifted n = n := by simp only [first_rules, Nat.zero_add]

attribute [-first_rules] shifted
example (n : Nat) : shifted n = n := by
  fail_if_success simp only [first_rules, Nat.zero_add]
  exact Nat.zero_add n

end

open scoped Extra in
example (n : Nat) : shifted n = n := by simp only [first_rules, Nat.zero_add]
