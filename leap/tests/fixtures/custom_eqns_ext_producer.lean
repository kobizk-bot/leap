module

public meta import CompPoly.Bivariate.Kronecker
public import CompPoly.Bivariate.Kronecker

public section

add_eqns_tag "user-string-entry"

@[expose] def myCustomFn : Nat → Nat
  | 0 => 1
  | n + 1 => myCustomFn n + 1

theorem myCustomFn_alt (n : Nat) : myCustomFn n = 1 + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change myCustomFn k + 1 = 1 + (k + 1)
    rw [ih]
    omega

register_custom_eqn myCustomFn myCustomFn_alt
