module
public import Mathlib.Data.ENat.Basic
@[expose] public section
theorem invalid (n : Nat) : False := by
  let x := n
  have h : x = x := rfl
  subst x
  exact h
end
