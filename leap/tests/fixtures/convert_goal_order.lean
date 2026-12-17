import Mathlib.Tactic.Convert

def mapc (a b : Nat) (_h : a = b) : Nat := a
theorem cancel (x : Nat) : True ↔ x = x := ⟨fun _ => rfl, fun _ => trivial⟩

example : True := by
  convert (cancel (Nat.succ 0 + mapc _ _ _)).mpr _ using 1
  guard_target =ₛ Nat
  exact 0
  guard_target =ₛ Nat
  exact 0
  guard_target =ₛ 0 = 0
  exact rfl
  exact rfl
