-- A `simp` discharger tactic runs in the caller's configuration, not simp's `zetaDelta := false`: `exact rfl` proves
-- `x = 5` for the let variable `x`.

def f (n : Nat) : Nat := n - 5
theorem f_eq (n : Nat) (h : n = 5) : f n = 0 := by subst h; rfl

#guard_msgs in
example : True := by
  let x := 5
  have : f x = 0 := by simp (disch := exact rfl) only [f_eq]
  trivial
