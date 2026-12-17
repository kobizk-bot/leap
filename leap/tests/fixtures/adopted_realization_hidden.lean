module
public import CompPoly.Data.Option.Lemmas
public section

theorem myNe_hidden (a b : Nat) (h : myNe a b) : a = b → False := by
  simp only [myNe.eq_def] at h
  exact h
