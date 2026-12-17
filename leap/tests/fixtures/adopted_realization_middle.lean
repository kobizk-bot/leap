module
public import CompPoly.Data.Bytes.Bias
public section

theorem myNe_middle (a b : Nat) (h : myNe a b) : a = b → False := by
  simp only [myNe.eq_def] at h
  exact h
