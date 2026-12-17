module

public import CompPoly.Data.Bytes.Bias
public import CompPoly.Data.Classes.LawfulBEq

@[expose] public section

/-! Both imports realized `Ne.eq_def`, neither importing the other: its use is one of the first of them in this
module's import order, whichever copy the build installed last. -/

theorem realizedTwiceUse (x y : Nat) (h : x ≠ y) : ¬x = y := by
  simp only [Ne.eq_def] at h
  exact h
