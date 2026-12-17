module

public import CompPoly.Bivariate.Bytes

public section

theorem repeatedRealizationProducer2 (h : Nat = Nat) (x : Nat) :
    repeatedRealizationCast h (x + 0) = repeatedRealizationCast h x := by
  simp
