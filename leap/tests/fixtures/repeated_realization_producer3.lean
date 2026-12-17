module

public import CompPoly.Bivariate.Bytes

public section

def repeatedRealizationProducer3 (h : Nat = Nat) (x : Nat) :
    {y : Nat // repeatedRealizationCast h (x + 0) = repeatedRealizationCast h y} :=
  ⟨x, by simp⟩
