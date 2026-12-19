module

public import CompPoly.Bivariate.Bytes
import CompPoly.Bivariate.GuruswamiSudan

public def realizeCast (h : Nat = Nat) (x : Nat) :
    {y : Nat // repeatedRealizationCast h (x + 0) = repeatedRealizationCast h y} :=
  ⟨x, by simp⟩
