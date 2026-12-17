module

public import CompPoly.Bivariate.Bytes
import CompPoly.Bivariate.GuruswamiSudan

public section

theorem repeatedRealizationAdopter (h : Nat = Nat) (x : Nat) :
    repeatedRealizationCast h (x + 0) = repeatedRealizationCast h x := by
  simp
