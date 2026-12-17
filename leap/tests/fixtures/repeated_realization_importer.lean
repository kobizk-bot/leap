module

public import CompPoly.Bivariate.GuruswamiSudan.Interpolation
public import CompPoly.Bivariate.GuruswamiSudan.Interpolation.ApproximantBasis

public section

theorem repeatedRealizationImporter (h : Nat = Nat) (x : Nat) :
    repeatedRealizationCast h (x + 0) = repeatedRealizationCast h x := by
  simp

#print axioms repeatedRealizationImporter
