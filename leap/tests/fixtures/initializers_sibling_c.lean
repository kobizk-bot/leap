import CompPoly.Bivariate.Bytes
import CompPoly.Bivariate.CMvEquiv

/-! The importer of both siblings sees the option and the superscript syntax. -/
set_option fixture.initializers.flag true in
theorem c : (2 : Nat)² = 4 := rfl
