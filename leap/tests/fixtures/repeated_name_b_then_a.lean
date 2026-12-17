import CompPoly.Bivariate.CMvEquiv
import CompPoly.Data.Bytes.Bias

-- Both imports declare `dupThm`, `CMvEquiv` with `trivial` and `Bias` with `sorry`. The environment holds the copy
-- latest in this module's import order, `Bias`'s; `#print axioms` reads the module that declared it first, `CMvEquiv`.

/--
info: theorem dupThm : True :=
sorry
-/
#guard_msgs in
#print dupThm

/-- info: 'dupThm' does not depend on any axioms -/
#guard_msgs in
#print axioms dupThm
