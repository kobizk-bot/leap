import CompPoly.Data.Bytes.Bias
import CompPoly.Bivariate.CMvEquiv
import CompPoly.Data.Option.Lemmas

-- The copies of `dupThm` in the other import order (see `CompPoly.Data.Option.Lemmas`): the environment holds
-- `CMvEquiv`'s, and `#print axioms` reads `Bias`.

/--
info: theorem dupThm : True :=
trivial
-/
#guard_msgs in
#print dupThm

/-- info: 'dupThm' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms dupThm
