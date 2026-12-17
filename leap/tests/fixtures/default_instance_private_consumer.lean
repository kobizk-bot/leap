module

import CompPoly.Bivariate.Bytes

-- A default instance of a privately imported module is not tried in the public scope: `m * n` elaborates with the
-- core `instHMul`, not `instHMulNatCustom`.
public theorem hmulDefaultPrivacy (m : Nat) : ∀ n, m * n = m * n := by
  intro n
  rfl
