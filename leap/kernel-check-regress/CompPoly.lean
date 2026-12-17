module

public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace KernelCheckFixture

theorem rationalHalf (x : ℚ) : x / 2 + x / 2 = x := by grind

theorem fieldHalf {K : Type*} [Field K] [CharZero K] (x : K) :
    x / 2 + x / 2 = x := by grind

theorem localLet {K : Type*} [Field K] [CharZero K] (x : K) :
    x / 2 + x / 2 = x := by
  let y := x / 2
  have h : y + y = x := by
    dsimp [y]
    grind
  exact h

theorem inverse {K : Type*} [Field K] [CharZero K] (y : K)
    (h : ((2 : K) / 3)⁻¹ = y) : y = 3 / 2 := by grind

end KernelCheckFixture
end
