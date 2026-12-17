module
public import Mathlib.Data.Nat.Basic

namespace CongrKindsFixture

public def dependent (n : Nat) (_h : 0 < n) : Nat := n

public theorem realize (n : Nat) (h : 0 < n) :
    dependent (0 + n) (by simpa only [Nat.zero_add] using h) = dependent n h := by
  simp only [Nat.zero_add]

end CongrKindsFixture
