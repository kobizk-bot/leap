module
public import CompPoly.Data.Option.Lemmas

namespace CongrKindsFixture

public theorem imported (n : Nat) (h : 0 < n) :
    dependent (0 + n) (by simpa only [Nat.zero_add] using h) = dependent n h := by
  grind

public theorem repeated (n : Nat) (h : 0 < n) :
    dependent (0 + n) (by simpa only [Nat.zero_add] using h) = dependent n h := by
  grind

end CongrKindsFixture
