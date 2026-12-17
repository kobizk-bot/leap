module
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace LeapReducibilityFixture

@[reducible] def fieldSize : Nat := 3
@[irreducible] def opaqueSize : Nat := 5
@[implicit_reducible] def implicitSize : Nat := 7
@[instance_reducible] def instanceSize : Nat := 11

theorem localValue : fieldSize = 3 := by norm_num [fieldSize]

end LeapReducibilityFixture
end
