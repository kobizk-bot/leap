module
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.Convert
@[expose] public section
namespace LeapConvertHoles

theorem rule {R : Type} [Semiring R] (x y : R) : x + y = y + x := add_comm x y

theorem reject (x y : Nat) : x + y = x := by
  convert rule x y using 1
  exact True.intro

end LeapConvertHoles
end
