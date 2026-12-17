module
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.Convert
@[expose] public section
namespace LeapConvertHoles

theorem rule {R : Type} [Semiring R] (x y : R) : x + y = y + x := add_comm x y

theorem explicit_holes {R : Type} [Semiring R] (x y : R) : x + y = y + x := by
  convert rule _ _

theorem tactic_argument {R : Type} [Semiring R] (x y : R) : x + y = y + x := by
  convert rule (by exact x) _

theorem class_rule {α : Type} [Inhabited α] : True := True.intro

theorem instance_goal (e : Empty) : True := by
  convert class_rule (α := Empty)
  exact ⟨e⟩

theorem recovery (P : Prop) (h : P) : P := by
  first
  | convert (show Nat from True.intro)
  | exact h

end LeapConvertHoles
end
