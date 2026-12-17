module
public import Mathlib.Tactic.Convert
@[expose] public section
namespace LeapConvertHoles

theorem class_rule {α : Type} [Inhabited α] : True := True.intro

theorem reject (e : Empty) : True := by
  convert class_rule (α := Empty)

end LeapConvertHoles
end
