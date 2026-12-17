module

public import Mathlib.Data.Option.Basic

@[expose] public section
namespace LeapRegress.Records

opaque privateValue : Nat → Nat

@[simp, grind .] private axiom privateValue_eq (n : Nat) : privateValue n = n + n

theorem privateValue_three : privateValue 3 = 6 := by grind

opaque publicValue : Nat → Nat

@[grind .] axiom publicValue_eq (n : Nat) : publicValue n = n + n

end LeapRegress.Records
end
