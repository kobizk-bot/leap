namespace Dotted.Inner

class Value where
  value : Nat

def bound := 3
opaque wrap : Nat → Nat := id

end Dotted.Inner

scoped instance Dotted.Inner.scopedValue : Value := ⟨bound⟩

open scoped Dotted.Inner in
example : Dotted.Inner.Value := inferInstance

section
local instance Dotted.Inner.localValue : Value := ⟨bound⟩
example : Dotted.Inner.Value := inferInstance
end

axiom Dotted.Inner.unwrap (n : Nat) : wrap n = n

structure Dotted.Inner.Bounded where
  value : Fin bound

@[local simp] theorem Dotted.Inner.wrap_eq (n : Nat) : wrap n = n :=
  unwrap n

example (n : Nat) : Dotted.Inner.wrap n = n := by simp
