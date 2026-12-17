section
variable (x : Nat) (h : x = x := by rfl)

class Tagged (n : Nat) : Prop where
  ok : True

instance (priority := 100) : Tagged 0 := ⟨trivial⟩

example (k : x = x := by rfl) : Tagged 0 := by
  have := k
  exact inferInstance

def useH : Nat :=
  have := h
  x
end
