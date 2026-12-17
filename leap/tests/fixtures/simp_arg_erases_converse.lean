module
@[expose] public section

/-! A theorem given to `simp` erases its converse from the simp set (`addSimpTheorem`'s `eraseFwdIfBwd`, by
`Origin.converse`), in both directions: under `attribute [local simp ←] Nat.mul_assoc`, `simp [Nat.mul_assoc]` uses
the forward theorem alone rather than looping between the two (grh-compact's `CocompactIntegrable`, whose
`simp [map_mul]` runs under `attribute [local simp ←] map_mul`). -/

section
attribute [local simp ←] Nat.mul_assoc

example (a b c : Nat) : a * b * c = a * (b * c) := by
  simp [Nat.mul_assoc]

example (a b c : Nat) : a * (b * c) = a * b * c := by
  simp
end
