module
@[expose] public section

/-! A definition whose structural recursion's functional (`_f`) keeps a proof inline: one that mentions the
recursive call, which `abstractNestedProofs` leaves in place. -/

def inlineProofDown : (n : Nat) → {m : Nat // m ≤ n}
  | n + 1 => ⟨(inlineProofDown n).1, by have := (inlineProofDown n).2; omega⟩
  | 0 => ⟨0, Nat.le_refl 0⟩
