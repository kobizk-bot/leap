-- Same source proposition as the bundled zkPi example; exported with Lean 4.35.
theorem and_comm_custom (a b : Prop) : a ∧ b ↔ b ∧ a :=
  Iff.intro And.symm And.symm
