module
@[expose] public section

/-! A `@[congr]` hypothesis whose side simplifies by a proof-free step (unfolding `P`) gets `Iff.of_eq rfl` at the
simplified side, which does not unify with the hypothesis `P x ↔ ?q x` at reducible transparency: simp falls back to
the auto-generated congruence, and `F_zero` never sees the unfolded predicate (`Mathlib.NumberTheory.MulChar.Basic`'s
`Finset.filter_congr`, whose failure leaves `Finset.mem_filter` to simp). -/

def P (n : Nat) : Prop := n = 0

def F (_ : Nat → Prop) : Nat := 0

@[congr] theorem F_congr {p q : Nat → Prop} (_ : ∀ x, p x ↔ q x) : F p = F q := rfl

theorem F_zero : F (fun x => x = 0) = 0 := rfl

/-- error: `simp` made no progress -/
#guard_msgs in
example : F P = 0 := by simp only [P, F_zero]
