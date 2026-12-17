import Mathlib.Tactic.Convert

/-- `convert` replaces the declaration of the variable it introduces (`replaceLocalDeclDefEq`); `cases` on an equation
about that variable afterwards generalizes its indices over the one variable. -/
theorem convertReplacedLocalCases (f F H G : Nat → Nat) (S : Nat → Prop) (P : Nat → Prop)
    (hP : ∀ x, ¬ P x ∨ ∃ k, S k ∧ x = f k) (h : (fun x => H x) = G) : (fun x => F x) = G := by
  convert ← h using 2
  obtain _ | ⟨l, c, ⟨⟩⟩ := hP ‹Nat›
  all_goals sorry
