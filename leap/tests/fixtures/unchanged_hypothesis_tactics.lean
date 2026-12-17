import Lean.Elab.Tactic.RCases

/-! `simp` and `dsimp` at a hypothesis they visit but leave as it was make no progress (Lean's `Expr.eqv` and
`Expr.equal` compare the terms, however they are stored), and a macro's `obtain` pattern takes the macro's
identifier (as Lean's `Coe Ident (TSyntax `rcasesPat)` makes it a pattern). -/

macro "obtain_into" h:ident : tactic =>
  `(tactic| obtain ⟨n, $h⟩ := (⟨1, rfl⟩ : ∃ n : Nat, n = 1))

example : True := by
  obtain_into hn
  trivial

example : True := by
  have h := @List.length_append Nat
  fail_if_success simp only [] at h
  fail_if_success dsimp only at h
  trivial
