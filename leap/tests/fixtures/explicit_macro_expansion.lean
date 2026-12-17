module

public section

/-! `@(t)` elaborates `t` without implicit lambdas (`elabExplicit`), and so does the expansion of a macro `t` is
(`elabTermAux` passes its `implicitLambda` on): here `suffices`' `have`, whose body binds the implicit `n` itself. -/

theorem explicitSuffices : ∀ {n : Nat}, n = n → n + 0 = n :=
  @(suffices ∀ m : Nat, m + 0 = m from fun {n} _ => this n
    fun _ => rfl)
