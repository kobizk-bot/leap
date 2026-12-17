/-! The first proof realizes `Nat.gcd.induct_unfolding`, an imported function's principle, on its asynchronous branch;
the second replays the memoized realization, whose `funIndInfoExt` entry the module has, rather than realizing it
again. -/

theorem funInductionReplayGcd₁ (a b : Nat) : Nat.gcd a b = Nat.gcd a b := by
  fun_induction Nat.gcd a b <;> rfl

theorem funInductionReplayGcd₂ (a b : Nat) : Nat.gcd a b = Nat.gcd a b := by
  fun_induction Nat.gcd a b <;> rfl
