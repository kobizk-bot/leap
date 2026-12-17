/-! After a tactic `have`, the goal carries `no_implicit_lambda%`'s annotation. `induction` clears its targets from each alternative's goal, which stays `?motive …` as stock's `MVarId.clear` leaves it, so `fun _ _` elaborates under implicit lambdas for `{A A'}`, as in Strata's `Trace.InsertsCheckedAssumes.reflect`. -/

theorem have_then_induction (n : Nat) : ∀ {A A' : Nat}, A = A' → A' = A → True ∧ True := by
  have : True := trivial
  induction n with
  | zero => exact fun _ _ => ⟨trivial, trivial⟩
  | succ k ih => exact fun _ _ => ⟨trivial, trivial⟩
