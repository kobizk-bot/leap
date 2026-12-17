-- `guard_hyp` resolves its hypothesis via `getFVarId` (apply-like elaboration without implicit insertion),
-- matching stock `Lean.Elab.Tactic.GuardExpr.evalGuardHyp` on hypotheses with leading implicit/instance binders.

theorem guard_hyp_implicit_positive : True := by
  have h {n : Nat} (hn : n = n) : n = n := hn
  guard_hyp h : _
  guard_hyp h : ∀ {n : Nat}, n = n → n = n
  have hInst {α : Type} [Inhabited α] (x : α) : α := x
  guard_hyp hInst : _
  let f {n : Nat} (hn : n = n) : n = n := hn
  guard_hyp f : _ := _
  fail_if_success guard_hyp h : Nat
  fail_if_success guard_hyp Nat.add : _
  fail_if_success guard_hyp noSuchHyp : _
  fail_if_success guard_hyp h : _ := _
  fail_if_success guard_hyp f : _
  trivial

/--
error: Hypothesis `h` has type
  ∀ {n : Nat}, n = n → n = n
but was expected to have type
  Nat
-/
#guard_msgs in
theorem guard_hyp_implicit_wrong_type : True := by
  have h {n : Nat} (hn : n = n) : n = n := hn
  guard_hyp h : Nat
  trivial

/--
error: Unexpected term `Nat.add`; expected single reference to variable
-/
#guard_msgs in
theorem guard_hyp_non_fvar : True := by
  guard_hyp Nat.add : _
  trivial
