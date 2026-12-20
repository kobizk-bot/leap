import Kernel.Funs
import Layered.Check.Unwind

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

private theorem quotient_guard_rejects {α β : Type} {other verdict : β}
    (inp : parse.Input) {out : parse.Input} {terms : term.Terms}
    (h : Result.ok (Sum.inr (other, { inp with t := terms }) : Sum α (β × parse.Input)) =
      Result.ok (Sum.inr (verdict, out))) : out = { inp with t := out.t } := by
  have state := congrArg Prod.snd (Sum.inr.inj (Result.ok_injective h))
  change { inp with t := terms } = out at state
  subst out
  rfl

private theorem quotient_guard_passes {α β : Type} {x : α} {y : β}
    (h : Result.ok (Sum.inl x : Sum α β) = Result.ok (Sum.inr y)) : False := by
  cases Result.ok_injective h

open Lean Elab Tactic Meta in
/-- The guard's intermediate calls supply data, while its return branches construct the input frame. -/
elab "unwind_quotient_guard " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, _) := decl.type.eq? | throwError "expected a guard equation"
  if lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind then
    let value := mkIdent (← mkFreshUserName `value)
    evalTactic (← `(tactic| obtain ⟨$value, -, $h:ident⟩ := bind_eq_ok $h:ident))
    unwindDestruct value
  else if lhs.isAppOf ``ite || lhs.isAppOf ``dite then
    evalTactic (← `(tactic| unwind_cond $h:ident))
  else
    unwindStepCore h #[] decl.type

open Lean Elab Tactic Meta in
elab "close_quotient_guard " h:ident input:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, _) := decl.type.eq? | throwError "expected a guard equation"
  unless lhs.isAppOf ``Result.ok do throwError "expected a guard return"
  let goal ← getMainGoal
  let proof ← if lhs.appArg!.isAppOf ``Sum.inl then
      mkFalseElim (← goal.getType) (← mkAppM ``quotient_guard_passes #[decl.toExpr])
    else
      let inp ← getLocalDeclFromUserName input.getId
      mkAppM ``quotient_guard_rejects #[inp.toExpr, decl.toExpr]
  goal.assign proof
  replaceMainGoal []

/-- On either primitive-check verdict, only the terms can change. -/
theorem quotient_primitive_frame {cfg : limits.Config} {inp out : parse.Input} {d : env.Decl} {kind : Str}
    {quot mk : U32} {eq : Option U32} {result}
    (call : quotient.check_primitive cfg inp d kind quot mk eq = Result.ok (result, out)) :
    out = { inp with t := out.t } := by
  unfold quotient.check_primitive at call
  obtain ⟨isLift, -, call⟩ := bind_eq_ok call
  obtain ⟨count, -, call⟩ := bind_eq_ok call
  by_cases wrong : (alloc.vec.Vec.len d.params != count) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at call
    obtain ⟨value, -, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).2
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at call
    obtain ⟨param, -, call⟩ := bind_eq_ok call
    obtain ⟨⟨u, terms⟩, -, call⟩ := bind_eq_ok call
    obtain ⟨⟨terms, v⟩, -, call⟩ := bind_eq_ok call
    obtain ⟨needsQuot, -, call⟩ := bind_eq_ok call
    obtain ⟨first, guardQ, call⟩ := bind_eq_ok call
    cases first with
    | inr p =>
      cases Result.ok_injective call
      repeat' unwind_quotient_guard guardQ
      all_goals close_quotient_guard guardQ inp
    | inl _ =>
      clear guardQ
      obtain ⟨isLift, -, call⟩ := bind_eq_ok call
      obtain ⟨isElim, -, call⟩ := bind_eq_ok call
      obtain ⟨second, guardMk, call⟩ := bind_eq_ok call
      cases second with
      | inr p =>
        cases Result.ok_injective call
        repeat' unwind_quotient_guard guardMk
        all_goals close_quotient_guard guardMk inp
      | inl _ =>
        clear guardMk
        obtain ⟨third, guardEq, call⟩ := bind_eq_ok call
        cases third with
        | inr p =>
          cases Result.ok_injective call
          repeat' unwind_quotient_guard guardEq
          all_goals close_quotient_guard guardEq inp
        | inl p =>
          clear guardEq
          obtain ⟨terms, eqName⟩ := p
          obtain ⟨_, -, call⟩ := bind_eq_ok call
          obtain ⟨⟨takenTerms, defaultTerms⟩, -, call⟩ := bind_eq_ok call
          obtain ⟨store, -, call⟩ := bind_eq_ok call
          obtain ⟨levelParams, -, call⟩ := bind_eq_ok call
          obtain ⟨checker, -, call⟩ := bind_eq_ok call
          obtain ⟨eqId, -, call⟩ := bind_eq_ok call
          obtain ⟨⟨verdict, checked⟩, -, call⟩ := bind_eq_ok call
          obtain ⟨⟨checkedTerms, checkerState⟩, -, call⟩ := bind_eq_ok call
          cases (Prod.mk.inj (Result.ok_injective call)).2
          rfl

end Layered.Check
