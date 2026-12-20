import LeapRefinement.Host.Twin.Bodies.L023_1
import LeapRefinement.Host.PureRun

/-! The generated native schema checker’s returning calls. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement

namespace Layered.Check

private abbrev VerifierCall {α : Type} (b : Body pureSignature α)
    (start : Cursor pureSignature) (value : α) (rest : Cursor pureSignature) : Prop :=
  b.eval b.entry start = .ok (value, rest)

-- A positive schema check rules out each of the generated body's short-circuit refusals.
/-- On either success arm, the actual wrapping, type check and left-hand check have returned.
The unequal-arm result additionally records checking the right-hand side and comparing the
two evaluated values. -/
theorem nativeHolds_positive_callsP {v out : native.Verifier} {ctx : Slice (U32 × U32)}
    {ty lhs rhs : U32} {q rest : Cursor pureSignature}
    (run : VerifierCall (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs) q (some (), out) rest) :
    ∃ entered pi left right level checkedType checkedLhs afterWrap afterType afterLhs,
      VerifierCall (Twin.Body.Kernel.native.Verifier.holds_loop ctx v ty lhs rhs ctx.len)
        q (entered, pi, left, right) afterWrap ∧
      VerifierCall (Twin.Body.Kernel.nbe.Engine.check_decl_type entered.en pi)
        afterWrap (.Ok level, checkedType) afterType ∧
      VerifierCall (Twin.Body.Kernel.nbe.Engine.check_decl_value checkedType left pi)
        afterType (.Ok true, checkedLhs) afterLhs ∧
      out = {entered with en := out.en} ∧
      ((right = left ∧ out.en = checkedLhs ∧ rest = afterLhs) ∨
        ∃ checkedRhs valueL evaluatedL valueR evaluatedR afterRhs afterEvalL afterEvalR,
          right ≠ left ∧
          VerifierCall (Twin.Body.Kernel.nbe.Engine.check_decl_value checkedLhs right pi)
            afterLhs (.Ok true, checkedRhs) afterRhs ∧
          VerifierCall (Twin.Body.Kernel.nbe.Engine.eval_term checkedRhs left)
            afterRhs (.Ok valueL, evaluatedL) afterEvalL ∧
          VerifierCall (Twin.Body.Kernel.nbe.Engine.eval_term evaluatedL right)
            afterEvalL (.Ok valueR, evaluatedR) afterEvalR ∧
          VerifierCall (Twin.Body.Kernel.nbe.Engine.types_agree evaluatedR valueL valueR)
            afterEvalR (.Ok true, out.en) rest) := by
  unfold VerifierCall at run
  rw [Twin.Body.Kernel.native.Verifier.holds.eq_body] at run
  have refuse {w : native.Verifier} {cursor : Cursor pureSignature}
      (bad : VerifierCall (Body.lift (Result.ok (none, w))) cursor (some (), out) rest) : False := by
    exact nomatch (Prod.mk.inj (Result.ok_injective (body_lift_ok bad).1)).1
  obtain ⟨⟨entered, pi, left, right⟩, afterWrap, wrapped, run⟩ := body_bind_ok run
  obtain ⟨⟨typeResult, checkedType⟩, afterType, typed, run⟩ := body_bind_ok run
  obtain ⟨_, checked, run⟩ := body_bind_lift_ok run
  cases typeResult with
  | Err err => cases Result.ok_injective checked; exact (refuse run).elim
  | Ok level =>
    cases Result.ok_injective checked
    obtain ⟨⟨lhsResult, checkedLhs⟩, afterLhs, lhsChecked, run⟩ := body_bind_ok run
    obtain ⟨_, checked, run⟩ := body_bind_lift_ok run
    cases lhsResult with
    | Err err => cases Result.ok_injective checked; exact (refuse run).elim
    | Ok yes =>
      cases Result.ok_injective checked
      obtain ⟨_, accepted, run⟩ := body_bind_lift_ok run
      cases yes with
      | false => cases Result.ok_injective accepted; exact (refuse run).elim
      | true =>
        cases Result.ok_injective accepted
        by_cases different : (right != left) = true
        · replace run := (body_dite_pos different).symm.trans run
          obtain ⟨⟨rhsResult, checkedRhs⟩, afterRhs, rhsChecked, run⟩ := body_bind_ok run
          obtain ⟨_, checked, run⟩ := body_bind_lift_ok run
          cases rhsResult with
          | Err err => cases Result.ok_injective checked; exact (refuse run).elim
          | Ok yes =>
            cases Result.ok_injective checked
            obtain ⟨_, accepted, run⟩ := body_bind_lift_ok run
            cases yes with
            | false => cases Result.ok_injective accepted; exact (refuse run).elim
            | true =>
              cases Result.ok_injective accepted
              obtain ⟨⟨evalL, evaluatedL⟩, afterEvalL, lhsEval, run⟩ := body_bind_ok run
              obtain ⟨_, checked, run⟩ := body_bind_lift_ok run
              cases evalL with
              | Err err => cases Result.ok_injective checked; exact (refuse run).elim
              | Ok valueL =>
                cases Result.ok_injective checked
                obtain ⟨⟨evalR, evaluatedR⟩, afterEvalR, rhsEval, run⟩ := body_bind_ok run
                obtain ⟨_, checked, run⟩ := body_bind_lift_ok run
                cases evalR with
                | Err err => cases Result.ok_injective checked; exact (refuse run).elim
                | Ok valueR =>
                  cases Result.ok_injective checked
                  obtain ⟨⟨comparison, final⟩, returned, agree, run⟩ := body_bind_ok run
                  obtain ⟨finish, rfl⟩ := body_lift_ok run
                  cases comparison with
                  | Err err => simp [core.result.Result.ok, bind_ok] at finish
                  | Ok yes =>
                    cases yes with
                    | false => simp [core.result.Result.ok, native.yes, bind_ok] at finish
                    | true =>
                      have fields : { entered with en := final } = out := by
                        simpa [core.result.Result.ok, native.yes, bind_ok] using finish
                      subst out
                      exact ⟨entered, pi, left, right, level, checkedType, checkedLhs, afterWrap,
                        afterType, afterLhs, wrapped, typed, lhsChecked, rfl, .inr
                        ⟨checkedRhs, valueL, evaluatedL, valueR, evaluatedR, afterRhs,
                          afterEvalL, afterEvalR, fun eq => by simp [eq] at different, rhsChecked,
                          lhsEval, rhsEval, agree⟩⟩
        · replace run := (body_dite_neg different).symm.trans run
          obtain ⟨result, same⟩ := body_lift_ok run
          cases Result.ok_injective result
          exact ⟨entered, pi, left, right, level, checkedType, checkedLhs, afterWrap, afterType,
            afterLhs, wrapped, typed, lhsChecked, rfl, .inl ⟨UScalar.eq_of_val_eq (by simpa using different), rfl, same⟩⟩

end Layered.Check
