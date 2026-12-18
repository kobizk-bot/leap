import Model.ProofParts
import Layered.Stateful.Declare
import LeapRefinement.Host.Twin.Program
import LeapRefinement.Host.PureRun

/-! The declaration entry and its inner postcondition on the pure host. -/

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check Layered.Session
open Leap.Host Leap.Host.PureRun

/-- The state established by the inner declaration. Success preserves the saved marks and refusal
retains enough of the represented input to finish the transaction. -/
def DeclareInnerPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (raw : declaration.Declaration) (result : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (s₁ : parse.Input) : Prop :=
  ArenasExtend s s₁ ∧
  (result = .Ok () →
    ∃ d k' g', DenotesDeclaration s raw d ∧
      (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
      Model.Step k (.declare d) .ok k' ∧ g'.marks = g.marks ∧ Rep s₁ k' g' ctr) ∧
  (∀ err, result = .Err err → IndFailCore s k g ctr s₁)

/-- Forget the marks equality to obtain the conclusion of the source inner declaration proof. -/
theorem DeclareInnerPost.source {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : DeclareInnerPost s k g ctr raw result s₁) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s raw d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  obtain ⟨extend, success, refused⟩ := h
  refine ⟨extend, ?_, refused⟩
  intro settledDecls
  obtain ⟨d, k', g', denotes, quotient, step, _, rep⟩ := success settledDecls
  exact ⟨d, k', g', denotes, quotient, step, rep⟩

section

open Leap.Host.Occurrence

private abbrev DeclareResult := core.result.Result Unit (error_ast.Error error.Diagnostic)

private noncomputable abbrev declareVisibility :=
  Twin.Body.Kernel.declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop

private noncomputable abbrev declareClosure :=
  Twin.Body.Kernel.declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once

/-- A visibility loop that stops early has found a refusal. -/
private theorem declare_visibility_errP {names : alloc.vec.Vec U32} {s : parse.Input} {i : Usize}
    {q rest : Cursor pureSignature} {result : DeclareResult}
    (h : (declareVisibility names s i).eval (declareVisibility names s i).entry q =
      Result.ok (.inl result, rest)) : ∃ err, result = .Err err := by
  dsimp only [declareVisibility] at h
  rw [Twin.Body.Kernel.declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (_ : alloc.vec.Vec U32 × parse.Input × Usize)
      (_ : Cursor pureSignature) (out : Sum DeclareResult Unit) (_ : Cursor pureSignature) =>
        ∀ r, out = .inl r → ∃ err, r = .Err err)
    _ ?_ () (names, s, i) q (.inl result) rest h result rfl
  intro _ ⟨ns, inp, j⟩ cc ih cursor out tail run answer hout
  subst out
  by_cases more : j < ns.len
  · replace run := (evalWith_dite_pos more).symm.trans run
    obtain ⟨n, _, run⟩ := bind_lift_ok run
    obtain ⟨r, _, _, run⟩ := bind_body_ok run
    cases r with
    | Ok _ =>
      obtain ⟨next, _, run⟩ := bind_lift_ok run
      exact ih () (ns, inp, next) _ _ _ (MBody.evalWith_call_ok run) answer rfl
    | Err err =>
      obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok run
      exact ⟨err, (Sum.inl.inj (Result.ok_injective eq)).symm⟩
  · replace run := (evalWith_dite_neg more).symm.trans run
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective eq

open scoped Model.ProofParts

start_proof declare_closure_runP
    {s : parse.Input} {raw : declaration.Declaration} {fresh : Bool} {names : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature} {answer : DeclareResult} {out : declaration.Input.declare.closure_1}
    (h : (declareClosure (fresh, names, s, raw) ()).eval
      (declareClosure (fresh, names, s, raw) ()).entry q = Result.ok ((answer, out), rest)) :
    (∃ err, answer = .Err err ∧ out.2.2.1 = s) ∨
      ∃ pre q₁, q = pre ++ q₁ ∧
        bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q₁ = Result.ok (answer, out.2.2.1) := by
  dsimp only [declareClosure] at h
  erw [Twin.Body.Kernel.declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once.eq_body] at h
  by_cases freshNow : fresh = true
  · replace h := (body_dite_pos freshNow).symm.trans h
    obtain ⟨⟨r, inp⟩, _, inner, finish⟩ := body_bind_ok h
    obtain ⟨eq, _⟩ := body_lift_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
    exact .inr ⟨[], q, rfl, bodyAt_of inner⟩

finish_proof declare_closure_runP := by
  replace h := (body_dite_neg freshNow).symm.trans h
  obtain ⟨visibility, mid, screening, h⟩ := body_bind_ok h
  cases visibility with
  | inl refusal =>
    obtain ⟨err, rfl⟩ := declare_visibility_errP screening
    obtain ⟨eq, _⟩ := body_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
    exact .inl ⟨err, rfl, rfl⟩
  | inr _ =>
    obtain ⟨⟨r, inp⟩, _, inner, finish⟩ := body_bind_ok h
    obtain ⟨eq, _⟩ := body_lift_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
    obtain ⟨pre, hpre⟩ := body_prefix _ _ screening
    exact .inr ⟨pre, mid, hpre, bodyAt_of inner⟩

private noncomputable abbrev declareAndThen :=
  Twin.Body.Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1

theorem declare_dispatch_runP
    {s : parse.Input} {raw : declaration.Declaration} {fresh : Bool} {names : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature} {screen answer : DeclareResult} {out : declaration.Input.declare.closure_1}
    (h : (declareAndThen screen (fresh, names, s, raw)).eval
      (declareAndThen screen (fresh, names, s, raw)).entry q = Result.ok ((answer, out), rest)) :
    (∃ err, answer = .Err err ∧ out.2.2.1 = s) ∨
      ∃ pre q₁, q = pre ++ q₁ ∧
        bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q₁ = Result.ok (answer, out.2.2.1) := by
  dsimp only [declareAndThen] at h
  erw [Twin.Body.Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1.eq_body] at h
  cases screen with
  | Err err =>
    obtain ⟨_, eq, finish⟩ := body_bind_lift_ok h
    cases Result.ok_injective eq
    obtain ⟨eq, _⟩ := body_lift_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
    exact .inl ⟨err, rfl, rfl⟩
  | Ok _ =>
    obtain ⟨_, _, dispatch, finish⟩ := body_bind_ok h
    obtain ⟨⟨r, back⟩, _, closure, dispatch⟩ := body_bind_ok dispatch
    obtain ⟨eq, _⟩ := body_lift_ok dispatch
    cases Result.ok_injective eq
    obtain ⟨eq, _⟩ := body_lift_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
    have post := declare_closure_runP (out := back) closure
    rcases back with ⟨flag, returnedNames, input, returnedDecl⟩
    exact post

/-- The public declaration wrapper either refuses before mutation or reaches the inner
declaration on a cursor suffix. Idle views reduce its final action to `transaction_result`. -/
theorem declare_wrapperP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {q : Cursor pureSignature} {raw : declaration.Declaration} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare s raw) q = Result.ok (r, s')) :
    ∃ result s₁,
      ((∃ err, result = .Err err ∧ s₁ = s) ∨
        ∃ pre q₁, q = pre ++ q₁ ∧
          bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q₁ = Result.ok (result, s₁)) ∧
      (parse.views.Input.in_module s₁ = Result.ok false →
        parse.transaction.Input.transaction_result s₁ result = Result.ok (r, s')) := by
  have ready : parse.transaction.Input.transaction_ready s = Result.ok (.Ok ()) := by
    simp [parse.transaction.Input.transaction_ready, hrep.1]
  have noRoot : parse.Input.is_root s = Result.ok false :=
    congrArg Result.ok hrep.2.2.2.2.1.views.root
  obtain ⟨rest, h⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.declaration.Input.declare.eq_body] at h
  obtain ⟨_, eq, h⟩ := body_bind_lift_ok h
  rw [ready] at eq
  cases Result.ok_injective eq
  obtain ⟨⟨names, types⟩, _, h⟩ := body_bind_lift_ok h
  obtain ⟨iter, _, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨taken, _⟩, afterNames, scan, h⟩ := body_bind_ok h
  obtain ⟨_, eq, h⟩ := body_bind_lift_ok h
  rw [noRoot] at eq
  cases Result.ok_injective eq
  rw [dite_eq_right Bool.false_ne_true] at h
  obtain ⟨_, eq, h⟩ := body_bind_lift_ok h
  cases Result.ok_injective eq
  obtain ⟨screen, afterScreen, screenRun, h⟩ := body_bind_ok h
  obtain ⟨⟨answer, out⟩, _, dispatch, h⟩ := body_bind_ok h
  refine ⟨answer, out.2.2.1, ?_, ?_⟩
  · rcases declare_dispatch_runP dispatch with refused | ⟨pre, mid, suffix, inner⟩
    · exact .inl refused
    obtain ⟨a, ha⟩ := body_prefix _ _ scan
    obtain ⟨b, hb⟩ := body_prefix _ _ screenRun
    exact .inr ⟨a ++ b ++ pre, mid, by rw [ha, hb, suffix]; simp only [List.append_assoc], inner⟩
  · intro noModule
    obtain ⟨success, eq, finish⟩ := body_bind_lift_ok h
    cases answer with
    | Err err =>
      cases Result.ok_injective eq
      replace finish := (body_dite_neg Bool.false_ne_true).symm.trans finish
      exact (body_lift_ok finish).1
    | Ok u =>
      cases Result.ok_injective eq
      replace finish := (body_dite_pos (show (true : Bool) = true from rfl)).symm.trans finish
      by_cases fresh : (!taken) = true
      · replace finish := (body_dite_pos fresh).symm.trans finish
        obtain ⟨_, eq, finish⟩ := body_bind_lift_ok finish
        rw [noModule] at eq
        cases Result.ok_injective eq
        replace finish := (body_dite_neg Bool.false_ne_true).symm.trans finish
        exact (body_lift_ok finish).1
      · replace finish := (body_dite_neg fresh).symm.trans finish
        exact (body_lift_ok finish).1

end

end Layered.Stateful
