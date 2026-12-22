import Layered.Stateful.EvalPollSimL014
import Layered.Stateful.EvalPollSimRecMutual
import Layered.Stateful.EvalPollSimArbitrary
import Layered.Nbe.TableHas
import Layered.Stateful.EvalPollSimRecBase
import LeapRefinement.Host.Twin.Bodies.L015_1
import LeapRefinement.Host.Twin.Bodies.L016_2
import LeapRefinement.Host.Twin.Bodies.L020_1
import LeapRefinement.Host.Twin.Bodies.L021_1
import LeapRefinement.Host.Twin.Bodies.L022_0
import LeapRefinement.Host.Twin.Bodies.L023_0
import LeapRefinement.Host.Twin.Bodies.L024_0
import LeapRefinement.Host.Twin.Bodies.L024_1
import LeapRefinement.Host.Twin.Bodies.L026_0
import LeapRefinement.Host.Twin.Bodies.L028_0
import LeapRefinement.Host.Twin.Bodies.L030_0
import LeapRefinement.Host.Twin.Reads.L004_0
import LeapRefinement.Host.Twin.Reads.L006_0
import LeapRefinement.Host.Twin.Reads.L012_0
import LeapRefinement.Host.Twin.Reads.L015_1
import LeapRefinement.Host.Twin.Reads.L020_0
import LeapRefinement.Host.ReadsCores

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host.Twin.Body.Kernel.nbe
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement

/-- The first true cancellation poll in a consumed prefix. The tail contains only the
replies consumed after that poll, so a no-resumption fact can constrain it directly. -/
structure FirstTruePoll (used : Cursor pureSignature) where
  before : Cursor pureSignature
  token : limits.CancelToken
  returnedToken : limits.CancelToken
  ticket : Nat
  after : Cursor pureSignature
  cut : used = before ++ ⟨.cancelPoll, token, (true, returnedToken), ticket⟩ :: after
  beforeFalse : AllFalsePolls before

/-- The consumed prefix has a true cancellation poll and no subsequent cancellation poll. -/
def TerminalTruePoll (used : Cursor pureSignature) : Prop :=
  ∃ poll : FirstTruePoll used, AllReplies (fun r => r.site ≠ PureSite.cancelPoll) poll.after

/-- The internal failure that the diagnostic handlers propagate without readback or retry.
An exhausted argument probe has a different status because it sets `aborted`. -/
def EngineCancelled (en : nbe.Engine) : Prop :=
  en.aborted = false ∧ en.budget.reached = some .Cancelled ∧
    ∃ diagnostic, en.failure = some (.Error (.Unsupported diagnostic))

/-- A false-poll run before a terminating true poll only lengthens the
portion of the trace before that poll. -/
theorem TerminalTruePoll.prepend_false {used pre : Cursor pureSignature}
    (stopped : TerminalTruePoll used) (before : AllFalsePolls pre) :
    TerminalTruePoll (pre ++ used) := by
  obtain ⟨poll, noPoll⟩ := stopped
  refine ⟨⟨pre ++ poll.before, poll.token, poll.returnedToken, poll.ticket, poll.after, ?_,
    allFalsePolls_append.mpr ⟨before, poll.beforeFalse⟩⟩, noPoll⟩
  rw [List.append_assoc]
  exact congrArg (pre ++ ·) poll.cut

theorem split_consumed_true_poll
    {q mid rest : Cursor pureSignature}
    (left : ∃ used, q = used ++ mid) (right : ∃ used, mid = used ++ rest) :
    ∃ before after, q = before ++ mid ∧ mid = after ++ rest ∧
      ∀ used, q = used ++ rest → HasTruePoll used →
        HasTruePoll before ∨ (AllFalsePolls before ∧ HasTruePoll after) := by
  obtain ⟨before, eq₁⟩ := left
  obtain ⟨after, eq₂⟩ := right
  refine ⟨before, after, eq₁, eq₂, ?_⟩
  intro used eq hasTrue
  have eq₃ : q = (before ++ after) ++ rest := by rw [eq₁, eq₂, List.append_assoc]
  have same := List.append_cancel_right (eq.symm.trans eq₃)
  subst used
  rcases allFalsePolls_or_hasTruePoll before with falseBefore | trueBefore
  · right
    refine ⟨falseBefore, ?_⟩
    obtain ⟨tok, returned, ticket, mem⟩ := hasTrue
    rcases List.mem_append.mp mem with mem | mem
    · exact False.elim ((allFalsePolls_iff_not_hasTruePoll before).mp falseBefore ⟨tok, returned, ticket, mem⟩)
    · exact ⟨tok, returned, ticket, mem⟩
  · exact .inl trueBefore

theorem FirstTruePoll.of_hasTruePoll {used : Cursor pureSignature}
    (h : HasTruePoll used) : Nonempty (FirstTruePoll used) := by
  induction used with
  | nil =>
    obtain ⟨_, _, _, mem⟩ := h
    cases mem
  | cons reply tail ih =>
    obtain ⟨before, after, left, right, split⟩ :=
      split_consumed_true_poll (q := reply :: tail) (mid := tail) (rest := [])
        ⟨[reply], rfl⟩ ⟨tail, by simp⟩
    have split' := split (reply :: tail) (by simp) h
    have beforeEq : before = [reply] := List.append_cancel_right (left.symm.trans rfl)
    have afterEq : after = tail := by simpa using right.symm
    subst before
    subst after
    rcases split' with first | ⟨falseFirst, hasTail⟩
    · obtain ⟨tok, returned, ticket, mem⟩ := first
      have eq := List.mem_singleton.mp mem
      exact ⟨⟨[], tok, returned, ticket, tail, congrArg (· :: tail) eq.symm, fun _ h => nomatch h⟩⟩
    · obtain ⟨poll⟩ := ih hasTail
      exact ⟨⟨reply :: poll.before, poll.token, poll.returnedToken, poll.ticket, poll.after,
        congrArg (reply :: ·) poll.cut, allFalsePolls_append.mpr ⟨falseFirst, poll.beforeFalse⟩⟩⟩

private def InterruptedFailure (en : nbe.Engine) : Prop :=
  ∃ diagnostic, limits.exceeded .Cancelled = .ok (.Unsupported diagnostic) ∧
    en.failure = some (.Error (.Unsupported diagnostic))

private theorem heartbeat_consumed_poll
    {en en' : nbe.Engine} {res : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.heartbeat en).eval
      (Twin.Body.Kernel.nbe.Engine.heartbeat en).entry q = .ok ((res, en'), rest)) :
    ∃ flag token ticket, q = ⟨.cancelPoll, en.budget.cancel, (flag, token), ticket⟩ :: rest ∧
      en'.aborted = en.aborted ∧ (flag = true → res = .Err () ∧
        en'.budget.reached = some .Cancelled ∧
        InterruptedFailure en') := by
  rw [Twin.Body.Kernel.nbe.Engine.heartbeat.eq_body] at run
  obtain ⟨⟨beat, budget⟩, mid, step, run⟩ := body_bind_ok run
  obtain ⟨flag, token, ticket, cursor, stopped⟩ := budget_beat_poll_split step
  cases beat with
  | Ok _ =>
    obtain ⟨finish, same⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨flag, token, ticket, same ▸ cursor, rfl, fun h => by
      obtain ⟨_, _, eq, _⟩ := stopped h
      cases eq⟩
  | Err err =>
    obtain ⟨finish, same⟩ := body_lift_ok run
    obtain ⟨⟨fail, en₁⟩, failure, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    simp only [nbe.Engine.fail, core.convert.IntoFrom.into,
      nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from, bind_ok] at failure
    cases Result.ok_injective failure
    refine ⟨flag, token, ticket, same ▸ cursor, rfl, ?_⟩
    intro h
    obtain ⟨diagnostic, exactError, errEq, budgetEq⟩ := stopped h
    cases errEq
    subst budget
    exact ⟨rfl, rfl, diagnostic, exactError, rfl⟩

private theorem charge_probe_true_poll_exact
    {en en' : nbe.Engine} {res : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = .ok ((res, en'), rest))
    (notAborted : en.aborted = false) {used : Cursor pureSignature}
    (consumed : q = used ++ rest) (cancelled : HasTruePoll used) :
    TerminalTruePoll used ∧ res = .Err () ∧ en'.aborted = false ∧
      en'.budget.reached = some .Cancelled ∧ InterruptedFailure en' := by
  rw [Twin.Body.Kernel.nbe.Engine.charge_probe.eq_body] at run
  obtain ⟨⟨beat, en₁⟩, mid, step, run⟩ := body_bind_ok run
  obtain ⟨flag, token, ticket, cursor, aborted, stopped⟩ := heartbeat_consumed_poll step
  cases beat with
  | Ok _ =>
    obtain ⟨_, same⟩ := body_lift_ok run
    have single : used = [⟨.cancelPoll, en.budget.cancel, (flag, token), ticket⟩] :=
      List.append_cancel_right (consumed.symm.trans (same ▸ cursor))
    subst used
    obtain ⟨tok, returned, ticket', mem⟩ := cancelled
    have eq := List.mem_singleton.mp mem
    have h : flag = true := by cases eq; rfl
    have impossible := (stopped h).1
    cases impossible
  | Err _ =>
    obtain ⟨finish, same⟩ := body_lift_ok run
    have single : used = [⟨.cancelPoll, en.budget.cancel, (flag, token), ticket⟩] :=
      List.append_cancel_right (consumed.symm.trans (same ▸ cursor))
    subst used
    obtain ⟨tok, returned, ticket', mem⟩ := cancelled
    have eq := List.mem_singleton.mp mem
    have h : flag = true := by cases eq; rfl
    subst flag
    obtain ⟨beatErr, reached, plain⟩ := stopped rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨⟨⟨[], _, _, _, [], rfl, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩,
      beatErr, aborted.trans notAborted, reached, plain⟩

theorem charge_probe_true_poll
    {en en' : nbe.Engine} {res : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = .ok ((res, en'), rest))
    (notAborted : en.aborted = false) {used : Cursor pureSignature}
    (consumed : q = used ++ rest) (cancelled : HasTruePoll used) :
    TerminalTruePoll used ∧ res = .Err () ∧ EngineCancelled en' := by
  obtain ⟨cut, result, aborted, reached, diagnostic, _, failure⟩ :=
    charge_probe_true_poll_exact run notAborted consumed cancelled
  exact ⟨cut, result, aborted, reached, diagnostic, failure⟩

private theorem exceeded_cancelled_is_interrupted {diagnostic : error.Diagnostic}
    (exactError : limits.exceeded .Cancelled = .ok (.Unsupported diagnostic)) :
    diagnostic.exception = .Interrupted := by
  unfold limits.exceeded at exactError
  obtain ⟨observed, resource, exactError⟩ := bind_eq_ok exactError
  cases Result.ok_injective exactError
  unfold error.Diagnostic.resource at resource
  obtain ⟨_, _, resource⟩ := bind_eq_ok resource
  unfold error.Diagnostic.new at resource
  cases Result.ok_injective resource
  rfl

private theorem interrupted_sort_catch {en : nbe.Engine}
    (interrupted : InterruptedFailure en) (expected : Str) :
    nbe.Engine.take_error_if_msg en expected = .ok (none, en) := by
  obtain ⟨d, exactError, failure⟩ := interrupted
  have interrupted := exceeded_cancelled_is_interrupted exactError
  unfold nbe.Engine.take_error_if_msg
  rw [failure]
  simp only [core.option.Option.as_ref, bind_ok, error.ErrorDiagnostic.exception,
    error.ErrorDiagnostic.diagnostic, interrupted, Bool.false_eq_true, ↓reduceIte]

private theorem cancelled_budget_spent {budget : limits.Budget}
    (reached : budget.reached = some .Cancelled) : limits.Budget.spent budget = .ok true := by
  unfold limits.Budget.spent
  rw [reached]
  split <;> rfl

private noncomputable def verdictFailureBody {α : Type} (en : nbe.Engine) :
    Body pureSignature (core.result.Result α (error_ast.Error error.Diagnostic) × nbe.Engine) :=
  (Body.lift en.take_failure).bind fun a =>
    (Body.lift (nbe.Engine.impl.wanted a.2)).bind fun a₁ =>
      if core.option.Option.is_some a₁ = true then
        Body.lift do
          let d ← core.convert.IntoFrom.into error.Diagnostic.Insts.CoreConvertFromShared0Str
            (toStr "stopped for a native verdict")
          Result.ok (core.result.Result.Err (error_ast.Error.Unsupported d), a.2)
      else
        (Twin.Body.Kernel.nbe.diagnostic.exception a.2 a.1).bind fun a =>
          (Body.lift (error.ErrorDiagnostic.local_context_mut a.1)).bind fun a₂ =>
            Option.casesOn a₂.1
              ((Twin.Body.Kernel.error.ErrorDiagnostic.attach (a₂.2 none) a.2.t a.2.env).bind fun a₃ =>
                Body.lift (Result.ok (core.result.Result.Err a₃, a.2)))
              fun val =>
                (Body.lift (nbe.diagnostic.Engine.diagnostic_context a.2)).bind fun a₃ =>
                  (Twin.Body.Kernel.error.ErrorDiagnostic.attach
                    (a₂.2 (some { locals := a₃.locals, bound := val.bound })) a.2.t a.2.env).bind
                    fun a₄ => Body.lift (Result.ok (core.result.Result.Err a₄, a.2))

open Layered.Stateful.EvalPollSim.L014
private structure CancelMemberExit where
  refused : Bool
  aborted : Bool
  reached : Option limits.Exceeded
  failure : Option nbe.Failure

private def resultFailed {α : Type} : core.result.Result α nbe.Fail → Bool
  | .Ok _ => false
  | .Err _ => true

private def cancelExit (refused : Bool) (en : nbe.Engine) : CancelMemberExit :=
  ⟨refused, en.aborted, en.budget.reached, en.failure⟩

open Lean Meta Elab Command in
private partial def findProductField (recordName : Name) (ty value : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty := ty.consumeMData.headBeta
  let ty ← if ty.isAppOf recordName || ty.isAppOfArity ``Prod 2 then pure ty else whnf ty
  if ty.isAppOf recordName then return some (value, ty)
  unless ty.isAppOfArity ``Prod 2 do return none
  let fields := ty.getAppArgs
  if let some hit ← findProductField recordName fields[0]! (mkProj ``Prod 0 value) then return some hit
  findProductField recordName fields[1]! (mkProj ``Prod 1 value)

open Lean Meta in
private def failedOf (ty out : Expr) : MetaM Expr := do
  match ← findProductField ``core.result.Result ty out with
  | none => pure (mkConst ``Bool.false)
  | some (result, resultType) => pure (mkApp2 (mkConst ``resultFailed) resultType.getAppArgs[0]! result)

open Lean Meta Elab Command in
private partial def cancelExitOf (owner : Name) (type out : Expr) : MetaM Expr := do
  let type ← whnfR type
  if type.isAppOfArity ``Sum 2 then
    let arms ← type.getAppArgs.mapIdxM fun i ty =>
      withLocalDeclD `out ty fun arm => do
        let post ← if owner == ``Engine.probe_spines_loop && i == 1 then do
          let fields ← unpackTuple arm 39
          let refused ← failedOf ty arm
          let reached ← mkProjection fields[25]! `reached
          pure (mkApp4 (mkConst ``CancelMemberExit.mk) refused fields[35]! reached fields[36]!)
        else cancelExitOf owner ty arm
        mkLambdaFVars #[arm] post
    return ← mkAppM ``Sum.elim #[arms[0]!, arms[1]!, out]

  let (liveType, live) ← if owner == ``Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut ||
      owner == ``Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut then do
    let parts ← unpackTuple out 5
    let live := mkApp parts[4]! parts[1]!
    pure (← inferType live, live)
  else if owner == ``Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut then do
    let parts ← unpackTuple out 3
    let live := mkApp parts[2]! parts[1]!
    pure (← inferType live, live)
  else pure (type, out)
  let some engine ← findProductField ``nbe.Engine liveType live
    | throwError "could not find the output engine of member {owner}: {type}"
  return mkApp2 (mkConst ``cancelExit) (← failedOf type out) engine.1

open Lean Meta in
private meta def cancelTable (family result : Name) (extract : Name → Expr → Expr → MetaM Expr) :
    MetaM Expr := do
  let iTy ← l014MemberIndex
  let family := mkConst family
  let motive ← withLocalDeclD `i iTy fun i => do
    mkLambdaFVars #[i] (← mkArrow (mkApp family i) (mkConst result))
  buildMemberTable motive fun owner => do
    let ty ← withTransparency .default (whnf (mkApp family (mkConst (owner ++ `index))))
    withLocalDeclD `x ty fun x => do
      mkLambdaFVars #[x] (← extract owner ty x)

open Lean Meta Elab Term in
local elab "cancel_input_table" : term => do
  let fields := getStructureFields (← getEnv) ``nbe.Engine
  let some aborted := fields.findIdx? (fun field => field.getString! == "aborted")
    | throwError "could not locate the engine abort field"
  cancelTable ``Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In ``Bool fun owner ty x => do
    let some engine ← findProductField ``nbe.Engine ty x
      | throwError "could not find the input engine of member {owner}: {ty}"
    return mkProj ``nbe.Engine aborted engine.1

open Lean Meta Elab Term in
local elab "cancel_exit_table" : term =>
  cancelTable ``Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out ``CancelMemberExit cancelExitOf

-- Synthesize the live engine projection for each generated member argument.
private def cancelInputAborted : (i : _) → In i → Bool := cancel_input_table

-- Synthesize the result and live state projection for each generated member exit.
private def cancelMemberExit : (i : _) → Out i → CancelMemberExit := cancel_exit_table

example (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32) :
    cancelInputAborted Engine.infer.index (en, ck, env₁, e) = en.aborted := rfl

example (en : nbe.Engine) (v : nbe.V) :
    cancelMemberExit Engine.infer.index (.Ok v, en) = ⟨false, en.aborted, en.budget.reached, en.failure⟩ := rfl

private def CancelMemberPost (exit : CancelMemberExit)
    (q rest : Cursor pureSignature) : Prop :=
  (exit.refused = false → exit.aborted = false) ∧
    ∀ used, q = used ++ rest → HasTruePoll used →
      TerminalTruePoll used ∧ exit.refused = true ∧ exit.aborted = false ∧
        exit.reached = some .Cancelled ∧
        ∃ diagnostic, limits.exceeded .Cancelled = .ok (.Unsupported diagnostic) ∧
          exit.failure = some (.Error (.Unsupported diagnostic))

private def L014CancelSpec (own : Option InputId) (i : _) (x : In i)
    (q : Cursor pureSignature) (out : Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q → cancelInputAborted i x = false →
      CancelMemberPost (cancelMemberExit i out) q rest)

private theorem cancel_compose_after_false
    {q mid rest pre : Cursor pureSignature} {exit : CancelMemberExit}
    (cut : q = pre ++ mid)
    (falseBefore : AllFalsePolls pre)
    (consumed : ∃ used, mid = used ++ rest)
    (post : CancelMemberPost exit mid rest) :
    CancelMemberPost exit q rest := by
  refine ⟨post.1, ?_⟩
  intro used cursor truePoll
  obtain ⟨u₁, u₂, left, right, split⟩ := split_consumed_true_poll ⟨pre, cut⟩ consumed
  rcases split used cursor truePoll with trueBefore | ⟨falseBefore', trueAfter⟩
  · have same := List.append_cancel_right (left.symm.trans cut)
    exact False.elim ((allFalsePolls_iff_not_hasTruePoll _).mp (same.symm ▸ falseBefore) trueBefore)
  · have realCut : q = (u₁ ++ u₂) ++ rest := by rw [left, right, List.append_assoc]
    have same := List.append_cancel_right (cursor.symm.trans realCut)
    subst used
    obtain ⟨done, fields⟩ := post.2 u₂ right trueAfter
    exact ⟨done.prepend_false falseBefore', fields⟩

private theorem l014_cancel_sort_step (own : Option InputId) (x : In Engine.sort_level.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.sort_level.index x) (members Engine.sort_level.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  rw [show members Engine.sort_level.index = Engine.sort_level.member from
    member_eq% Engine.sort_level.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.sort_level.member at run
  obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have post := (ih Engine.whnf.index (en, v) q (r, en₁) mid step).2 legal ready
  cases r with
  | Err err =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    subst mid
    exact post
  | Ok val =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    have noTrue : ∀ used, q = used ++ rest → ¬ HasTruePoll used := by
      intro used cursor truePoll
      have impossible : false = true := (post.2 used cursor truePoll).2.1
      cases impossible
    have ready₁ : en₁.aborted = false := post.1 rfl
    refine ⟨?_, fun used cursor truePoll => False.elim (noTrue used cursor truePoll)⟩
    obtain ⟨view, _, finish⟩ := bind_eq_ok finish
    obtain ⟨value, _, finish⟩ := bind_eq_ok finish
    cases value <;> first
      | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
         exact fun _ => ready₁)
      | (obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
         exact fun h => by cases h)

private theorem sort_catch_exit
    {after : nbe.Engine → Result (nbe.Fail × nbe.Engine)}
    {en en' : nbe.Engine} {res : core.result.Result U32 nbe.Fail}
    (run : (do
      let (found, en₁) ← nbe.Engine.take_error_if_msg en (toStr "type expected")
      if core.option.Option.is_some found = true then
        let (failure, en₂) ← after en₁
        Result.ok ((core.result.Result.Err failure : core.result.Result U32 nbe.Fail), en₂)
      else
        Result.ok ((core.result.Result.Err () : core.result.Result U32 nbe.Fail), en₁)) = .ok (res, en')) :
    resultFailed res = true ∧ (InterruptedFailure en → res = .Err () ∧ en' = en) := by
  obtain ⟨⟨found, en₁⟩, take, finish⟩ := bind_eq_ok run
  refine ⟨?_, ?_⟩
  · cases found with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      rfl
    | some _ =>
      obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      rfl
  · intro interrupted
    rw [interrupted_sort_catch interrupted] at take
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective take)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨rfl, rfl⟩

private theorem l014_cancel_source_sort_level_step (own : Option InputId) (x : In Engine.source_sort_level.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.source_sort_level.index x) (members Engine.source_sort_level.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v, env₁, expr⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  rw [show members Engine.source_sort_level.index = Engine.source_sort_level.member from
    member_eq% Engine.source_sort_level.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.source_sort_level.member at run
  obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have post := (ih Engine.sort_level.index (en, v) q (r, en₁) mid step).2 legal ready
  cases r with
  | Ok _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    subst mid
    exact post
  | Err err =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    obtain ⟨failed, fromInterrupted⟩ := sort_catch_exit (after := fun en₂ =>
      nbe.diagnostic.Engine.diagnostic' en₂ (.TypeExpected (.Source env₁ expr))) finish
    refine ⟨?_, ?_⟩
    · intro impossible
      change resultFailed res = false at impossible
      rw [failed] at impossible
      cases impossible
    · intro used cursor truePoll
      obtain ⟨cut, _, stopped, reached, diagnostic, exactError, failure⟩ := post.2 used cursor truePoll
      obtain ⟨rfl, rfl⟩ := fromInterrupted ⟨diagnostic, exactError, failure⟩
      exact ⟨cut, rfl, stopped, reached, diagnostic, exactError, failure⟩

private theorem l014_cancel_value_sort_level_step (own : Option InputId) (x : In Engine.value_sort_level.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.value_sort_level.index x) (members Engine.value_sort_level.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v, expr⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  rw [show members Engine.value_sort_level.index = Engine.value_sort_level.member from
    member_eq% Engine.value_sort_level.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.value_sort_level.member at run
  obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have post := (ih Engine.sort_level.index (en, v) q (r, en₁) mid step).2 legal ready
  cases r with
  | Ok _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    subst mid
    exact post
  | Err err =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    obtain ⟨failed, fromInterrupted⟩ := sort_catch_exit (after := fun en₂ => nbe.Engine.value_type_expected en₂ expr) finish
    refine ⟨?_, ?_⟩
    · intro impossible
      change resultFailed res = false at impossible
      rw [failed] at impossible
      cases impossible
    · intro used cursor truePoll
      obtain ⟨cut, _, stopped, reached, diagnostic, exactError, failure⟩ := post.2 used cursor truePoll
      obtain ⟨rfl, rfl⟩ := fromInterrupted ⟨diagnostic, exactError, failure⟩
      exact ⟨cut, rfl, stopped, reached, diagnostic, exactError, failure⟩

private theorem absent_arguments_abort_frame
    {en en' : nbe.Engine} {n : U32} {mask : U64} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.absent_arguments en n).eval
      (Twin.Body.Kernel.nbe.Engine.absent_arguments en n).entry q = .ok ((mask, en'), rest)) :
    en' = en := by
  rw [Twin.Body.Kernel.nbe.Engine.absent_arguments.eq_body] at run
  obtain ⟨hidden, _, run⟩ := body_bind_lift_ok run
  by_cases hide : hidden = true
  · exact (Prod.mk.inj (Result.ok_injective (body_lift_ok ((body_dite_pos hide).symm.trans run)).1)).2.symm
  replace run := (body_dite_neg hide).symm.trans run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨decl, _, _, run⟩ := body_bind_ok run
  cases decl with
  | none => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
  | some d =>
    dsimp only at run
    cases hk : d.kind <;> rw [hk] at run
    all_goals try exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
    rename_i value height
    by_cases unsafeDecl : d.unsafe_ = true
    · exact (Prod.mk.inj (Result.ok_injective (body_lift_ok ((body_dite_pos unsafeDecl).symm.trans run)).1)).2.symm
    · replace run := (body_dite_neg unsafeDecl).symm.trans run
      by_cases partialDecl : d.partial = true
      · exact (Prod.mk.inj (Result.ok_injective (body_lift_ok ((body_dite_pos partialDecl).symm.trans run)).1)).2.symm
      · replace run := (body_dite_neg partialDecl).symm.trans run
        obtain ⟨⟨body, arity⟩, _, _, run⟩ := body_bind_ok run
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨used, _, _, run⟩ := body_bind_ok run
        by_cases allVars : used = scope_backend.ALL_VARIABLES
        · exact (Prod.mk.inj (Result.ok_injective (body_lift_ok ((body_dite_pos allVars).symm.trans run)).1)).2.symm
        · replace run := (body_dite_neg allVars).symm.trans run
          obtain ⟨_, _, _, run⟩ := body_bind_ok run
          exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm

private theorem absent_arguments_no_poll (en : nbe.Engine) (n : U32) :
    (Twin.Body.Kernel.nbe.Engine.absent_arguments en n).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem no_true_poll_of_no_poll {used : Cursor pureSignature}
    (noPoll : AllReplies (fun r => r.site ≠ PureSite.cancelPoll) used) :
    ¬ HasTruePoll used := by
  rintro ⟨tok, returned, ticket, present⟩
  exact noPoll _ present rfl

private theorem l014_cancel_signature_step (own : Option InputId) (x : In Engine.signature.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.signature.index x) (members Engine.signature.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, n⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  rw [show members Engine.signature.index = Engine.signature.member from
    member_eq% Engine.signature.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.signature.member at run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached with
  | some _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    subst rest
    refine ⟨fun _ => ready, ?_⟩
    intro used cursor truePoll
    have empty : used = [] := List.append_cancel_right (cursor.symm.trans rfl)
    subst used
    obtain ⟨_, _, _, mem⟩ := truePoll
    cases mem
  | none =>
    obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
    have post := (ih Engine.declared_signature.index (en, n) q (r, en₁) mid step).2 legal ready
    have pre := (ih Engine.declared_signature.index (en, n) q (r, en₁) mid step).1
    cases r with
    | Ok value =>
      obtain ⟨⟨_, en₂⟩, _, absent, run⟩ := bind_body_ok run
      have unchanged := absent_arguments_abort_frame absent
      obtain ⟨extra, after, noPoll⟩ := (absent_arguments_no_poll _ _).eval_consumed absent
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      subst en₂
      refine ⟨fun _ => post.1 rfl, ?_⟩
      intro used cursor truePoll
      obtain ⟨before, suffix, left, right, split⟩ :=
        split_consumed_true_poll pre ⟨extra, same ▸ after⟩
      rcases split used cursor truePoll with trueBefore | ⟨_, trueAfter⟩
      · have absurd : false = true := (post.2 before left trueBefore).2.1
        cases absurd
      · have exactExtra : suffix = extra := List.append_cancel_right (right.symm.trans (same ▸ after))
        subst suffix
        exact False.elim (no_true_poll_of_no_poll noPoll trueAfter)
    | Err _ =>
      by_cases wasAborted : en₁.aborted = true
      · replace run := (evalWith_dite_pos wasAborted).symm.trans run
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        subst mid
        exact post
      · replace run := (evalWith_dite_neg wasAborted).symm.trans run
        obtain ⟨spent, spentEq, run⟩ := bind_lift_ok run
        by_cases isSpent : spent = true
        · replace run := (evalWith_dite_pos isSpent).symm.trans run
          obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
          subst mid
          exact post
        · replace run := (evalWith_dite_neg isSpent).symm.trans run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨⟨_, en₂⟩, _, absent, run⟩ := bind_body_ok run
          have unchanged := absent_arguments_abort_frame absent
          obtain ⟨extra, after, noPoll⟩ := (absent_arguments_no_poll _ _).eval_consumed absent
          obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
          obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
          subst en₂
          refine ⟨fun _ => Bool.eq_false_of_not_eq_true wasAborted, ?_⟩
          intro used cursor truePoll
          obtain ⟨before, suffix, left, right, split⟩ :=
            split_consumed_true_poll pre ⟨extra, same ▸ after⟩
          rcases split used cursor truePoll with trueBefore | ⟨_, trueAfter⟩
          · have reached : en₁.budget.reached = some .Cancelled := (post.2 before left trueBefore).2.2.2.1
            exact False.elim (isSpent (Result.ok_injective (spentEq.symm.trans (cancelled_budget_spent reached))))
          · have exactExtra : suffix = extra := List.append_cancel_right (right.symm.trans (same ▸ after))
            subst suffix
            exact False.elim (no_true_poll_of_no_poll noPoll trueAfter)

private theorem CancelMemberPost.noReads {q rest : Cursor pureSignature}
    {exit : CancelMemberExit} (success : exit.refused = false → exit.aborted = false)
    (same : q = rest) : CancelMemberPost exit q rest := by
  refine ⟨success, ?_⟩
  intro used cursor truePoll
  have empty : used = [] := List.append_cancel_right (cursor.symm.trans same)
  subst used
  obtain ⟨_, _, _, mem⟩ := truePoll
  cases mem

private theorem l014_cancel_ty_value_step (own : Option InputId) (x : In Engine.ty_value.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.ty_value.index x) (members Engine.ty_value.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, ty⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  change (Twin.Body.Kernel.nbe.Engine.ty_value.member (en, ty)).evalWith calls _ q =
    .ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.ty_value.member at run
  cases ty with
  | Value _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact .noReads (fun _ => ready) same.symm
  | Term env₁ e =>
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.eval.index)
      (x := (en, env₁, e)) run
    exact (ih Engine.eval.index (en, env₁, e) q (res, en') rest call).2 legal ready

/-- A successful call rules out a true poll. Pure postprocessing only has
to preserve the abort bit to maintain the cancellation postcondition. -/
private theorem CancelMemberPost.afterSuccess {q rest : Cursor pureSignature}
    {before after : CancelMemberExit} (post : CancelMemberPost before q rest)
    (success : before.refused = false) (same : after.aborted = before.aborted) :
    CancelMemberPost after q rest := by
  refine ⟨fun _ => same.trans (post.1 success), ?_⟩
  intro used cut polled
  exact False.elim (Bool.noConfusion (success.symm.trans (post.2 used cut polled).2.1))

private theorem l014_cancel_lam_domain_step (own : Option InputId) (x : In Engine.lam_domain.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.lam_domain.index x) (members Engine.lam_domain.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  rcases out with ⟨res, en'⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  change (Twin.Body.Kernel.nbe.Engine.lam_domain.member (en, v)).evalWith calls _ q =
    .ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.lam_domain.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨slot, _, run⟩ := bind_lift_ok run
  obtain ⟨s, decoded, run⟩ := bind_lift_ok run
  cases s with
  | inr out =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    have outEq : out = (res, en') := Result.ok_injective finish
    cases hval : slot.val with
    | LamType d _ _ =>
      rw [hval] at decoded
      have outEq' : (core.result.Result.Ok d, en) = out :=
        Sum.inr.inj (Result.ok_injective decoded)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (outEq'.trans outEq)
      exact .noReads (fun _ => ready) same.symm
    | _ =>
      rw [hval] at decoded
      simp at decoded
  | inl pair =>
    rcases pair with ⟨dom, env₁⟩
    by_cases cached : (slot.whnf_or_domain != nbe.NONE) = true
    · replace run := (evalWith_dite_pos cached).symm.trans run
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact .noReads (fun _ => ready) same.symm
    · replace run := (evalWith_dite_neg cached).symm.trans run
      obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
      have post := (ih Engine.eval.index (en, env₁, dom) q (r, en₁) mid step).2 legal ready
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid
      cases r with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        exact post
      | Ok _ =>
        obtain ⟨next, write, finish⟩ := bind_eq_ok finish
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        have frame := Rec.nbe.region.Engine.set_domain.rec_mode en₁.native en₁.wanted en₁.aborted
          en₁.probe en₁ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ write
        exact post.afterSuccess rfl frame.2.2.1

private theorem CancelMemberPost.false_of_success
    {q rest used : Cursor pureSignature} {exit : CancelMemberExit}
    (post : CancelMemberPost exit q rest) (cut : q = used ++ rest)
    (success : exit.refused = false) : AllFalsePolls used := by
  apply (allFalsePolls_iff_not_hasTruePoll _).mpr
  intro truePoll
  exact Bool.noConfusion (success.symm.trans (post.2 used cut truePoll).2.1)

private theorem l014_cancel_probe_spines_loop_step (own : Option InputId) (x : In Engine.probe_spines_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.probe_spines_loop.index x) (members Engine.probe_spines_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.2.1.aborted = false at ready
  rw [show members Engine.probe_spines_loop.index = Engine.probe_spines_loop.member from
    member_eq% Engine.probe_spines_loop.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.probe_spines_loop.member at run
  obtain ⟨⟨next, range⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    exact .noReads (fun _ => ready) same.symm
  | some i =>
    obtain ⟨branch, selected, run⟩ := bind_lift_ok run
    dsimp only at selected
    cases branch with
    | inr next =>
      obtain ⟨nextOut, mid, step, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
      have eq := Result.ok_injective finish
      subst nextOut
      subst mid
      have readyNext : next.1.aborted = false := by
        split at selected
        · obtain ⟨_, _, selected⟩ := bind_eq_ok selected
          obtain ⟨_, _, selected⟩ := bind_eq_ok selected
          split at selected
          · cases Sum.inr.inj (Result.ok_injective selected)
            exact ready
          · have bad := Result.ok_injective selected
            cases bad
        · have bad := Result.ok_injective selected
          cases bad
      exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal readyNext
    | inl next =>
      obtain ⟨path, mid, step, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨_, _, step⟩ := bind_lift_ok step
      obtain ⟨lhs, _, step⟩ := bind_lift_ok step
      obtain ⟨_, _, step⟩ := bind_lift_ok step
      obtain ⟨rhs, _, step⟩ := bind_lift_ok step
      obtain ⟨sameArg, _, step⟩ := bind_lift_ok step
      by_cases equal : sameArg = true
      · replace step := (evalWith_dite_pos equal).symm.trans step
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
        have eq := Result.ok_injective finish
        subst path
        subst mid
        exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
      · replace step := (evalWith_dite_neg equal).symm.trans step
        obtain ⟨⟨r, en₁⟩, after, comparison, step⟩ := bind_call_ok step
        have post : CancelMemberPost (cancelExit (resultFailed r) en₁) q after :=
          (ih _ _ _ _ _ comparison).2 legal ready
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
        have readPrefix := consumed _ _ _ _ _ comparison
        rw [same] at run
        clear same
        simp only [core.mem.take, core.default.DefaultBool.default, bind_ok, Aeneas.Std.uncurry_apply_pair] at finish
        by_cases exhausted : en₁.aborted = true
        · erw [ite_eq_left exhausted] at finish
          have eq := Result.ok_injective finish
          subst path
          have tail := MBody.evalWith_call_ok run
          obtain ⟨pre, cut⟩ := readPrefix
          have falseBefore : AllFalsePolls pre := (allFalsePolls_iff_not_hasTruePoll _).mpr (fun truePoll =>
            Bool.noConfusion (exhausted.symm.trans (post.2 pre cut truePoll).2.2.1))
          have tailPost := ih _ _ _ _ _ tail
          exact cancel_compose_after_false cut falseBefore tailPost.1
            (tailPost.2 (allReplies_suffix (cut ▸ legal)) rfl)
        · erw [ite_eq_right exhausted] at finish
          cases r with
          | Err _ =>
            have eq := Result.ok_injective finish
            subst path
            obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
            rw [← Result.ok_injective finish]
            subst rest
            change CancelMemberPost ⟨true, false, en₁.budget.reached, en₁.failure⟩ q after
            refine ⟨(fun h => by cases h), ?_⟩
            intro used cursor truePoll
            obtain ⟨done, _, _, reached, plain⟩ := post.2 used cursor truePoll
            exact ⟨done, rfl, rfl, reached, plain⟩
          | Ok equal =>
            dsimp only at finish
            by_cases yes : equal = true
            · rw [ite_eq_left yes] at finish
              have eq := Result.ok_injective finish
              subst path
              have tail := MBody.evalWith_call_ok run
              obtain ⟨pre, cut⟩ := readPrefix
              have tailPost := ih _ _ _ _ _ tail
              exact cancel_compose_after_false cut (post.false_of_success cut rfl) tailPost.1
                (tailPost.2 (allReplies_suffix (cut ▸ legal)) rfl)
            · rw [ite_eq_right yes] at finish
              have eq := Result.ok_injective finish
              subst path
              obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
              rw [← Result.ok_injective finish]
              subst rest
              exact ⟨fun _ => rfl, fun used cut truePoll => by
                have bad : false = true := (post.2 used cut truePoll).2.1
                cases bad⟩

private def probeSpinesSeedExit
    (seed : (nbe.Engine × U64) ⊕ (core.result.Result Bool nbe.Fail × nbe.Engine)) :
    CancelMemberExit :=
  seed.elim (fun x => cancelExit false x.1) (fun x => cancelExit (resultFailed x.1) x.2)

private theorem l014_cancel_probe_spines_step (own : Option InputId) (x : In Engine.probe_spines.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.probe_spines.index x) (members Engine.probe_spines.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, a, b⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.probe_spines.index = Engine.probe_spines.member from
    member_eq% Engine.probe_spines.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.probe_spines.member at run
  by_cases probing : core.option.Option.is_some en.probe = true
  · replace run := (evalWith_dite_pos probing).symm.trans run
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
  · replace run := (evalWith_dite_neg probing).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨sp₁, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨sp₂, _, run⟩ := bind_lift_ok run
    by_cases sameSpines : sp₁.2 = sp₂.2
    · replace run := (evalWith_dite_pos sameSpines).symm.trans run
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      rw [← Result.ok_injective finish]
      exact .noReads (fun _ => ready) same.symm
    · replace run := (evalWith_dite_neg sameSpines).symm.trans run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨len₁, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨len₂, _, run⟩ := bind_lift_ok run
      by_cases unequalLength : (len₁ != len₂) = true
      · replace run := (evalWith_dite_pos unequalLength).symm.trans run
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
        rw [← Result.ok_injective finish]
        exact .noReads (fun _ => ready) same.symm
      · replace run := (evalWith_dite_neg unequalLength).symm.trans run
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨value, _, run⟩ := bind_lift_ok run
        obtain ⟨seed, mid, step, run⟩ := MBody.evalWith_bind_ok run
        have seedPost : CancelMemberPost (probeSpinesSeedExit seed) q mid := by
          cases value with
          | Neutral head _ =>
            cases head
            all_goals try
              obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
              rw [← Result.ok_injective finish]
              exact .noReads (fun _ => ready) same.symm
            obtain ⟨⟨r, en₁⟩, after, specRun, step⟩ := bind_call_ok step
            have post := (ih _ _ _ _ _ specRun).2 legal ready
            obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
            subst after
            cases r with
            | Err _ =>
              rw [← Result.ok_injective finish]
              exact post
            | Ok _ =>
              obtain ⟨_, _, finish⟩ := bind_eq_ok finish
              rw [← Result.ok_injective finish]
              exact post
          | _ =>
            obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
            rw [← Result.ok_injective finish]
            exact .noReads (fun _ => ready) same.symm
        cases seed with
        | inr refused =>
          obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
          rw [← Result.ok_injective finish]
          subst mid
          exact seedPost
        | inl proceed =>
          obtain ⟨w, after, iter, run⟩ := bind_call_ok run
          obtain ⟨pre, cut⟩ := member_prefix consumed _ _ step
          have iterPost := (ih _ _ _ _ _ iter).2 (allReplies_suffix (cut ▸ legal)) (seedPost.1 rfl)
          have afterFalse := seedPost.false_of_success cut rfl
          obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
          subst after
          have iterPrefix := consumed _ _ _ _ _ iter
          have post := cancel_compose_after_false cut afterFalse iterPrefix iterPost
          cases w with
          | inl w =>
            rcases w with ⟨result, stopped⟩
            rw [← Result.ok_injective finish]
            exact post
          | inr w =>
            rcases w with ⟨r, t, packed, extra, metadata, env₁, ctx, store, params, locals, binders,
              localInfer, localEval, localValues, scope₁, unsafe_, known, strings, eager, native,
              wanted, d, depth, depthLimit, budget, admission, inWhnf, firstTrialEnv, trialEvals,
              threshold, region, fps, keys, closures, aborted, failure, range, rangeBack⟩
            rw [← Result.ok_injective finish]
            exact post

private theorem l014_cancel_conv_inner_step (own : Option InputId) (x : In Engine.conv_inner.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_inner.index x)
      (members Engine.conv_inner.index x) := by
  intro calls ih q out rest run
  rw [show members Engine.conv_inner.index = Engine.conv_inner.member from
    member_eq% Engine.conv_inner.index] at run
  unfold Engine.conv_inner.member at run
  exact ih Engine.conv_inner_loop0.index _ q out rest (MBody.evalWith_call_ok run)

private theorem l014_cancel_conv_step (own : Option InputId) (x : In Engine.conv.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv.index x) (members Engine.conv.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, a, b⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv.index = Engine.conv.member from
    member_eq% Engine.conv.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.conv.member at run
  obtain ⟨visited, _, run⟩ := bind_lift_ok run
  obtain ⟨eager, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨res, next, owned, saved⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed res) next) q mid :=
    (ih _ _ _ _ _ step).2 legal ready
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  cases owned with
  | true =>
    obtain ⟨slice, _, finish⟩ := bind_eq_ok finish
    cases res with
    | Err _ =>
      unfold nbe.region.Engine.exit_conv_region at finish
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      rw [← Result.ok_injective finish]
      exact post
    | Ok val =>
      have frame := Rec.nbe.region.Engine.exit_conv_region.rec_mode next.native next.wanted next.aborted
        next.probe next (.Ok val) slice eager out ⟨rfl, rfl, rfl, rfl⟩ finish
      exact post.afterSuccess rfl frame.2.2.2.1
  | false =>
    cases res with
    | Err _ =>
      rw [← Result.ok_injective finish]
      exact post
    | Ok val =>
      obtain ⟨iter, _, finish⟩ := bind_eq_ok finish
      obtain ⟨final, update, finish⟩ := bind_eq_ok finish
      rw [← Result.ok_injective finish]
      have frame := Rec.nbe.Engine.conv_loop.rec_mode next.native next.wanted next.aborted
        next.probe iter next eager val final ⟨rfl, rfl, rfl, rfl⟩ update
      exact post.afterSuccess rfl frame.2.2.1

private abbrev NativeBigUInt := num_bigint.biguint.BigUint
private abbrev NativeOperandsResult := core.result.Result (Option (NativeBigUInt × NativeBigUInt)) nbe.Fail

private def nativeOperandsRouteExit (en : nbe.Engine)
    (route : Unit ⊕ ((NativeOperandsResult × nbe.Engine) ⊕ (nbe.Engine × Option NativeBigUInt))) :
    CancelMemberExit :=
  route.elim (fun _ => cancelExit false en)
    (fun r => r.elim (fun p => cancelExit (resultFailed p.1) p.2) (fun p => cancelExit false p.1))

private def nativeOperandsLeftExit
    (left : (nbe.Engine × Option NativeBigUInt) ⊕ (NativeOperandsResult × nbe.Engine)) : CancelMemberExit :=
  left.elim (fun p => cancelExit false p.1) (fun p => cancelExit (resultFailed p.1) p.2)

set_option hygiene false in
local macro "operands_inl " h:term:max : tactic => `(tactic| (
  obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok $h
  cases Result.ok_injective ret
  exact .noReads (fun _ => ready) same.symm))

private theorem l014_cancel_native_operands_step (own : Option InputId) (x : In Engine.native_operands.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.native_operands.index x) (members Engine.native_operands.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, op, nativeName, lhs, rhs, whnf⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  change (Twin.Body.Kernel.nbe.Engine.native_operands.member (en, op, nativeName, lhs, rhs, whnf)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.native_operands.member at run
  obtain ⟨isAdd, _, run⟩ := bind_lift_ok run
  obtain ⟨s, m1, route, run⟩ := MBody.evalWith_bind_ok run
  have routePost : CancelMemberPost (nativeOperandsRouteExit en s) q m1 := by
    by_cases add : isAdd = true
    case neg => operands_inl ((evalWith_dite_neg add).symm.trans route)
    replace route := (evalWith_dite_pos add).symm.trans route
    obtain ⟨t1, m2, inner1, fin1⟩ := MBody.evalWith_bind_ok route
    obtain ⟨ret1, hm1⟩ := MBody.evalWith_lift_ok fin1
    rw [hm1]
    suffices h1 : CancelMemberPost (nativeOperandsRouteExit en t1) q m2 by
      rcases t1 with _ | _ <;> cases Result.ok_injective ret1 <;> exact h1
    by_cases reducing : whnf = true
    case neg => operands_inl ((evalWith_dite_neg reducing).symm.trans inner1)
    replace inner1 := (evalWith_dite_pos reducing).symm.trans inner1
    obtain ⟨t2, m3, inner2, fin2⟩ := MBody.evalWith_bind_ok inner1
    obtain ⟨ret2, hm2⟩ := MBody.evalWith_lift_ok fin2
    rw [hm2]
    suffices h2 : CancelMemberPost (nativeOperandsRouteExit en t2) q m3 by
      rcases t2 with _ | _ <;> cases Result.ok_injective ret2 <;> exact h2
    by_cases probe : core.option.Option.is_none en.probe = true
    case neg => operands_inl ((evalWith_dite_neg probe).symm.trans inner2)
    replace inner2 := (evalWith_dite_pos probe).symm.trans inner2
    obtain ⟨_, _, inner2⟩ := bind_lift_ok inner2
    obtain ⟨_, _, inner2⟩ := bind_lift_ok inner2
    obtain ⟨isRecursor, _, inner2⟩ := bind_lift_ok inner2
    by_cases recursor : isRecursor = true
    case neg => operands_inl ((evalWith_dite_neg recursor).symm.trans inner2)
    replace inner2 := (evalWith_dite_pos recursor).symm.trans inner2
    obtain ⟨⟨r, en1⟩, m4, call, inner2⟩ := bind_call_ok inner2
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok inner2
    cases r <;> cases Result.ok_injective ret <;> exact post
  obtain ⟨pre1, cut1⟩ := member_prefix consumed _ _ route
  obtain ⟨s1, m5, left, run⟩ := MBody.evalWith_bind_ok run
  have leftPost : CancelMemberPost (nativeOperandsLeftExit s1) q m5 := by
    rcases s with _ | p | p
    · refine cancel_compose_after_false cut1 (routePost.false_of_success cut1 rfl)
        (member_prefix consumed _ _ left) ?_
      obtain ⟨⟨r, en1⟩, m6, call, left⟩ := bind_call_ok left
      have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut1 ▸ legal)) (routePost.1 rfl)
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok left
      cases r <;> cases Result.ok_injective ret <;> exact post
    all_goals
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok left
      cases Result.ok_injective ret
      exact routePost
  rcases s1 with ⟨en2, number⟩ | p
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact leftPost
  cases number with
  | none =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact leftPost
  | some first =>
    obtain ⟨w5, cut5'⟩ := member_prefix consumed _ _ left
    have cut5 : q = (pre1 ++ w5) ++ m5 := by rw [cut1, cut5', List.append_assoc]
    refine cancel_compose_after_false cut5 (leftPost.false_of_success cut5 rfl)
      (member_prefix consumed _ _ run) ?_
    obtain ⟨⟨r, en3⟩, m7, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut5 ▸ legal)) (leftPost.1 rfl)
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact post
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact post

private theorem verdict_failure_returns_error
    {α : Type} {en en' : nbe.Engine} {q rest : Cursor pureSignature}
    {res : core.result.Result α (error_ast.Error error.Diagnostic)}
    (run : (verdictFailureBody (α := α) en).eval (verdictFailureBody (α := α) en).entry q =
      .ok ((res, en'), rest)) :
    ∃ err, res = .Err err := by
  unfold verdictFailureBody at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨wanted, _, run⟩ := body_bind_lift_ok run
  by_cases wantsNative : core.option.Option.is_some wanted = true
  · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_pos wantsNative).symm.trans run)
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact ⟨_, rfl⟩
  · replace run := (body_dite_neg wantsNative).symm.trans run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨⟨sourceContext, _⟩, _, run⟩ := body_bind_lift_ok run
    cases sourceContext with
    | none =>
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      obtain ⟨finish, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨_, rfl⟩
    | some _ =>
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      obtain ⟨finish, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨_, rfl⟩

private theorem infer_term_success_infer
    {en en' : nbe.Engine} {q rest : Cursor pureSignature} {check₁ : Bool} {e : U32}
    {v : nbe.V}
    (run : (Twin.Body.Kernel.nbe.Engine.infer_term en check₁ e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_term en check₁ e).entry q =
        .ok ((.Ok v, en'), rest)) :
    (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check₁ nbe.ROOT e).entry q =
        .ok ((.Ok v, en'), rest) := by
  rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at run
  obtain ⟨⟨r, checked⟩, mid, step, verdict⟩ := body_bind_ok run
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body]
    at verdict
  cases r with
  | Err _ =>
    obtain ⟨_, absurd⟩ := verdict_failure_returns_error verdict
    cases absurd
  | Ok value =>
    obtain ⟨finish, same⟩ := body_lift_ok verdict
    obtain ⟨valueEq, stateEq⟩ := Prod.mk.inj (Result.ok_injective finish)
    have valueEq := core.result.Result.Ok.inj valueEq
    change checked = en' at stateEq
    subst value
    subst checked
    subst mid
    exact step

private theorem l014_cancel_as_nat_step (own : Option InputId) (x : In Engine.as_nat.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.as_nat.index x) (members Engine.as_nat.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  change (Twin.Body.Kernel.nbe.Engine.as_nat.member (en, v)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.as_nat.member at run
  obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have first := (ih _ _ _ _ _ step)
  have post := first.2 legal ready
  cases r with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    rw [← Result.ok_injective finish]
    exact post
  | Ok _ =>
    obtain ⟨pre, cut⟩ := first.1
    have next := ih _ _ _ _ _ (MBody.evalWith_call_ok run)
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) next.1
      (next.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem l014_cancel_pi_domain_step (own : Option InputId) (x : In Engine.pi_domain.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.pi_domain.index x) (members Engine.pi_domain.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, pi⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  change (Twin.Body.Kernel.nbe.Engine.pi_domain.member (en, pi)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.pi_domain.member at run
  cases pi <;> exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready

private theorem l014_cancel_nat_from_whnf_step (own : Option InputId) (x : In Engine.nat_from_whnf.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.nat_from_whnf.index x) (members Engine.nat_from_whnf.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rcases x with ⟨en, v⟩
  rcases out with ⟨res, en'⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  change (Twin.Body.Kernel.nbe.Engine.nat_from_whnf.member (en, v)).evalWith calls _ q =
    .ok ((res, en'), rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.nat_from_whnf.member at run
  obtain ⟨s, mid, step, run⟩ := bind_call_ok run
  have post := (ih Engine.nat_from_whnf_loop0.index (en, v, 0#u64, alloc.vec.Vec.new nbe.V, en.env, en.context)
    q s mid step).2 legal ready
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  cases s with
  | inr pair =>
    cases Result.ok_injective finish
    exact post
  | inl state =>
    rcases state with ⟨next, cur, count, pending, number⟩
    change CancelMemberPost (cancelExit false next) q rest at post
    cases number with
    | some _ =>
      dsimp only [core.option.Option.is_none] at finish
      cases Result.ok_injective finish
      exact post
    | none =>
      dsimp only [core.option.Option.is_none] at finish
      obtain ⟨final, publish, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      have frame := Rec.nbe.Engine.nat_from_whnf_loop1.rec_mode next.native next.wanted next.aborted
        next.probe pending next _ ⟨rfl, rfl, rfl, rfl⟩ publish
      exact post.afterSuccess rfl frame.2.2.1

private theorem packed_eval_no_poll (view : nbe.View) (e : U32) :
    (Twin.Body.Kernel.nbe.View.impl.packed view e).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem l014_cancel_ty_pi_step (own : Option InputId) (x : In Engine.ty_pi.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.ty_pi.index x) (members Engine.ty_pi.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, ty⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  change (Twin.Body.Kernel.nbe.Engine.ty_pi.member (en, ty)).evalWith calls _ q =
    .ok (out, rest) at run
  unfold Twin.Body.Kernel.nbe.Engine.ty_pi.member at run
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have early : ∃ pre, q = pre ++ mid ∧ AllFalsePolls pre ∧
      (route.elim (fun _ => True) (fun out => out.2.aborted = false)) := by
    cases ty with
    | Value _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
      rw [← Result.ok_injective finish]
      exact ⟨[], same.symm, (fun _ mem => nomatch mem), trivial⟩
    | Term env₁ e =>
      obtain ⟨view, _, step⟩ := bind_lift_ok step
      obtain ⟨packed, _, read, step⟩ := bind_body_ok step
      obtain ⟨pre, cut, noPoll⟩ := (packed_eval_no_poll view e).eval_consumed read
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok step
      refine ⟨pre, same ▸ cut, (allFalsePolls_iff_not_hasTruePoll _).mpr (no_true_poll_of_no_poll noPoll), ?_⟩
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      obtain ⟨isPi, _, finish⟩ := bind_eq_ok finish
      by_cases yes : isPi = true
      · rw [ite_eq_left yes] at finish
        obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
        rw [← Result.ok_injective finish]
        exact ready
      · rw [ite_eq_right yes] at finish
        rw [← Result.ok_injective finish]
        trivial
  obtain ⟨pre, cut, preFalse, routeReady⟩ := early
  have legal₁ := allReplies_suffix (cut ▸ legal)
  refine cancel_compose_after_false cut preFalse (member_prefix consumed _ _ run) ?_
  cases route with
  | inr out' =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    exact .noReads (fun _ => routeReady) same.symm
  | inl ty =>
    obtain ⟨⟨r, en₁⟩, after, call, run⟩ := bind_call_ok run
    have result := ih _ _ _ _ _ call
    have post := result.2 legal₁ ready
    cases r with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst after
      rw [← Result.ok_injective finish]
      exact post
    | Ok _ =>
      obtain ⟨read, readCut⟩ := result.1
      have legal₂ := allReplies_suffix (readCut ▸ legal₁)
      refine cancel_compose_after_false readCut (post.false_of_success readCut rfl)
        (member_prefix consumed _ _ run) ?_
      obtain ⟨⟨r, en₂⟩, normalAt, normalize, run⟩ := bind_call_ok run
      have post := (ih _ _ _ _ _ normalize).2 legal₂ (post.1 rfl)
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst normalAt
      cases r with
      | Err _ =>
        rw [← Result.ok_injective finish]
        exact post
      | Ok _ =>
        obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        obtain ⟨shape, _, finish⟩ := bind_eq_ok finish
        cases shape <;> rw [← Result.ok_injective finish] <;> exact post

private theorem l014_cancel_type_level_step (own : Option InputId) (x : In Engine.type_level.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.type_level.index x) (members Engine.type_level.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.type_level.index = Engine.type_level.member from
    member_eq% Engine.type_level.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.type_level.member at run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases overflow : depth > en.depth_limit
  · replace run := (evalWith_dite_pos overflow).symm.trans run
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
    rw [← Result.ok_injective finish]
    exact .noReads (fun impossible => by cases impossible) same.symm
  · replace run := (evalWith_dite_neg overflow).symm.trans run
    obtain ⟨⟨r, en₁⟩, mid, step, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ step).2 legal ready
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    subst mid
    rw [← Result.ok_injective finish]
    exact post

private theorem export_level_reads_no_poll
    (en : nbe.Engine) (level : U32) :
    (Twin.Body.Kernel.nbe.Engine.export_level en level).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem l014_cancel_conv_lambdas_step (own : Option InputId) (x : In Engine.conv_lambdas.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_lambdas.index x)
      (members Engine.conv_lambdas.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  rcases x with ⟨en, left, right⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv_lambdas.index = Engine.conv_lambdas.member from
    member_eq% Engine.conv_lambdas.index] at run
  unfold Engine.conv_lambdas.member at run
  dsimp only at run
  obtain ⟨⟨res, c, backArg₀, backArg₁, back⟩, mid, call, finish⟩ := MBody.evalWith_bind_ok run
  obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective returned
  exact (ih Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index ((left, right, en, en.d), PUnit.unit) q
    (res, c, backArg₀, backArg₁, back) rest (MBody.evalWith_call_ok call)).2 legal ready

private theorem l014_cancel_conv_lambdas_writeback_step (own : Option InputId) (x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x)
      (members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index = Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member from
    member_eq% Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  rcases x with ⟨⟨left, right, en, depth⟩, ⟨⟩⟩
  unfold Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member at run
  dsimp only at run
  obtain ⟨⟨res, leftOut, rightOut, enOut⟩, mid, call, finish⟩ := MBody.evalWith_bind_ok run
  obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective returned
  exact (ih Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index (left, right, en, depth) q
    (res, leftOut, rightOut, enOut) rest (MBody.evalWith_call_ok call)).2 legal ready

private theorem l014_cancel_conv_pis_step (own : Option InputId) (x : In Engine.conv_pis.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_pis.index x)
      (members Engine.conv_pis.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  rcases x with ⟨en, left, right⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv_pis.index = Engine.conv_pis.member from
    member_eq% Engine.conv_pis.index] at run
  unfold Engine.conv_pis.member at run
  dsimp only at run
  obtain ⟨⟨res, c, backArg₀, backArg₁, back⟩, mid, call, finish⟩ := MBody.evalWith_bind_ok run
  obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective returned
  exact (ih Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index ((left, right, en, en.d), PUnit.unit) q
    (res, c, backArg₀, backArg₁, back) rest (MBody.evalWith_call_ok call)).2 legal ready

private theorem l014_cancel_conv_pis_writeback_step (own : Option InputId) (x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x)
      (members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index = Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member from
    member_eq% Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  rcases x with ⟨⟨left, right, en, depth⟩, ⟨⟩⟩
  unfold Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member at run
  dsimp only at run
  obtain ⟨⟨res, leftOut, rightOut, enOut⟩, mid, call, finish⟩ := MBody.evalWith_bind_ok run
  obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective returned
  exact (ih Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index (left, right, en, depth) q
    (res, leftOut, rightOut, enOut) rest (MBody.evalWith_call_ok call)).2 legal ready

private theorem l014_cancel_apply_many_step (own : Option InputId) (x : In Engine.apply_many.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.apply_many.index x)
      (members Engine.apply_many.index x) := by
  intro calls ih q out rest run
  rw [show members Engine.apply_many.index = Engine.apply_many.member from
    member_eq% Engine.apply_many.index] at run
  rcases x with ⟨en, fn, args⟩
  unfold Engine.apply_many.member at run
  exact ih Engine.apply_many_loop0.index (args, en, fn, 0#usize, en.env, en.context) q out rest
    (MBody.evalWith_call_ok run)

private theorem l014_cancel_eval_under_args_step (own : Option InputId)
    (x : In Engine.eval_under_args.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_under_args.index x)
      (members Engine.eval_under_args.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.eval_under_args.index = Engine.eval_under_args.member from
    member_eq% Engine.eval_under_args.index] at run
  rcases x with ⟨en, env₁, args, body⟩
  unfold Engine.eval_under_args.member at run
  obtain ⟨⟨res, en', env', count⟩, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective returned
  exact (ih Engine.eval_under_args_mut.index (en, env₁, args, Slice.len args, body) q
    (res, en', env', count) rest (MBody.evalWith_call_ok step)).2 legal ready

private theorem l014_cancel_conv_types_step (own : Option InputId) (x : In Engine.conv_types.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_types.index x)
      (members Engine.conv_types.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.conv_types.index = Engine.conv_types.member from
    member_eq% Engine.conv_types.index] at run
  rcases x with ⟨en, left, right⟩
  unfold Engine.conv_types.member at run
  obtain ⟨equal, _, run⟩ := bind_lift_ok run
  by_cases same : equal = true
  · obtain ⟨returned, cursor⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos same).symm.trans run)
    cases Result.ok_injective returned
    exact CancelMemberPost.noReads (fun _ => ready) cursor.symm
  · exact (ih Engine.conv.index (en, left, right) q out rest
      (MBody.evalWith_call_ok ((evalWith_dite_neg same).symm.trans run))).2 legal ready

private theorem eval_let_cancel_control {own : Option InputId} {en en' : nbe.Engine}
    {env₁ : nbe.EnvId} {value body : U32} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (post : L014CancelSpec own Engine.eval_let_loop.index (value, en, env₁, body) q (res, en') rest) :
    L014CancelSpec own Engine.eval_let.index (en, env₁, value, body) q (res, en') rest := by
  refine ⟨post.1, ?_⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  exact post.2 legal ready

private theorem l014_cancel_eval_let_step (own : Option InputId) (x : In Engine.eval_let.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_let.index x)
      (members Engine.eval_let.index x) := by
  intro calls ih q out rest run
  rw [show members Engine.eval_let.index = Engine.eval_let.member from
    member_eq% Engine.eval_let.index] at run
  rcases x with ⟨en, env₁, value, body⟩
  unfold Engine.eval_let.member at run
  rcases out with ⟨res, en'⟩
  exact eval_let_cancel_control (ih Engine.eval_let_loop.index (value, en, env₁, body) q (res, en') rest
    (MBody.evalWith_call_ok run))

private theorem l014_cancel_eval_lam_args_step (own : Option InputId)
    (x : In Engine.eval_lam_args.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_lam_args.index x)
      (members Engine.eval_lam_args.index x) := by
  intro calls ih q out rest run
  rw [show members Engine.eval_lam_args.index = Engine.eval_lam_args.member from
    member_eq% Engine.eval_lam_args.index] at run
  rcases x with ⟨en, env₁, args, index, lamEnv, firstArg, body⟩
  unfold Engine.eval_lam_args.member at run
  obtain ⟨pushed, _, run⟩ := bind_lift_ok run
  exact ih Engine.eval_lam_args_loop0.index
    (args, en, env₁, index, lamEnv, firstArg, body, pushed, 1#usize, nbe.UNUSED, en.env, en.context)
    q out rest (MBody.evalWith_call_ok run)

private theorem l014_cancel_increment_operand_step (own : Option InputId)
    (x : In Engine.increment_operand.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.increment_operand.index x)
      (members Engine.increment_operand.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.increment_operand.index = Engine.increment_operand.member from
    member_eq% Engine.increment_operand.index] at run
  rcases x with ⟨en, root, add, one⟩
  unfold Engine.increment_operand.member at run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  exact (ih Engine.increment_operand_loop.index
    (en, root, add, one, root, alloc.vec.Vec.new _, core.option.Option.is_none cached,
      en.env, en.context) q out rest (MBody.evalWith_call_ok run)).2 legal ready

private theorem l014_cancel_unfold_step (own : Option InputId) (x : In Engine.unfold.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.unfold.index x)
      (members Engine.unfold.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.unfold.index = Engine.unfold.member from
    member_eq% Engine.unfold.index] at run
  rcases x with ⟨en, constant, levels, spine, whnf⟩
  unfold Engine.unfold.member at run
  obtain ⟨⟨res, en'⟩, mid, step, run⟩ := bind_call_ok run
  have first := ih Engine.native_arithmetic.index (en, constant, spine, whnf) q (res, en') mid step
  have post : CancelMemberPost (cancelExit (resultFailed res) en') q mid := first.2 legal ready
  cases res with
  | Err _ =>
    obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective returned
    exact post
  | Ok value =>
    cases value with
    | some _ =>
      obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective returned
      exact post
    | none =>
      obtain ⟨pre, cut⟩ := first.1
      have next := ih Engine.unfold_body.index (en', constant, levels, spine) mid out rest
        (MBody.evalWith_call_ok run)
      exact cancel_compose_after_false cut (post.false_of_success cut rfl) next.1
        (next.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem eval_memo_cancel_post {own : Option InputId}
    {en : nbe.Engine} {env₁ : nbe.EnvId} {e : U32} {packed : scope_backend.PackedNode}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine} {q rest : Cursor pureSignature}
    (post : L014CancelSpec own Engine.eval_memo.index (en, env₁, e, packed) q out rest)
    (legal : AllReplies (LegalReply pureClosures own) q) (ready : en.aborted = false) :
    CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest :=
  post.2 legal ready

private theorem eval_leaf_cancel_post {own : Option InputId}
    {en : nbe.Engine} {env₁ : nbe.EnvId} {e : U32} {packed : scope_backend.PackedNode}
    {out : Out Engine.eval.index} {q rest : Cursor pureSignature}
    (post : L014CancelSpec own Engine.eval_leaf.index (en, env₁, e, packed) q out rest)
    (legal : AllReplies (LegalReply pureClosures own) q) (ready : en.aborted = false) :
    CancelMemberPost (cancelMemberExit Engine.eval.index out) q rest :=
  post.2 legal ready

private theorem l014_cancel_eval_step (own : Option InputId) (x : In Engine.eval.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval.index x)
      (members Engine.eval.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.eval.index = Engine.eval.member from member_eq% Engine.eval.index] at run
  rcases x with ⟨en, env₁, e⟩
  change en.aborted = false at ready
  unfold Engine.eval.member at run
  obtain ⟨view, _, run⟩ := bind_lift_ok run
  obtain ⟨packed, mid, read, run⟩ := bind_body_ok run
  obtain ⟨pre, cut, noPoll⟩ := (packed_eval_no_poll view e).eval_consumed read
  have falseBefore := (allFalsePolls_iff_not_hasTruePoll _).mpr (no_true_poll_of_no_poll noPoll)
  have tailLegal := allReplies_suffix (cut ▸ legal)
  obtain ⟨kind, _, run⟩ := bind_lift_ok run
  cases kind <;> dsimp only at run
  case Bound =>
    obtain ⟨step, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨idx, _, lookup⟩ := bind_eq_ok step
    have control := Rec.nbe.Engine.lookup.rec_mode en.native en.wanted en.aborted en.probe
      en env₁ idx out ⟨rfl, rfl, rfl, rfl⟩ lookup
    have post := CancelMemberPost.noReads (exit := cancelExit (resultFailed out.1) out.2)
      (fun _ => control.2.2.2.1.trans ready) same.symm
    exact cancel_compose_after_false cut falseBefore ⟨[], same.symm⟩ post
  case App | Lam | Pi | Let | Proj =>
    have call := ih Engine.eval_memo.index (en, env₁, e, packed) mid out rest (MBody.evalWith_call_ok run)
    exact cancel_compose_after_false cut falseBefore call.1 (eval_memo_cancel_post call tailLegal ready)
  all_goals
    have call := ih Engine.eval_leaf.index (en, env₁, e, packed) mid out rest (MBody.evalWith_call_ok run)
    exact cancel_compose_after_false cut falseBefore call.1 (eval_leaf_cancel_post call tailLegal ready)

private theorem extra_eval_no_poll (view : nbe.View) (e : U32) :
    (Twin.Body.Kernel.nbe.View.impl.extra view e).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem quiet_read_then_member {exit : CancelMemberExit}
    {α : Type} {body : Body pureSignature α} {out : α} {q mid rest : Cursor pureSignature}
    (quiet : body.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll))
    (read : body.eval body.entry q = .ok (out, mid))
    (suffix : ∃ used, mid = used ++ rest) (post : CancelMemberPost exit mid rest) :
    CancelMemberPost exit q rest := by
  obtain ⟨pre, cut, noPoll⟩ := quiet.eval_consumed read
  exact cancel_compose_after_false cut ((allFalsePolls_iff_not_hasTruePoll _).mpr
    (no_true_poll_of_no_poll noPoll)) suffix post

private theorem eval_under_args_aborted (en : nbe.Engine) (env₁ : nbe.EnvId)
    (args : Slice nbe.V) (body : U32) :
    cancelInputAborted Engine.eval_under_args.index (en, env₁, args, body) = en.aborted := rfl

private theorem eval_under_args_exit (res : core.result.Result nbe.V nbe.Fail) (en : nbe.Engine) :
    cancelMemberExit Engine.eval_under_args.index (res, en) = cancelExit (resultFailed res) en := rfl

private theorem eval_let_loop_exit (res : core.result.Result nbe.V nbe.Fail) (en : nbe.Engine) :
    cancelMemberExit Engine.eval_let_loop.index (res, en) = cancelExit (resultFailed res) en := rfl

private theorem eval_let_loop_under_args_post {own : Option InputId}
    {en : nbe.Engine} {env₁ : nbe.EnvId} {args : Slice nbe.V} {body : U32}
    {out : Out Engine.eval_let_loop.index} {q rest : Cursor pureSignature}
    (post : L014CancelSpec own Engine.eval_under_args.index (en, env₁, args, body) q out rest)
    (legal : AllReplies (LegalReply pureClosures own) q) (ready : en.aborted = false) :
    CancelMemberPost (cancelMemberExit Engine.eval_let_loop.index out) q rest := by
  rcases out with ⟨res, en'⟩
  rw [eval_let_loop_exit]
  have fields := post.2 legal ((eval_under_args_aborted en env₁ args body).trans ready)
  rw [eval_under_args_exit] at fields
  exact fields

private theorem l014_cancel_eval_let_loop_step (own : Option InputId) (x : In Engine.eval_let_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_let_loop.index x)
      (members Engine.eval_let_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.eval_let_loop.index = Engine.eval_let_loop.member from
    member_eq% Engine.eval_let_loop.index] at run
  rcases x with ⟨e, en, env₁, body⟩
  change en.aborted = false at ready
  unfold Engine.eval_let_loop.member at run
  obtain ⟨⟨res, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have post := ih Engine.eval.index (en, env₁, e) q (res, en₁) mid step
  have fields : CancelMemberPost (cancelExit (resultFailed res) en₁) q mid := post.2 legal ready
  cases res with
  | Err err =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    cases Result.ok_injective finish
    exact fields
  | Ok value =>
    obtain ⟨pre, cut⟩ := post.1
    have legal₁ := allReplies_suffix (cut ▸ legal)
    have ready₁ := fields.1 rfl
    refine cancel_compose_after_false cut (fields.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
    obtain ⟨view, _, run⟩ := bind_lift_ok run
    obtain ⟨packed, next, read, run⟩ := bind_body_ok run
    obtain ⟨_, readCut, _⟩ := (packed_eval_no_poll view body).eval_consumed read
    have legal₂ := allReplies_suffix (readCut ▸ legal₁)
    refine quiet_read_then_member (packed_eval_no_poll view body) read (member_prefix consumed _ _ run) ?_
    obtain ⟨kind, _, run⟩ := bind_lift_ok run
    obtain ⟨isLet, _, run⟩ := bind_lift_ok run
    by_cases nested : isLet = true
    · replace run := (evalWith_dite_pos nested).symm.trans run
      obtain ⟨extraView, _, run⟩ := bind_lift_ok run
      obtain ⟨index, _, run⟩ := bind_lift_ok run
      obtain ⟨extra, after, read, run⟩ := bind_body_ok run
      obtain ⟨_, readCut', _⟩ := (extra_eval_no_poll extraView index).eval_consumed read
      have legal₃ := allReplies_suffix (readCut' ▸ legal₂)
      refine quiet_read_then_member (extra_eval_no_poll extraView index) read (member_prefix consumed _ _ run) ?_
      obtain ⟨nextValue, _, run⟩ := bind_lift_ok run
      obtain ⟨nextBody, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨nextEnv, en₂⟩, extend, run⟩ := bind_lift_ok run
      have mode := Rec.nbe.Engine.extend.rec_mode en₁.native en₁.wanted en₁.aborted en₁.probe
        en₁ env₁ value (nextEnv, en₂) ⟨rfl, rfl, rfl, rfl⟩ extend
      exact (ih Engine.eval_let_loop.index (nextValue, en₂, nextEnv, nextBody) after out rest
        (MBody.evalWith_call_ok run)).2 legal₃ (mode.2.2.2.1.trans ready₁)
    · replace run := (evalWith_dite_neg nested).symm.trans run
      obtain ⟨args, _, run⟩ := bind_lift_ok run
      have call := MBody.evalWith_call_ok run
      exact eval_let_loop_under_args_post (ih Engine.eval_under_args.index (en₁, env₁, args, body)
        next out rest call) legal₂ ready₁

private theorem l014_cancel_eval_compound_step (own : Option InputId) (x : In Engine.eval_compound.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_compound.index x)
      (members Engine.eval_compound.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.eval_compound.index = Engine.eval_compound.member from
    member_eq% Engine.eval_compound.index] at run
  rcases x with ⟨en, env₁, packed⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.eval_compound.member at run
  obtain ⟨kind, _, run⟩ := bind_lift_ok run
  cases kind <;> dsimp only at run
  case Bound | Free | «Sort» | Const | Nat | Str =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    change Result.fail Error.panic = Result.ok out at finish
    simp at finish
  case Lam | Pi =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨⟨dom, body⟩, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨value, en₁⟩, push, finish⟩ := bind_eq_ok finish
    have mode := Rec.nbe.Engine.push.rec_mode en.native en.wanted en.aborted en.probe
      en _ (value, en₁) ⟨rfl, rfl, rfl, rfl⟩ push
    cases Result.ok_injective finish
    exact CancelMemberPost.noReads (fun _ => mode.2.2.2.1.trans ready) same.symm
  case App =>
    obtain ⟨⟨fn, arg⟩, _, run⟩ := bind_lift_ok run
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.eval_app.index) (x := (en, env₁, fn, arg)) run
    exact (ih Engine.eval_app.index (en, env₁, fn, arg) q out rest call).2 legal ready
  case Let =>
    obtain ⟨view, _, run⟩ := bind_lift_ok run
    obtain ⟨index, _, run⟩ := bind_lift_ok run
    obtain ⟨extra, mid, read, run⟩ := bind_body_ok run
    obtain ⟨_, cut, _⟩ := (extra_eval_no_poll view index).eval_consumed read
    have legal₁ := allReplies_suffix (cut ▸ legal)
    refine quiet_read_then_member (extra_eval_no_poll view index) read (member_prefix consumed _ _ run) ?_
    obtain ⟨value, _, run⟩ := bind_lift_ok run
    obtain ⟨body, _, run⟩ := bind_lift_ok run
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.eval_let.index)
      (x := (en, env₁, value, body)) run
    exact (ih Engine.eval_let.index (en, env₁, value, body) mid out rest call).2 legal₁ ready
  case Proj =>
    obtain ⟨expr, _, run⟩ := bind_lift_ok run
    obtain ⟨view, _, run⟩ := bind_lift_ok run
    obtain ⟨index, _, run⟩ := bind_lift_ok run
    obtain ⟨extra, mid, read, run⟩ := bind_body_ok run
    obtain ⟨_, cut, _⟩ := (extra_eval_no_poll view index).eval_consumed read
    have legal₁ := allReplies_suffix (cut ▸ legal)
    refine quiet_read_then_member (extra_eval_no_poll view index) read (member_prefix consumed _ _ run) ?_
    obtain ⟨projName, _, run⟩ := bind_lift_ok run
    obtain ⟨field, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨res, en₁⟩, after, call, run⟩ := bind_call_ok run
    have evaluated := ih Engine.eval.index (en, env₁, expr) mid (res, en₁) after call
    have post : CancelMemberPost (cancelExit (resultFailed res) en₁) mid after := evaluated.2 legal₁ ready
    cases res with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst after
      cases Result.ok_injective finish
      exact post
    | Ok val =>
      obtain ⟨pre, cut⟩ := evaluated.1
      have projected := ih Engine.project.index (en₁, val, projName, field) after out rest
        (MBody.evalWith_call_ok (callCore := calls) (j := Engine.project.index)
          (x := (en₁, val, projName, field)) run)
      exact cancel_compose_after_false cut (post.false_of_success cut rfl) projected.1
        (projected.2 (allReplies_suffix (cut ▸ legal₁)) (post.1 rfl))

private theorem l014_cancel_major_premise_step (own : Option InputId) (x : In Engine.major_premise.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.major_premise.index x) (members Engine.major_premise.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, constant, levels, args⟩
  intro legal ready
  change en.aborted = false at ready
  rw [show members Engine.major_premise.index = Engine.major_premise.member from
    member_eq% Engine.major_premise.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.major_premise.member at run
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  obtain ⟨⟨result, en₁⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) en₁) q mid :=
    (ih Engine.const_type.index (en, constant, levels) q (result, en₁) mid step).2 legal ready
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish, same]
    exact post
  | Ok ty =>
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
    refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨iter, _, run⟩ := bind_lift_ok run
    obtain ⟨result, after, call, run⟩ := bind_call_ok run
    have tail : CancelMemberPost
        (result.elim (fun p => cancelExit (resultFailed p.1) p.2) (fun p => cancelExit (resultFailed p.1) p.2))
        mid after := (ih Engine.major_premise_loop.index (args, iter, en₁, constant, levels, ty)
          mid result after call).2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl)
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst after
    cases result <;> cases Result.ok_injective finish <;> exact tail

private theorem cancel_error_sum_tail {α β : Type} {err : nbe.Fail} {en : nbe.Engine}
    {out : α ⊕ (core.result.Result β nbe.Fail × nbe.Engine)} {leftExit : α → CancelMemberExit}
    {q mid rest : Cursor pureSignature}
    (finish : Result.ok (.inr (.Err err, en)) = Result.ok out) (same : rest = mid)
    (post : CancelMemberPost (cancelExit true en) q mid) :
    CancelMemberPost (out.elim leftExit (fun p => cancelExit (resultFailed p.1) p.2)) q rest := by
  subst rest
  cases Result.ok_injective finish
  exact post

private theorem l014_cancel_structure_eta_loop_step (own : Option InputId) (x : In Engine.structure_eta_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.structure_eta_loop.index x) (members Engine.structure_eta_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨range, en, constant, value, args⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost
    (out.elim (fun p => cancelExit false p.1) (fun p => cancelExit (resultFailed p.1) p.2)) q rest
  rw [show members Engine.structure_eta_loop.index = Engine.structure_eta_loop.member from
    member_eq% Engine.structure_eta_loop.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.structure_eta_loop.member at run
  obtain ⟨⟨next, range₁⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    exact .noReads (fun _ => ready) same.symm
  | some _ =>
    obtain ⟨idx, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨result, en₁⟩, mid, step, run⟩ := bind_call_ok run
    have post : CancelMemberPost (cancelExit (resultFailed result) en₁) q mid :=
      (ih Engine.project.index (en, value, constant, idx) q (result, en₁) mid step).2 legal ready
    cases result with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      exact cancel_error_sum_tail finish same post
    | Ok _ =>
      obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
      refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
      obtain ⟨args₁, _, run⟩ := bind_lift_ok run
      have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.structure_eta_loop.index)
        (x := (range₁, en₁, constant, value, args₁)) run
      exact (ih Engine.structure_eta_loop.index (range₁, en₁, constant, value, args₁) mid out rest call).2
        (allReplies_suffix (cut ▸ legal)) (post.1 rfl)

private theorem l014_cancel_apply_spine_step (own : Option InputId) (x : In Engine.apply_spine.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.apply_spine.index x) (members Engine.apply_spine.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.apply_spine.index = Engine.apply_spine.member from
    member_eq% Engine.apply_spine.index] at run
  unfold Engine.apply_spine.member at run
  rcases x with ⟨en, value, spine⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  by_cases empty : spine = 0#u32
  · replace run := (evalWith_dite_pos empty).symm.trans run
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact .noReads (fun _ => ready) same.symm
  · replace run := (evalWith_dite_neg empty).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨args, _, run⟩ := bind_lift_ok run
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.apply_many.index)
      (x := (en, value, args)) run
    exact (ih Engine.apply_many.index (en, value, args) q out rest call).2 legal ready

private theorem infer_after_extend_cancel_step (own : Option InputId) (en : nbe.Engine)
    (env₁ : nbe.EnvId) (arg : nbe.V) (expr : U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => (∃ used, q = used ++ rest) ∧
        (AllReplies (LegalReply pureClosures own) q → en.aborted = false →
          CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest))
      ((MBody.lift (en.extend env₁ arg)).bind fun extended =>
        MBody.call Engine.infer.index (extended.2, true, extended.1, expr)) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun j y start value finish call => (ih j y start value finish call).1) _ _ run, ?_⟩
  intro legal ready
  obtain ⟨⟨env₂, extended⟩, extend, run⟩ := bind_lift_ok run
  have mode := Rec.nbe.Engine.extend.rec_mode en.native en.wanted en.aborted en.probe
    en env₁ arg (env₂, extended) ⟨rfl, rfl, rfl, rfl⟩ extend
  have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.infer.index)
    (x := (extended, true, env₂, expr)) run
  exact (ih Engine.infer.index (extended, true, env₂, expr) q out rest call).2 legal
    (mode.2.2.2.1.trans ready)

private theorem l014_cancel_infer_compound_check_closure_step (own : Option InputId) (x : In Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) (members Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) := by
  rw [show members Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index = Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member from
    member_eq% Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index]
  rcases x with ⟨⟨env₁, expr⟩, en, arg⟩
  exact infer_after_extend_cancel_step own en env₁ arg expr

-- An instantiate error returns immediately. Success consumes only false polls
-- before the continuation receives the instantiated value.
local macro "cancel_after_instantiate " input:ident " via " callee:ident : tactic =>
  `(tactic| (
    intro calls ih q out rest run
    have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro legal ready
    rcases ($input) with ⟨capture, en, value⟩
    change en.aborted = false at ready
    change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
    obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
    have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
      (ih Engine.instantiate.index (en, capture, value) q (result, next) mid step).2 legal ready
    cases result with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid
      cases Result.ok_injective finish
      exact post
    | Ok ty =>
      obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
      have call := MBody.evalWith_call_ok (callCore := calls) (j := $callee)
        (x := (next, ty)) run
      have tail := ih $callee (next, ty) mid out rest call
      exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
        (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))))

private theorem l014_cancel_fields_are_proofs_closure_step (own : Option InputId)
    (x : In Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x)
      (members Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x) := by
  rw [show members Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index =
      Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member from
    member_eq% Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index]
  unfold Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member
  cancel_after_instantiate x via Engine.fields_are_proofs.index

private theorem l014_cancel_type_level_body_step (own : Option InputId)
    (x : In Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x)
      (members Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x) := by
  rw [show members Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index =
      Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member from
    member_eq% Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index]
  unfold Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member
  cancel_after_instantiate x via Engine.type_level.index

private theorem l014_cancel_is_prop_type_body_step (own : Option InputId)
    (x : In Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x)
      (members Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index x) := by
  rw [show members Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index =
      Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member from
    member_eq% Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index]
  unfold Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member
  cancel_after_instantiate x via Engine.is_prop_type.index

private theorem l014_cancel_checked_type_body_step (own : Option InputId)
    (x : In Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x)
      (members Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) := by
  rw [show members Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index =
      Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member from
    member_eq% Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index]
  rcases x with ⟨⟨env₁, expr⟩, en, arg⟩
  exact infer_after_extend_cancel_step own en env₁ arg expr

private theorem l014_cancel_checked_type_sort_domain_closure_step (own : Option InputId) (x : In Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index x) (members Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index = Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member from
    member_eq% Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index] at run
  unfold Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member at run
  rcases x with ⟨capture, en, arg⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  obtain ⟨⟨env₁, extended⟩, extend, run⟩ := bind_lift_ok run
  have mode := Rec.nbe.Engine.extend.rec_mode en.native en.wanted en.aborted en.probe
    en capture.1 arg (env₁, extended) ⟨rfl, rfl, rfl, rfl⟩ extend
  obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
    (ih Engine.infer.index (extended, true, env₁, capture.2) q (result, next) mid step).2
      legal (mode.2.2.2.1.trans ready)
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    cases Result.ok_injective finish
    exact post
  | Ok ty =>
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.source_sort_level.index)
      (x := (next, ty, env₁, capture.2)) run
    have tail := ih Engine.source_sort_level.index (next, ty, env₁, capture.2) mid out rest call
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
      (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem l014_cancel_infer_compound_domain_closure_step (own : Option InputId) (x : In Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) (members Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index x) := by
  rw [show members Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index = Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member from
    member_eq% Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index]
  rcases x with ⟨⟨env₁, expr⟩, en, arg⟩
  exact infer_after_extend_cancel_step own en env₁ arg expr

private theorem l014_cancel_infer_compound_sort_closure_step (own : Option InputId) (x : In Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index x) (members Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index = Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.member from
    member_eq% Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.index] at run
  unfold Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once.member at run
  rcases x with ⟨capture, en, arg⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  obtain ⟨⟨env₁, extended⟩, extend, run⟩ := bind_lift_ok run
  have mode := Rec.nbe.Engine.extend.rec_mode en.native en.wanted en.aborted en.probe
    en capture.1 arg (env₁, extended) ⟨rfl, rfl, rfl, rfl⟩ extend
  obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
    (ih Engine.infer.index (extended, capture.2.1, env₁, capture.2.2) q (result, next) mid step).2
      legal (mode.2.2.2.1.trans ready)
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    cases Result.ok_injective finish
    exact post
  | Ok ty =>
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.source_sort_level.index)
      (x := (next, ty, env₁, capture.2.2)) run
    have tail := ih Engine.source_sort_level.index (next, ty, env₁, capture.2.2) mid out rest call
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
      (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem l014_cancel_telescope_signature_closure_step (own : Option InputId) (x : In Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index x) (members Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index = Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.member from
    member_eq% Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.index] at run
  unfold Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once.member at run
  rcases x with ⟨capture, en, arg⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
    (ih Engine.instantiate.index (en, capture.1, arg) q (result, next) mid step).2 legal ready
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    cases Result.ok_injective finish
    exact post
  | Ok ty =>
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
    obtain ⟨depth, _, run⟩ := bind_lift_ok run
    have call := MBody.evalWith_call_ok (callCore := calls) (j := Engine.telescope_signature.index)
      (x := (next, ty, depth)) run
    have tail := ih Engine.telescope_signature.index (next, ty, depth) mid out rest call
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
      (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

-- Compare the two members through their live engine and result, so the kernel
-- reduces each projection separately instead of comparing two dependent tables.
local macro "forward_cancel " engine:term " via " callee:ident args:term : tactic =>
  `(tactic| (
    intro calls ih q out rest run
    have child := ih $callee $args q out rest (MBody.evalWith_call_ok run)
    refine ⟨child.1, ?_⟩
    intro legal ready
    change ($engine).aborted = false at ready
    change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
    exact child.2 legal ready))

private theorem l014_cancel_scoped_eval_closure_step (own : Option InputId)
    (x : In reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x)
      (members reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x) := by
  rw [show members reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index =
      reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member from
    member_eq% reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.eval_compound.index (x.2, x.1.1, x.1.2)

private theorem l014_cancel_eval_memo_keyed_closure_step (own : Option InputId)
    (x : In Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x)
      (members Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  rw [show members Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index =
      Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member from
    member_eq% Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.eval_compound.index (x.2, x.1.1, x.1.2)

private theorem l014_cancel_eval_memo_keyed_closure_1_step (own : Option InputId)
    (x : In Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x)
      (members Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  rw [show members Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index =
      Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member from
    member_eq% Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.eval_compound.index (x.2, x.1.1, x.1.2)

private theorem l014_cancel_eval_memo_closure_step (own : Option InputId)
    (x : In Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x)
      (members Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  rw [show members Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index =
      Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member from
    member_eq% Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.eval_compound.index (x.2, x.1.1, x.1.2)

private theorem l014_cancel_eval_memo_closure_1_step (own : Option InputId)
    (x : In Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x)
      (members Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  rw [show members Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index =
      Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member from
    member_eq% Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.eval_compound.index (x.2, x.1.1, x.1.2)

private theorem l014_cancel_value_type_closure_step (own : Option InputId)
    (x : In Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x)
      (members Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index x) := by
  rw [show members Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index =
      Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member from
    member_eq% Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.spine_type.index (x.2, x.1.1, x.1.2, false)

private theorem l014_cancel_infer_closure_step (own : Option InputId)
    (x : In Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x)
      (members Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index x) := by
  rw [show members Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index =
      Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.member from
    member_eq% Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.infer_compound.index (x.2, true, x.1.1, x.1.2.1, x.1.2.2)

private theorem l014_cancel_infer_closure_1_step (own : Option InputId)
    (x : In Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x)
      (members Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x) := by
  rw [show members Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index =
      Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member from
    member_eq% Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.infer_compound.index (x.2, x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2)

private theorem l014_cancel_infer_closure_2_step (own : Option InputId)
    (x : In Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x)
      (members Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index x) := by
  rw [show members Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index =
      Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.member from
    member_eq% Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index]
  forward_cancel x.2 via Engine.infer_compound.index (x.2, x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2)

private theorem l014_cancel_conv_closure_step (own : Option InputId)
    (x : In Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index x)
      (members Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index x) := by
  rw [show members Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index =
      Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.member from
    member_eq% Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once.index]
  forward_cancel x.2 via Engine.conv_step.index (x.2, x.1.1, x.1.2.1, x.1.2.2)

private theorem l014_cancel_whnf_walk_inner_step (own : Option InputId) (x : In Engine.whnf_walk_inner.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.whnf_walk_inner.index x)
      (members Engine.whnf_walk_inner.index x) := by
  intro calls ih q out rest run
  rw [show members Engine.whnf_walk_inner.index = Engine.whnf_walk_inner.member from
    member_eq% Engine.whnf_walk_inner.index] at run
  unfold Engine.whnf_walk_inner.member at run
  exact ih Engine.whnf_walk_inner_loop0.index _ q out rest (MBody.evalWith_call_ok run)

private theorem l014_cancel_whnf_walk_step (own : Option InputId) (x : In Engine.whnf_walk.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.whnf_walk.index x)
      (members Engine.whnf_walk.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.whnf_walk.index = Engine.whnf_walk.member from
    member_eq% Engine.whnf_walk.index] at run
  rcases x with ⟨en, v, scanning⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.whnf_walk.member at run
  obtain ⟨track, _, run⟩ := bind_lift_ok run
  obtain ⟨trail, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨res, next, owned, saved⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed res) next) q mid :=
    (ih _ _ _ _ _ step).2 legal ready
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  cases owned with
  | true =>
    obtain ⟨slice, _, finish⟩ := bind_eq_ok finish
    cases res with
    | Err _ =>
      unfold nbe.region.Engine.exit_whnf_region at finish
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      rw [← Result.ok_injective finish]
      exact post
    | Ok val =>
      have frame := Rec.nbe.region.Engine.exit_whnf_region.rec_mode next.native next.wanted next.aborted
        next.probe next (.Ok val) slice out ⟨rfl, rfl, rfl, rfl⟩ finish
      exact post.afterSuccess rfl frame.2.2.2.1
  | false =>
    cases res with
    | Err _ =>
      rw [← Result.ok_injective finish]
      exact post
    | Ok val =>
      split at finish
      · rw [← Result.ok_injective finish]
        exact post
      obtain ⟨iter, _, finish⟩ := bind_eq_ok finish
      obtain ⟨stamped, update, finish⟩ := bind_eq_ok finish
      have mode := Rec.nbe.Engine.whnf_walk_loop0.rec_mode next.native next.wanted next.aborted
        next.probe iter next val stamped ⟨rfl, rfl, rfl, rfl⟩ update
      split at finish
      · obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        split at finish
        · obtain ⟨_, _, finish⟩ := bind_eq_ok finish
          obtain ⟨it, _, finish⟩ := bind_eq_ok finish
          obtain ⟨final, record, finish⟩ := bind_eq_ok finish
          rw [← Result.ok_injective finish]
          have frame := Rec.nbe.Engine.whnf_walk_loop1.rec_mode stamped.native stamped.wanted
            stamped.aborted stamped.probe it stamped final ⟨rfl, rfl, rfl, rfl⟩ record
          exact post.afterSuccess rfl (frame.2.2.1.trans mode.2.2.1)
        · rw [← Result.ok_injective finish]
          exact post.afterSuccess rfl mode.2.2.1
      · rw [← Result.ok_injective finish]
        exact post.afterSuccess rfl mode.2.2.1

-- Both fixed-size argument buffers evaluate a suffix right-to-left. Only
-- a successful evaluation can continue to the next slot.
local macro "cancel_eval_array " input:ident " via " callee:ident : tactic =>
  `(tactic| (
    rcases ($input) with ⟨en, env₁, args, head, i, buf, k⟩
    intro calls ih q out rest run
    refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
    intro legal ready
    change en.aborted = false at ready
    change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
    by_cases more : i > 0#usize
    · replace run := (evalWith_dite_pos more).symm.trans run
      obtain ⟨j, _, run⟩ := bind_lift_ok run
      obtain ⟨expr, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨res, next⟩, mid, step, run⟩ := bind_call_ok run
      have first := ih Engine.eval.index (en, env₁, expr) q (res, next) mid step
      have post : CancelMemberPost (cancelExit (resultFailed res) next) q mid := first.2 legal ready
      cases res with
      | Err _ =>
        obtain ⟨finish, cursor⟩ := MBody.evalWith_lift_ok run
        subst mid
        cases Result.ok_injective finish
        exact post
      | Ok val =>
        obtain ⟨_, cut⟩ := first.1
        obtain ⟨buf', _, run⟩ := bind_lift_ok run
        obtain ⟨k', _, run⟩ := bind_lift_ok run
        have tail := ih $callee (next, env₁, args, head, j, buf', k')
          mid out rest (MBody.evalWith_call_ok run)
        exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
          (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
    · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)
      obtain ⟨slice, _, finish⟩ := bind_eq_ok finish
      obtain ⟨⟨v, next⟩, applyHead, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      have mode := Rec.nbe.Engine.neutral_apply_head.rec_mode en.native en.wanted en.aborted en.probe
        en head slice (v, next) ⟨rfl, rfl, rfl, rfl⟩ applyHead
      exact CancelMemberPost.noReads (fun _ => mode.2.2.2.1.trans ready) same.symm))

private theorem l014_cancel_eval_app_loop0_step (own : Option InputId) (x : In Engine.eval_app_loop0.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app_loop0.index x)
      (members Engine.eval_app_loop0.index x) := by
  rw [show members Engine.eval_app_loop0.index = Engine.eval_app_loop0.member from
    member_eq% Engine.eval_app_loop0.index]
  unfold Engine.eval_app_loop0.member
  cancel_eval_array x via Engine.eval_app_loop0.index

private theorem l014_cancel_eval_app_loop1_step (own : Option InputId) (x : In Engine.eval_app_loop1.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app_loop1.index x)
      (members Engine.eval_app_loop1.index x) := by
  rw [show members Engine.eval_app_loop1.index = Engine.eval_app_loop1.member from
    member_eq% Engine.eval_app_loop1.index]
  unfold Engine.eval_app_loop1.member
  cancel_eval_array x via Engine.eval_app_loop1.index

private theorem l014_cancel_eval_app_loop2_step (own : Option InputId) (x : In Engine.eval_app_loop2.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app_loop2.index x)
      (members Engine.eval_app_loop2.index x) := by
  rw [show members Engine.eval_app_loop2.index = Engine.eval_app_loop2.member from
    member_eq% Engine.eval_app_loop2.index]
  unfold Engine.eval_app_loop2.member
  rcases x with ⟨en, env₁, args, head, i, buf⟩
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  by_cases more : i > 0#usize
  · replace run := (evalWith_dite_pos more).symm.trans run
    obtain ⟨j, _, run⟩ := bind_lift_ok run
    obtain ⟨expr, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨res, next⟩, mid, step, run⟩ := bind_call_ok run
    have first := ih Engine.eval.index (en, env₁, expr) q (res, next) mid step
    have post : CancelMemberPost (cancelExit (resultFailed res) next) q mid := first.2 legal ready
    cases res with
    | Err _ =>
      obtain ⟨finish, cursor⟩ := MBody.evalWith_lift_ok run
      subst mid
      cases Result.ok_injective finish
      exact post
    | Ok val =>
      obtain ⟨_, cut⟩ := first.1
      obtain ⟨buf', _, run⟩ := bind_lift_ok run
      have tail := ih Engine.eval_app_loop2.index (next, env₁, args, head, j, buf')
        mid out rest (MBody.evalWith_call_ok run)
      exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
        (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
  · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)
    obtain ⟨⟨v, next⟩, applyHead, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    have mode := Rec.nbe.Engine.neutral_apply_head.rec_mode en.native en.wanted en.aborted en.probe
      en head buf.deref (v, next) ⟨rfl, rfl, rfl, rfl⟩ applyHead
    exact CancelMemberPost.noReads (fun _ => mode.2.2.2.1.trans ready) same.symm

private theorem l014_cancel_checked_type_sort_body_step (own : Option InputId)
    (x : In Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x)
      (members Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index = Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member from
    member_eq% Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index] at run
  rcases x with ⟨capture, en, value⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member at run
  obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
    (ih Engine.instantiate.index (en, capture, value) q (result, next) mid step).2 legal ready
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    cases Result.ok_injective finish
    exact post
  | Ok ty =>
    obtain ⟨pre, cut⟩ := consumed _ _ _ _ _ step
    refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
    obtain ⟨⟨result₂, next₂⟩, mid₂, step₂, run⟩ := bind_call_ok run
    have post₂ : CancelMemberPost (cancelExit (resultFailed result₂) next₂) mid mid₂ :=
      (ih Engine.checked_type.index (next, ty) mid (result₂, next₂) mid₂ step₂).2
        (allReplies_suffix (cut ▸ legal)) (post.1 rfl)
    cases result₂ with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid₂
      cases Result.ok_injective finish
      exact post₂
    | Ok lvl =>
      obtain ⟨pre₂, cut₂⟩ := consumed _ _ _ _ _ step₂
      have tail := ih Engine.value_sort_level.index (next₂, lvl, ty) mid₂ out rest
        (MBody.evalWith_call_ok run)
      exact cancel_compose_after_false cut₂ (post₂.false_of_success cut₂ rfl) tail.1
        (tail.2 (allReplies_suffix (cut₂ ▸ allReplies_suffix (cut ▸ legal))) (post₂.1 rfl))

private theorem l014_cancel_head_type_step (own : Option InputId)
    (x : In Engine.head_type.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.head_type.index x)
      (members Engine.head_type.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.head_type.index = Engine.head_type.member from
    member_eq% Engine.head_type.index] at run
  rcases x with ⟨en, head⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.head_type.member at run
  cases head with
  | Var _ _ | Let _ _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact .noReads (fun _ => ready) same.symm
  | Local _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨i, _, finish⟩ := bind_eq_ok finish
    obtain ⟨li, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact .noReads (fun _ => ready) same.symm
  | Stuck f =>
    exact (ih Engine.value_type.index (en, f) q out rest (MBody.evalWith_call_ok run)).2 legal ready
  | Proj family field value =>
    obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
    have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
      (ih Engine.value_type.index (en, value) q (result, next) mid step).2 legal ready
    cases result with
    | Err _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid
      cases Result.ok_injective finish
      exact post
    | Ok ty =>
      obtain ⟨pre, cut⟩ := consumed _ _ _ _ _ step
      have tail := ih Engine.projection_type.index (next, value, ty, family, field, false) mid out rest
        (MBody.evalWith_call_ok run)
      exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
        (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
  | Const constant levels _ =>
    exact (ih Engine.const_type.index (en, constant, levels) q out rest (MBody.evalWith_call_ok run)).2 legal ready

private theorem l014_cancel_unfold_body_step (own : Option InputId)
    (x : In Engine.unfold_body.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.unfold_body.index x)
      (members Engine.unfold_body.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.unfold_body.index = Engine.unfold_body.member from
    member_eq% Engine.unfold_body.index] at run
  rcases x with ⟨en, constant, levels, spine⟩
  rcases out with ⟨res, en'⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed res) en') q rest
  unfold Engine.unfold_body.member at run
  obtain ⟨⟨result, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed result) next) q mid :=
    (ih Engine.definition.index (en, constant, levels) q (result, next) mid step).2 legal ready
  cases result with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    subst mid
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact post
  | Ok value =>
    cases value with
    | none =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact post
    | some val =>
      obtain ⟨pre, cut⟩ := consumed _ _ _ _ _ step
      refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
      obtain ⟨⟨result₂, next₂⟩, mid₂, step₂, run⟩ := bind_call_ok run
      have post₂ : CancelMemberPost (cancelExit (resultFailed result₂) next₂) mid mid₂ :=
        (ih Engine.apply_spine.index (next, val, spine) mid (result₂, next₂) mid₂ step₂).2
          (allReplies_suffix (cut ▸ legal)) (post.1 rfl)
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      subst mid₂
      simp only [Aeneas.Std.uncurry_apply_pair] at finish
      obtain ⟨mapped, mapRun, finish⟩ := bind_eq_ok finish
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      unfold core.result.Result.map at mapRun
      cases result₂ with
      | Err e =>
        cases Result.ok_injective mapRun
        exact post₂
      | Ok v =>
        obtain ⟨_, _, mapRun⟩ := bind_eq_ok mapRun
        cases Result.ok_injective mapRun
        exact post₂

-- Name the continuation after the view, packed read and kind lookup so each
-- syntax branch can be checked separately against the generated body.
open Lean Meta Elab Term in
local elab "infer_kind_body" : term => do
  let some e := (← getConstInfo ``Engine.infer.member).value? | throwError "missing infer body"
  let rec tail (e : Expr) (n : Nat) : MetaM Expr := do
    if !e.isLambda then throwError "expected infer continuation"
    let n + 1 := n | return e
    let body := e.bindingBody!.consumeMData
    unless body.isAppOf ``MBody.bind do throwError "expected infer bind, got {body.getAppFn}"
    return e.updateLambdaE! e.bindingDomain! (← tail body.appArg! n)
  tail e 3

private noncomputable def inferKind :
    In Engine.infer.index → nbe.View → scope_backend.PackedNode → scope_backend.PackedKind →
      MBody pureSignature _ In Out (Out Engine.infer.index) := infer_kind_body

private theorem infer_free_cancel (own : Option InputId) (x : In Engine.infer.index)
    (view : nbe.View) (packed : scope_backend.PackedNode) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.index x)
      (inferKind x view packed .Free) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rcases x with ⟨en, ck, env₁, e⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold inferKind at run
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have call := ih Engine.local.index (en, idx) q (r, next) mid step
  have post : CancelMemberPost (cancelExit (resultFailed r) next) q mid := call.2 legal ready
  cases r with
  | Err _ =>
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact post
  | Ok val =>
    obtain ⟨pre, cut⟩ := call.1
    have tail := ih Engine.value_type.index (next, val) mid out rest (MBody.evalWith_call_ok run)
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
      (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem infer_bound_cancel (own : Option InputId) (x : In Engine.infer.index)
    (view : nbe.View) (packed : scope_backend.PackedNode) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.index x)
      (inferKind x view packed .Bound) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rcases x with ⟨en, ck, env₁, e⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold inferKind at run
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next⟩, lookup, run⟩ := bind_lift_ok run
  have mode := Rec.nbe.Engine.lookup.rec_mode en.native en.wanted en.aborted en.probe
    en env₁ idx (r, next) ⟨rfl, rfl, rfl, rfl⟩ lookup
  have live : next.aborted = false := mode.2.2.2.1.trans ready
  cases r with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact .noReads (fun _ => live) same.symm
  | Ok val =>
    cases ck with
    | false =>
      exact (ih Engine.value_type.index (next, val) q out rest (MBody.evalWith_call_ok run)).2 legal live
    | true =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨value, _, run⟩ := bind_lift_ok run
      have checked := ih Engine.checked_type.index (next, val) q out rest
      cases value with
      | Neutral hd spine =>
        by_cases empty : spine = 0#u32
        · subst spine
          cases hd with
          | Var _ _ | Let _ _ =>
            obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
            cases Result.ok_injective finish
            exact .noReads (fun _ => live) same.symm
          | _ => exact (checked (MBody.evalWith_call_ok run)).2 legal live
        · have nz : spine.bv ≠ 0#32 := fun h => empty (congrArg UScalar.mk h)
          dsimp only at run
          replace run := (evalWith_dite_neg nz).symm.trans run
          exact (checked (MBody.evalWith_call_ok run)).2 legal live
      | _ => exact (checked (MBody.evalWith_call_ok run)).2 legal live

private abbrev InferAnswer := core.result.Result nbe.V nbe.Fail × nbe.Engine
private abbrev InferBody := MBody pureSignature _ In Out InferAnswer

-- The three inference closures share the depth check and restore depth
-- without changing the result, failure, budget or cancellation flag.
private noncomputable def inferGuard (en : nbe.Engine) (child : nbe.Engine → InferBody) : InferBody :=
  (MBody.lift (lift (en.depth.wrapping_add 1#u32))).bind fun depth =>
    if _ : depth > en.depth_limit then
      MBody.lift do
        let d ← lift (depth.wrapping_sub 1#u32)
        let (f, self) ← nbe.Engine.fail_depth_limit { en with depth := d }
        Result.ok (core.result.Result.Err f, self)
    else
      (child { en with depth := depth }).bind fun a =>
        MBody.lift (let (r, self) := a
          do
            let d ← lift (self.depth.wrapping_sub 1#u32)
            Result.ok (r, { self with depth := d }))

private theorem infer_guard_cancel {en : nbe.Engine} {child : nbe.Engine → InferBody}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {q rest : Cursor pureSignature}
    {out : InferAnswer}
    (post : ∀ next : nbe.Engine, next.aborted = false →
      ∀ (result : InferAnswer) stop, (child next).evalWith calls (child next).entry q = .ok (result, stop) →
        CancelMemberPost (cancelExit (resultFailed result.1) result.2) q stop)
    (ready : en.aborted = false)
    (run : (inferGuard en child).evalWith calls (inferGuard en child).entry q = .ok (out, rest)) :
    CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest := by
  unfold inferGuard at run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases limit : depth > en.depth_limit
  · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos limit).symm.trans run)
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact .noReads (fun impossible => by cases impossible) same.symm
  · obtain ⟨⟨res, next⟩, mid, step, run⟩ := MBody.evalWith_bind_ok ((evalWith_dite_neg limit).symm.trans run)
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact post { en with depth := depth } ready (res, next) rest step

private noncomputable def inferLocal (en : nbe.Engine) (env₁ : nbe.EnvId)
    (e : U32) (packed : scope_backend.PackedNode) (free checked : Bool) (bound : U16) :
    MBody pureSignature _ In Out ((nbe.Engine × Bool) ⊕ InferAnswer) :=
  if _ : (!free) = true then MBody.lift (.ok (.inl (en, decide (bound = 0#u16))))
  else if _ : checked = true then
    if _ : bound = 0#u16 then
      (MBody.lift en.view).bind fun view =>
      (MBody.lift (view.root_of env₁)).bind fun root =>
      (MBody.lift (table.pack root e)).bind fun key =>
      (MBody.lift (table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
        en.local_infer key)).bind fun hit =>
      Option.casesOn hit
        ((inferGuard en fun next =>
            MBody.call Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
              ((root, e, packed), next)).bind fun a =>
          MBody.lift (let (r, next) := a
            match r with
            | core.result.Result.Ok val => do
              let inside ← nbe.region.Engine.in_region next
              if inside then Result.ok (.inr (r, next))
              else
                let t ← table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
                  next.local_infer key val
                Result.ok (.inr (r, { next with local_infer := t }))
            | core.result.Result.Err _ => Result.ok (.inr (r, next))))
        (fun val => MBody.lift (.ok (.inr (.Ok val, en))))
    else MBody.lift (.ok (.inl (en, decide (bound = 0#u16))))
  else MBody.lift (.ok (.inl (en, decide (bound = 0#u16))))

private theorem infer_local_cancel {own : Option InputId}
    {en : nbe.Engine} {env₁ : nbe.EnvId} {e : U32} {packed : scope_backend.PackedNode}
    {free checked : Bool} {bound : U16}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {q rest : Cursor pureSignature}
    {out : (nbe.Engine × Bool) ⊕ InferAnswer}
    (ih : ∀ i y, CoreSpec (L014CancelSpec own i y) (calls i y))
    (legal : AllReplies (LegalReply pureClosures own) q) (ready : en.aborted = false)
    (run : (inferLocal en env₁ e packed free checked bound).evalWith calls
      (inferLocal en env₁ e packed free checked bound).entry q = .ok (out, rest)) :
    (out = .inl (en, decide (bound = 0#u16)) ∧ rest = q) ∨ ∃ r next, out = .inr (r, next) ∧
      CancelMemberPost (cancelExit (resultFailed r) next) q rest := by
  unfold inferLocal at run
  by_cases closed : (!free) = true
  · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos closed).symm.trans run)
    exact .inl ⟨(Result.ok_injective finish).symm, same⟩
  replace run := (evalWith_dite_neg closed).symm.trans run
  by_cases check : checked = true
  · replace run := (evalWith_dite_pos check).symm.trans run
    by_cases small : bound = 0#u16
    · replace run := (evalWith_dite_pos small).symm.trans run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨root, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨hit, _, run⟩ := bind_lift_ok run
      cases hit with
      | some val =>
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact .inr ⟨_, _, rfl, .noReads (fun _ => ready) same.symm⟩
      | none =>
        obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
        have post := infer_guard_cancel (fun engine live result stop step =>
          (ih Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
            ((root, e, packed), engine) q result stop (MBody.evalWith_call_ok step)).2 legal live)
          ready guarded
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
        cases r with
        | Err _ =>
          cases Result.ok_injective finish
          exact .inr ⟨_, _, rfl, post⟩
        | Ok _ =>
          obtain ⟨_, _, finish⟩ := bind_eq_ok finish
          split at finish
          · cases Result.ok_injective finish
            exact .inr ⟨_, _, rfl, post⟩
          obtain ⟨_, _, finish⟩ := bind_eq_ok finish
          cases Result.ok_injective finish
          exact .inr ⟨_, _, rfl, post⟩
    · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg small).symm.trans run)
      exact .inl ⟨(Result.ok_injective finish).symm, same⟩
  · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)
    exact .inl ⟨(Result.ok_injective finish).symm, same⟩

-- Apply the recorded-mode solver to a pure continuation of a Twin read.
open Lean Meta Elab Tactic in
local elab "cancel_mode " h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  unless target.isAppOf ``Rec.RecModeFrame.holds do throwError "expected a recorded-mode frame"
  let #[_, _, nv, wn, ab, pr, _] := target.getAppArgs | throwError "unexpected frame"
  Rec.solveRec 250 nv wn ab pr none (← getFVarId h) g
  replaceMainGoal []

private theorem exact_vars_abort_frame {en next : nbe.Engine} {e : U32}
    {q rest : Cursor pureSignature}
    (run : (Engine.exact_vars en e).eval (Engine.exact_vars en e).entry q = .ok (next, rest)) :
    next.aborted = en.aborted := by
  rw [Engine.exact_vars.eq_body] at run
  obtain ⟨hit, _, run⟩ := body_bind_lift_ok run
  cases hit with
  | true =>
    obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_pos (rfl : true = true)).symm.trans run)
    cases Result.ok_injective finish
    rfl
  | false =>
    replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    cases Result.ok_injective (body_lift_ok run).1
    rfl

private theorem sparse_key_abort_frame {en next : nbe.Engine} {e : U32}
    {env₁ : nbe.EnvId} {r : core.result.Result nbe.EnvId nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Engine.sparse_key en env₁ e).eval (Engine.sparse_key en env₁ e).entry q =
      .ok ((r, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.sparse_key.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨hit, _, run⟩ := body_bind_lift_ok run
  cases hit with
  | some _ =>
    cases Result.ok_injective (body_lift_ok run).1
    rfl
  | none =>
    obtain ⟨fresh, _, step, run⟩ := body_bind_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨finish, _⟩ := body_lift_ok run
    have mode : Rec.RecModeFrame.holds fresh.native fresh.wanted fresh.aborted fresh.probe (r, next) := by
      cancel_mode finish
    exact mode.2.2.2.1.trans (exact_vars_abort_frame step)

private theorem fast_key_slow_abort_frame {en next : nbe.Engine} {e : U32}
    {env₁ : nbe.EnvId} {r : core.result.Result nbe.EnvId nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Engine.fast_key_env_slow en env₁ e).eval (Engine.fast_key_env_slow en env₁ e).entry q =
      .ok ((r, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.fast_key_env_slow.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨mask, _, _, run⟩ := body_bind_ok run
  by_cases masked : (mask != scope_backend.ALL_VARIABLES) = true
  · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_pos masked).symm.trans run)
    exact (Rec.nbe.Engine.masked_key.rec_mode en.native en.wanted en.aborted en.probe
      en env₁ mask (r, next) ⟨rfl, rfl, rfl, rfl⟩ finish).2.2.2.1
  replace run := (body_dite_neg masked).symm.trans run
  obtain ⟨loose, _, _, run⟩ := body_bind_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨node, _, run⟩ := body_bind_lift_ok run
  obtain ⟨len, _, run⟩ := body_bind_lift_ok run
  by_cases over : loose > len
  · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_pos over).symm.trans run)
    have mode : Rec.RecModeFrame.holds en.native en.wanted en.aborted en.probe (r, next) := by
      cancel_mode finish
    exact mode.2.2.2.1
  replace run := (body_dite_neg over).symm.trans run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨complete, _, run⟩ := body_bind_lift_ok run
  by_cases full : complete = true
  · replace run := (body_dite_pos full).symm.trans run
    by_cases small : node.len ≤ 128#u32
    · replace run := (body_dite_pos small).symm.trans run
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨isBinder, _, run⟩ := body_bind_lift_ok run
      by_cases binder : isBinder = true
      · exact sparse_key_abort_frame ((body_dite_pos binder).symm.trans run)
      · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_neg binder).symm.trans run)
        cases Result.ok_injective finish
        rfl
    · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_neg small).symm.trans run)
      cases Result.ok_injective finish
      rfl
  · exact sparse_key_abort_frame ((body_dite_neg full).symm.trans run)

private theorem fast_key_abort_frame {en next : nbe.Engine} {e : U32}
    {env₁ : nbe.EnvId} {m : scope_backend.PackedMeta}
    {r : core.result.Result nbe.EnvId nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Engine.fast_key_env_inline en env₁ e m).eval (Engine.fast_key_env_inline en env₁ e m).entry q =
      .ok ((r, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.fast_key_env_inline.eq_body] at run
  obtain ⟨bound, _, run⟩ := body_bind_lift_ok run
  by_cases small : bound = 0#u16
  · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_pos small).symm.trans run)
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    rfl
  replace run := (body_dite_neg small).symm.trans run
  obtain ⟨mask, _, run⟩ := body_bind_lift_ok run
  cases mask with
  | none => exact fast_key_slow_abort_frame run
  | some _ =>
    obtain ⟨finish, _⟩ := body_lift_ok run
    obtain ⟨key, _, finish⟩ := bind_eq_ok finish
    exact (Rec.nbe.Engine.masked_key.rec_mode en.native en.wanted en.aborted en.probe
      en env₁ key (r, next) ⟨rfl, rfl, rfl, rfl⟩ finish).2.2.2.1

private theorem fast_key_no_poll (en : nbe.Engine) (env₁ : nbe.EnvId) (e : U32)
    (m : scope_backend.PackedMeta) :
    (Engine.fast_key_env_inline en env₁ e m).ReadsWithin (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem heartbeat_cancel_post {en next : nbe.Engine} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit nbe.Fail} (ready : en.aborted = false)
    (run : (Engine.heartbeat en).eval (Engine.heartbeat en).entry q = .ok ((r, next), rest)) :
    CancelMemberPost (cancelExit (resultFailed r) next) q rest := by
  obtain ⟨flag, tok, ticket, cursor, aborted, stopped⟩ := heartbeat_consumed_poll run
  refine ⟨fun _ => aborted.trans ready, ?_⟩
  intro used cut polled
  have single : used = [⟨.cancelPoll, en.budget.cancel, (flag, tok), ticket⟩] :=
    List.append_cancel_right (cut.symm.trans cursor)
  subst used
  obtain ⟨_, _, _, mem⟩ := polled
  have eq := List.mem_singleton.mp mem
  have h : flag = true := by cases eq; rfl
  subst flag
  obtain ⟨rfl, reached, plain⟩ := stopped rfl
  exact ⟨⟨⟨[], _, _, _, [], rfl, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩,
    rfl, aborted.trans ready, reached, plain⟩

private theorem infer_compound_cancel (own : Option InputId) (x : In Engine.infer.index)
    (view : nbe.View) (packed : scope_backend.PackedNode) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.index x)
      (inferKind x view packed .App) := by
  intro calls ih q out rest run
  have consumed := fun i y q w mid call => (ih i y q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rcases x with ⟨en, ck, env₁, e⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold inferKind at run
  obtain ⟨m, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨beat, live⟩, mid, step, run⟩ := bind_body_ok run
  have post := heartbeat_cancel_post ready step
  cases beat with
  | Err _ =>
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact post
  | Ok _ =>
    obtain ⟨pre, cut⟩ := body_prefix _ _ step
    refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
    have legal' := allReplies_suffix (cut ▸ legal)
    have ready' : live.aborted = false := post.1 rfl
    obtain ⟨free, _, run⟩ := bind_lift_ok run
    obtain ⟨bound, _, run⟩ := bind_lift_ok run
    obtain ⟨s, after, cache, branch⟩ := MBody.evalWith_bind_ok run
    rcases infer_local_cancel (env₁ := env₁) (e := e) (packed := packed) (free := free)
        (checked := ck) (bound := bound) ih legal' ready' cache with ⟨rfl, same⟩ | ⟨r, next, rfl, cached⟩
    · subst after
      obtain ⟨scope, _, run⟩ := bind_lift_ok branch
      by_cases closed : (!free) = true
      · replace run := (evalWith_dite_pos closed).symm.trans run
        obtain ⟨⟨key, keyed⟩, fork, keyRun, run⟩ := bind_body_ok run
        refine quiet_read_then_member (fast_key_no_poll _ _ _ _) keyRun (member_prefix consumed _ _ run) ?_
        have keyedReady := (fast_key_abort_frame keyRun).trans ready'
        obtain ⟨_, keyCut⟩ := body_prefix _ _ keyRun
        have keyLegal := allReplies_suffix (keyCut ▸ legal')
        cases key with
        | Err _ =>
          obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
          cases Result.ok_injective finish
          exact .noReads (fun _ => keyedReady) same.symm
        | Ok keyEnv =>
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨hit, _, run⟩ := bind_lift_ok run
          obtain ⟨route, routed, run⟩ := bind_lift_ok run
          cases route with
          | inl _ =>
            obtain ⟨⟨r, next⟩, cursor, guarded, run⟩ := MBody.evalWith_bind_ok run
            have child := infer_guard_cancel (en := keyed) (child := fun engine =>
                MBody.call Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
                  ((ck, keyEnv, e, packed), engine))
              (fun engine live result stop childRun =>
                (ih Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
                  ((ck, keyEnv, e, packed), engine) fork result stop (MBody.evalWith_call_ok childRun)).2 keyLegal live)
              keyedReady guarded
            obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
            cases r with
            | Err _ =>
              cases Result.ok_injective finish
              exact child
            | Ok _ =>
              obtain ⟨_, _, finish⟩ := bind_eq_ok finish
              obtain ⟨_, write, finish⟩ := bind_eq_ok finish
              cases Result.ok_injective finish
              have frame := Rec.nbe.region.Engine.insert_infer.rec_mode next.native next.wanted
                next.aborted next.probe next _ _ _ ⟨rfl, rfl, rfl, rfl⟩ write
              exact CancelMemberPost.afterSuccess child rfl frame.2.2.1
          | inr val =>
            obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
            cases Result.ok_injective finish
            cases hit with
            | none => cases Result.ok_injective routed
            | some p =>
              rcases p with ⟨ty, saved⟩
              dsimp only at routed
              split at routed
              · change (if saved = scope then Result.ok (Sum.inr (.Ok ty, keyed))
                  else Result.ok (Sum.inl ())) = Result.ok (Sum.inr (out : InferAnswer)) at routed
                split at routed
                · cases Result.ok_injective routed
                  exact .noReads (fun _ => keyedReady) same.symm
                · cases Result.ok_injective routed
              · cases Result.ok_injective routed
                exact .noReads (fun _ => keyedReady) same.symm
      · replace run := (evalWith_dite_neg closed).symm.trans run
        exact infer_guard_cancel (en := live) (child := fun engine =>
            MBody.call Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
              ((ck, env₁, e, packed), engine))
          (fun engine live result stop childRun =>
            (ih Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
              ((ck, env₁, e, packed), engine) mid result stop (MBody.evalWith_call_ok childRun)).2 legal' live)
          ready' run
    · obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok branch
      cases Result.ok_injective finish
      exact cached

private theorem decl_success_frame {en next : nbe.Engine} {n : U32}
    {d : env.Decl} {q rest : Cursor pureSignature}
    (run : (Engine.decl en n).eval (Engine.decl en n).entry q = .ok ((.Ok d, next), rest)) :
    next = en := by
  rw [Engine.decl.eq_body] at run
  obtain ⟨hit, _, _, run⟩ := body_bind_ok run
  cases hit with
  | none =>
    obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
    cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | some _ => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm

private theorem known_success_frame {en next : nbe.Engine} {slot : Option U32} {what : Str}
    {n : U32} {q rest : Cursor pureSignature}
    (run : (Engine.impl.known en slot what).eval (Engine.impl.known en slot what).entry q =
      .ok ((.Ok n, next), rest)) :
    next = en := by
  rw [Engine.impl.known.eq_body] at run
  obtain ⟨route, _, start, run⟩ := body_bind_ok run
  cases route with
  | inl _ =>
    obtain ⟨⟨r, found⟩, _, decl, run⟩ := body_bind_ok run
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | Ok _ =>
      exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm.trans (decl_success_frame decl)
  | inr stopped =>
    cases Result.ok_injective (body_lift_ok run).1
    cases slot with
    | some _ => cases Result.ok_injective (body_lift_ok start).1
    | none =>
      obtain ⟨r, _, _, start⟩ := body_bind_ok start
      obtain ⟨finish, _⟩ := body_lift_ok start
      cases r with
      | Ok _ => cases Result.ok_injective finish
      | Err _ =>
        obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish

private theorem constant_abort_frame {en next : nbe.Engine} {n : U32} {levels : nbe.List}
    {value : nbe.V} {q rest : Cursor pureSignature}
    (run : (Engine.constant en n levels).eval (Engine.constant en n levels).entry q =
      .ok ((value, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.constant.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨hit, _, run⟩ := body_bind_lift_ok run
  cases hit with
  | some _ =>
    cases Result.ok_injective (body_lift_ok run).1
    exact rfl
  | none =>
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨finish, _⟩ := body_lift_ok run
    have mode : Rec.RecModeFrame.holds en.native en.wanted en.aborted en.probe
        (value, next) := by cancel_mode finish
    exact mode.2.2.2.1

private theorem named_abort_frame {en next : nbe.Engine} {n : U32} {levels : Slice U32}
    {value : nbe.V} {q rest : Cursor pureSignature}
    (run : (Engine.named en n levels).eval (Engine.named en n levels).entry q =
      .ok ((value, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.named.eq_body] at run
  obtain ⟨⟨ids, listed⟩, step, run⟩ := body_bind_lift_ok run
  have kept := Rec.nbe.Engine.list.rec_mode en.native en.wanted en.aborted en.probe
    en levels (ids, listed) ⟨rfl, rfl, rfl, rfl⟩ step
  exact (constant_abort_frame run).trans kept.2.2.2.1

private theorem CancelMemberPost.quiet {α : Type} {body : Body pureSignature α}
    {out : α} {q rest : Cursor pureSignature} {exit : CancelMemberExit}
    (quiet : body.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll))
    (run : body.eval body.entry q = .ok (out, rest))
    (ready : exit.refused = false → exit.aborted = false) :
    CancelMemberPost exit q rest := by
  obtain ⟨pre, cut, noPoll⟩ := quiet.eval_consumed run
  refine ⟨ready, ?_⟩
  intro used same polled
  have eq := List.append_cancel_right (same.symm.trans cut)
  exact (no_true_poll_of_no_poll noPoll (eq ▸ polled)).elim

private theorem infer_nat_cancel (own : Option InputId) (x : In Engine.infer.index)
    (view : nbe.View) (packed : scope_backend.PackedNode) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.index x)
      (inferKind x view packed .Nat) := by
  intro calls ih q out rest run
  have consumed := fun i y q w mid call => (ih i y q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro _ ready
  rcases x with ⟨en, ck, env₁, e⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold inferKind at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, lit, litRun, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ litRun (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨size, _, run⟩ := bind_lift_ok run
  by_cases big : size > (en, ck, env₁, e).1.config.nat_max_size
  · replace run := (evalWith_dite_pos big).symm.trans run
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact .noReads (fun impossible => by cases impossible) same.symm
  replace run := (evalWith_dite_neg big).symm.trans run
  obtain ⟨⟨r, found⟩, mid, step, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ step (member_prefix consumed _ _ run) ?_
  · reads_within
  cases r with
  | Err _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact .noReads (fun impossible => by cases impossible) same.symm
  | Ok _ =>
    have same := known_success_frame step
    subst found
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, _⟩, last, named, run⟩ := bind_body_ok run
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    refine .quiet ?_ named (fun _ => (named_abort_frame named).trans ready)
    reads_within

private theorem string_expansion_abort_frame {en first : nbe.Engine} {supported : Bool}
    {q rest : Cursor pureSignature}
    (step : (Engine.impl.string_expansion_supported en).eval
      (Engine.impl.string_expansion_supported en).entry q = .ok ((supported, first), rest)) :
    first.aborted = en.aborted := by
  rw [Engine.impl.string_expansion_supported.eq_body] at step
  cases h : en.string_expansion_supported with
  | none =>
    rw [h] at step
    obtain ⟨_, _, _, step⟩ := body_bind_ok step
    cases Result.ok_injective (body_lift_ok step).1
    rfl
  | some _ =>
    rw [h] at step
    cases Result.ok_injective (body_lift_ok step).1
    rfl

private theorem string_ready {en next : nbe.Engine} {v : nbe.V} {q rest : Cursor pureSignature}
    (run : (Engine.string_type en).eval (Engine.string_type en).entry q = .ok ((.Ok v, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.string_type.eq_body] at run
  obtain ⟨⟨supported, first⟩, _, step, run⟩ := body_bind_ok run
  have same := string_expansion_abort_frame step
  by_cases allowed : supported = true
  · replace run := (body_dite_pos allowed).symm.trans run
    obtain ⟨⟨r, found⟩, _, known, run⟩ := body_bind_ok run
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | Ok _ =>
      have eq := known_success_frame known
      subst found
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨⟨_, _⟩, _, named, run⟩ := body_bind_ok run
      cases Result.ok_injective (body_lift_ok run).1
      exact (named_abort_frame named).trans same
  · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_neg allowed).symm.trans run)
    obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
    cases (Prod.mk.inj (Result.ok_injective finish)).1

private theorem infer_str_cancel (own : Option InputId) (x : In Engine.infer.index)
    (view : nbe.View) (packed : scope_backend.PackedNode) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.index x)
      (inferKind x view packed .Str) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro _ ready
  rcases x with ⟨en, ck, env₁, e⟩
  rcases out with ⟨r, next⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed r) next) q rest
  unfold inferKind at run
  have step := MBody.evalWith_ofBody_ok (b := Engine.string_type en) run
  refine .quiet ?_ step ?_
  · reads_within
  intro okFlag
  cases r with
  | Err _ => cases okFlag
  | Ok _ => exact (string_ready step).trans ready

private theorem import_level_abort_frame {en next : nbe.Engine} {lv res : U32}
    {q rest : Cursor pureSignature}
    (run : (Engine.import_level en lv).eval (Engine.import_level en lv).entry q =
      .ok ((res, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.import_level.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × U32) _ (out : U32 × nbe.Engine) _ =>
      out.2.aborted = p.1.aborted) _ ?_ () (en, lv) q (res, next) rest run
  intro _ ⟨self, l⟩ calls ih start out stop step
  dsimp only at step ⊢
  obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨hit, _, step⟩ := bind_lift_ok step
  cases hit with
  | some _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok step).1
    rfl
  | none =>
    obtain ⟨_, _, step⟩ := bind_lift_ok step
    obtain ⟨u, mid, _, step⟩ := bind_body_ok step
    obtain ⟨⟨fresh, node⟩, after, kids, step⟩ := MBody.evalWith_bind_ok step
    have same : fresh.aborted = self.aborted := by
      cases u with
      | Zero | Param _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok kids).1
        rfl
      | Succ a =>
        obtain ⟨⟨v, e⟩, cursor, call, kids⟩ := bind_call_ok kids
        have kept := ih () (self, a) mid (v, e) cursor call
        cases Result.ok_injective (MBody.evalWith_lift_ok kids).1
        exact kept
      | Max a b | IMax a b =>
        obtain ⟨⟨v, e⟩, cursor, left, kids⟩ := bind_call_ok kids
        obtain ⟨⟨w, e'⟩, last, right, kids⟩ := bind_call_ok kids
        have kept := (ih () (e, b) cursor (w, e') last right).trans (ih () (self, a) mid (v, e) cursor left)
        cases Result.ok_injective (MBody.evalWith_lift_ok kids).1
        exact kept
    obtain ⟨⟨_, _⟩, _, _, step⟩ := bind_body_ok step
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok step
    have mode : Rec.RecModeFrame.holds fresh.native fresh.wanted fresh.aborted fresh.probe out := by
      cancel_mode finish
    exact mode.2.2.2.1.trans same

private theorem subst_level_abort_frame {en next : nbe.Engine} {lv res : U32} {env₁ : nbe.EnvId}
    {q rest : Cursor pureSignature}
    (run : (Engine.subst_level en env₁ lv).eval (Engine.subst_level en env₁ lv).entry q =
      .ok ((res, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.subst_level.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨node, _, run⟩ := body_bind_lift_ok run
  by_cases empty : node.subst = nbe.NONE
  · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_pos empty).symm.trans run)
    cases Result.ok_injective finish
    rfl
  replace run := (body_dite_neg empty).symm.trans run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨hit, _, run⟩ := body_bind_lift_ok run
  cases hit with
  | some _ =>
    cases Result.ok_injective (body_lift_ok run).1
    rfl
  | none =>
    iterate 3 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨levels, _, run⟩ := body_bind_lift_ok run
    obtain ⟨params, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
    obtain ⟨finish, _⟩ := body_lift_ok run
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    split at finish
    · cases Result.ok_injective finish
      rfl
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    rfl

private theorem infer_sort_cancel (own : Option InputId) (x : In Engine.infer.index)
    (view : nbe.View) (packed : scope_backend.PackedNode) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.index x)
      (inferKind x view packed .Sort) := by
  intro calls ih q out rest run
  have consumed := fun i y q w mid call => (ih i y q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro _ ready
  rcases x with ⟨en, ck, env₁, e⟩
  rcases out with ⟨r, next⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed r) next) q rest
  unfold inferKind at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨_, imported⟩, _, imp, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ imp (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨⟨_, sub⟩, _, substRun, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ substRun (member_prefix consumed _ _ run) ?_
  · reads_within
  have live := (subst_level_abort_frame substRun).trans ((import_level_abort_frame imp).trans ready)
  by_cases check : ck = true
  case' pos =>
    replace run := (evalWith_dite_pos check).symm.trans run
    obtain ⟨allowed, _, allow, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ allow (member_prefix consumed _ _ run) ?_
    · reads_within
    by_cases valid : allowed = true
    case' pos => replace run := (evalWith_dite_pos valid).symm.trans run
    case neg =>
      replace run := (evalWith_dite_neg valid).symm.trans run
      obtain ⟨_, _, err, run⟩ := bind_body_ok run
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
      obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      refine .quiet ?_ err (fun impossible => by cases impossible)
      reads_within
  case' neg => replace run := (evalWith_dite_neg check).symm.trans run
  all_goals
    obtain ⟨⟨_, _⟩, _, succ, run⟩ := bind_body_ok run
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    have mode : Rec.RecModeFrame.holds sub.native sub.wanted sub.aborted sub.probe (r, next) := by
      cancel_mode finish
    refine .quiet ?_ succ (fun _ => mode.2.2.2.1.trans live)
    reads_within

private abbrev InferLevels := smallvec.SmallVec (Std.Array U32 4#usize) U32

private theorem const_levels_loop_abort_frame {en next : nbe.Engine} {lv res : InferLevels}
    {iter : core.slice.iter.Iter U32} {q rest : Cursor pureSignature}
    (run : (Engine.const_levels_loop iter en lv).eval (Engine.const_levels_loop iter en lv).entry q =
      .ok ((next, res), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.const_levels_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.slice.iter.Iter U32 × nbe.Engine × InferLevels) _
      (out : nbe.Engine × InferLevels) _ => out.1.aborted = p.2.1.aborted)
    _ ?_ () (iter, en, lv) q (next, res) rest run
  intro _ ⟨it, self, levels⟩ calls ih start out stop step
  obtain ⟨⟨item, it'⟩, _, step⟩ := bind_lift_ok step
  cases item with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok step).1
    rfl
  | some _ =>
    obtain ⟨⟨_, fresh⟩, mid, imp, step⟩ := bind_body_ok step
    obtain ⟨more, _, step⟩ := bind_lift_ok step
    exact (ih () (it', fresh, more) mid out stop (MBody.evalWith_call_ok step)).trans
      (import_level_abort_frame imp)

private theorem subst_list_loop_abort_frame {en next : nbe.Engine} {lv res : InferLevels}
    {iter : core.ops.range.Range Usize} {env₁ list : U32} {q rest : Cursor pureSignature}
    (run : (Engine.subst_list_loop iter en env₁ list lv).eval
      (Engine.subst_list_loop iter en env₁ list lv).entry q = .ok ((next, res), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.subst_list_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.ops.range.Range Usize × nbe.Engine × U32 × U32 × InferLevels) _
      (out : nbe.Engine × InferLevels) _ => out.1.aborted = p.2.1.aborted)
    _ ?_ () (iter, en, env₁, list, lv) q (next, res) rest run
  intro _ ⟨it, self, env₂, ids, levels⟩ calls ih start out stop step
  obtain ⟨⟨item, it'⟩, _, step⟩ := bind_lift_ok step
  cases item with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok step).1
    rfl
  | some _ =>
    iterate 3 obtain ⟨_, _, step⟩ := bind_lift_ok step
    obtain ⟨⟨_, fresh⟩, mid, sub, step⟩ := bind_body_ok step
    obtain ⟨more, _, step⟩ := bind_lift_ok step
    exact (ih () (it', fresh, env₂, ids, more) mid out stop (MBody.evalWith_call_ok step)).trans
      (subst_level_abort_frame sub)

private theorem const_levels_abort_frame {en next : nbe.Engine} {e : U32} {res : nbe.List}
    {q rest : Cursor pureSignature}
    (run : (Engine.const_levels en e).eval (Engine.const_levels en e).entry q =
      .ok ((res, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.const_levels.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨hit, _, run⟩ := body_bind_lift_ok run
  cases hit with
  | some _ =>
    cases Result.ok_injective (body_lift_ok run).1
    rfl
  | none =>
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨empty, _, run⟩ := body_bind_lift_ok run
    by_cases nil : empty = true
    · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_pos nil).symm.trans run)
      cases Result.ok_injective finish
      rfl
    replace run := (body_dite_neg nil).symm.trans run
    iterate 3 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨fresh, _⟩, _, loop, run⟩ := body_bind_ok run
    obtain ⟨finish, _⟩ := body_lift_ok run
    have mode : Rec.RecModeFrame.holds fresh.native fresh.wanted fresh.aborted fresh.probe
        (res, next) := by cancel_mode finish
    exact mode.2.2.2.1.trans (const_levels_loop_abort_frame loop)

private theorem subst_list_abort_frame {en next : nbe.Engine} {env₁ : nbe.EnvId} {ls res : nbe.List}
    {q rest : Cursor pureSignature}
    (run : (Engine.subst_list en env₁ ls).eval (Engine.subst_list en env₁ ls).entry q =
      .ok ((res, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.subst_list.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨node, _, run⟩ := body_bind_lift_ok run
  by_cases empty : node.subst = nbe.NONE
  · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_pos empty).symm.trans run)
    cases Result.ok_injective finish
    rfl
  replace run := (body_dite_neg empty).symm.trans run
  by_cases nil : ls = 0#u32
  · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_pos nil).symm.trans run)
    cases Result.ok_injective finish
    rfl
  replace run := (body_dite_neg nil).symm.trans run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨hit, _, run⟩ := body_bind_lift_ok run
  cases hit with
  | some _ =>
    cases Result.ok_injective (body_lift_ok run).1
    rfl
  | none =>
    iterate 3 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨fresh, _⟩, _, loop, run⟩ := body_bind_ok run
    obtain ⟨finish, _⟩ := body_lift_ok run
    have mode : Rec.RecModeFrame.holds fresh.native fresh.wanted fresh.aborted fresh.probe
        (res, next) := by cancel_mode finish
    exact mode.2.2.2.1.trans (subst_list_loop_abort_frame loop)

-- Both the unsafe and partial checks can leave the validation sequence
-- early only with an error.
local macro "exclude_decl_error " flag:term ", " unsafeFlag:term ", " branch:ident ", " done:ident :
    tactic => `(tactic| (
  cases Result.ok_injective (body_lift_ok $done).1
  by_cases flagged : $flag = true
  · replace $branch := (body_dite_pos flagged).symm.trans $branch
    by_cases permitted : $unsafeFlag = true
    · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_pos permitted).symm.trans $branch)
      cases Result.ok_injective finish
    · replace $branch := (body_dite_neg permitted).symm.trans $branch
      obtain ⟨_, _, step⟩ := body_bind_lift_ok $branch
      obtain ⟨_, _, _, step⟩ := body_bind_ok step
      obtain ⟨finish, _⟩ := body_lift_ok step
      iterate 4 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
  · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_neg flagged).symm.trans $branch)
    cases Result.ok_injective finish))

private theorem check_constant_success_frame {en next : nbe.Engine} {n : U32} {levels : nbe.List}
    {q rest : Cursor pureSignature}
    (run : (Engine.check_constant en n levels).eval (Engine.check_constant en n levels).entry q =
      .ok ((.Ok (), next), rest)) :
    next = en := by
  rw [Engine.check_constant.eq_body] at run
  obtain ⟨⟨status, first⟩, _, decl, run⟩ := body_bind_ok run
  cases status with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok d =>
    have same := decl_success_frame decl
    subst first
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨args, _, run⟩ := body_bind_lift_ok run
    by_cases mismatch : (d.params.len != args.len) = true
    · replace run := (body_dite_pos mismatch).symm.trans run
      iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      obtain ⟨finish, _⟩ := body_lift_ok run
      obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
      cases (Prod.mk.inj (Result.ok_injective finish)).1
    replace run := (body_dite_neg mismatch).symm.trans run
    obtain ⟨route, _, safety, run⟩ := body_bind_ok run
    cases route with
    | inr _ => exclude_decl_error d.unsafe_, en.unsafe_, safety, run
    | inl _ =>
      obtain ⟨route, _, partialCheck, run⟩ := body_bind_ok run
      cases route with
      | inr _ => exclude_decl_error d.partial, en.unsafe_, partialCheck, run
      | inl _ =>
        iterate 3 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨⟨bad, _⟩, _, _, run⟩ := body_bind_ok run
        by_cases invalid : bad = true
        · replace run := (body_dite_pos invalid).symm.trans run
          iterate 3 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
          obtain ⟨_, _, _, run⟩ := body_bind_ok run
          obtain ⟨_, _, run⟩ := body_bind_lift_ok run
          obtain ⟨_, _, _, run⟩ := body_bind_ok run
          obtain ⟨finish, _⟩ := body_lift_ok run
          obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
          cases (Prod.mk.inj (Result.ok_injective finish)).1
        · obtain ⟨finish, _⟩ := body_lift_ok ((body_dite_neg invalid).symm.trans run)
          exact (Prod.mk.inj (Result.ok_injective finish)).2.symm

private theorem const_levels_quiet (en : nbe.Engine) (e : U32) :
    (Engine.const_levels en e).ReadsWithin (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem subst_list_quiet (en : nbe.Engine) (env₁ : nbe.EnvId) (ls : nbe.List) :
    (Engine.subst_list en env₁ ls).ReadsWithin (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem check_constant_quiet (en : nbe.Engine) (n : U32) (ls : nbe.List) :
    (Engine.check_constant en n ls).ReadsWithin (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem infer_const_cancel (own : Option InputId) (x : In Engine.infer.index)
    (view : nbe.View) (packed : scope_backend.PackedNode) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.index x)
      (inferKind x view packed .Const) := by
  intro calls ih q out rest run
  have consumed := fun i y q w mid call => (ih i y q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rcases x with ⟨en, ck, env₁, e⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold inferKind at run
  obtain ⟨n, _, run⟩ := bind_lift_ok run
  obtain ⟨mono, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨store, env₂, _⟩, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit with
  | some entry =>
    by_cases check : ck = true
    · replace run := (evalWith_dite_pos check).symm.trans run
      by_cases stale : (entry.2.2 != en.scope) = true
      · replace run := (evalWith_dite_pos stale).symm.trans run
        obtain ⟨⟨r, checked⟩, _, validate, run⟩ := bind_body_ok run
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
        refine .quiet (check_constant_quiet _ _ _) validate ?_
        cases r with
        | Err _ =>
          cases Result.ok_injective finish
          intro impossible
          cases impossible
        | Ok u =>
          cases u
          have same := check_constant_success_frame validate
          obtain ⟨_, _, finish⟩ := bind_eq_ok finish
          split at finish <;> [skip; obtain ⟨_, _, finish⟩ := bind_eq_ok finish] <;>
            cases Result.ok_injective finish <;>
            exact fun _ => (congrArg nbe.Engine.aborted same).trans ready
      · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg stale).symm.trans run)
        cases Result.ok_injective finish
        exact .noReads (fun _ => ready) same.symm
    · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)
      cases Result.ok_injective finish
      exact .noReads (fun _ => ready) same.symm
  | none =>
    obtain ⟨⟨fresh, ls⟩, mid, levels, run⟩ := MBody.evalWith_bind_ok run
    have load : fresh.aborted = false ∧ ∃ pre, q = pre ++ mid ∧ AllFalsePolls pre := by
      by_cases empty : mono = true
      · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos empty).symm.trans levels)
        cases Result.ok_injective finish
        exact ⟨ready, [], same.symm, fun _ h => nomatch h⟩
      replace levels := (evalWith_dite_neg empty).symm.trans levels
      obtain ⟨⟨_, _⟩, _, imp, levels⟩ := bind_body_ok levels
      obtain ⟨⟨_, _⟩, _, sub, levels⟩ := bind_body_ok levels
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok levels
      cases Result.ok_injective finish
      obtain ⟨left, cut, quiet⟩ := (const_levels_quiet _ _).eval_consumed imp
      obtain ⟨right, cut', quiet'⟩ := (subst_list_quiet _ _ _).eval_consumed sub
      exact ⟨(subst_list_abort_frame sub).trans ((const_levels_abort_frame imp).trans ready),
        left ++ right, by rw [cut, cut', List.append_assoc], allFalsePolls_append.mpr
          ⟨(allFalsePolls_iff_not_hasTruePoll _).mpr (no_true_poll_of_no_poll quiet),
           (allFalsePolls_iff_not_hasTruePoll _).mpr (no_true_poll_of_no_poll quiet')⟩⟩
    obtain ⟨live, pre, cut, quiet⟩ := load
    refine cancel_compose_after_false cut quiet (member_prefix consumed _ _ run) ?_
    have legal' := allReplies_suffix (cut ▸ legal)
    obtain ⟨route, after, checkRun, run⟩ := MBody.evalWith_bind_ok run
    have checked : ∃ used, mid = used ++ after ∧ AllFalsePolls used ∧
        (route = .inl fresh ∨ ∃ f next, route = .inr (.Err f, next)) := by
      by_cases check : ck = true
      · replace checkRun := (evalWith_dite_pos check).symm.trans checkRun
        obtain ⟨⟨r, engine⟩, _, validate, checkRun⟩ := bind_body_ok checkRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok checkRun
        obtain ⟨used, eq, quiet⟩ := (check_constant_quiet _ _ _).eval_consumed validate
        refine ⟨used, eq, (allFalsePolls_iff_not_hasTruePoll _).mpr (no_true_poll_of_no_poll quiet), ?_⟩
        cases r with
        | Err _ =>
          cases Result.ok_injective finish
          exact .inr ⟨_, _, rfl⟩
        | Ok u =>
          cases u
          cases Result.ok_injective finish
          exact .inl (congrArg Sum.inl (check_constant_success_frame validate))
      · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans checkRun)
        exact ⟨[], same.symm, (fun _ h => nomatch h), .inl (Result.ok_injective finish).symm⟩
    obtain ⟨used, eq, noPoll, routes⟩ := checked
    refine cancel_compose_after_false eq noPoll (member_prefix consumed _ _ run) ?_
    rcases routes with rfl | ⟨f, stopped, rfl⟩
    · obtain ⟨⟨r, next⟩, last, step, run⟩ := bind_call_ok run
      have post : CancelMemberPost (cancelExit (resultFailed r) next) after last :=
        (ih Engine.const_type.index (fresh, n, ls) after (r, next) last step).2
          (allReplies_suffix (eq ▸ legal')) live
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
      cases r with
      | Err _ =>
        cases Result.ok_injective finish
        exact post
      | Ok _ =>
        iterate 3 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        split at finish
        · split at finish <;> iterate 2 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
          all_goals
            split at finish <;> [skip; obtain ⟨_, _, finish⟩ := bind_eq_ok finish] <;>
              cases Result.ok_injective finish <;> exact post
        · cases Result.ok_injective finish
          exact post
    · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact .noReads (fun impossible => by cases impossible) same.symm

private theorem infer_kind_cancel (own : Option InputId) (x : In Engine.infer.index)
    (view : nbe.View) (packed : scope_backend.PackedNode) (kind : scope_backend.PackedKind) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.index x)
      (inferKind x view packed kind) := by
  cases kind with
  | Bound => exact infer_bound_cancel own x view packed
  | Free => exact infer_free_cancel own x view packed
  | «Sort» => exact infer_sort_cancel own x view packed
  | Const => exact infer_const_cancel own x view packed
  | Nat => exact infer_nat_cancel own x view packed
  | Str => exact infer_str_cancel own x view packed
  | App | Lam | Pi | Let | Proj => exact infer_compound_cancel own x view packed

private theorem l014_cancel_infer_step (own : Option InputId) (x : In Engine.infer.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer.index x)
      (members Engine.infer.index x) := by
  intro calls ih q out rest run
  rw [show members Engine.infer.index = Engine.infer.member from member_eq% Engine.infer.index] at run
  unfold Engine.infer.member at run
  obtain ⟨view, _, run⟩ := bind_lift_ok run
  obtain ⟨packed, mid, read, run⟩ := bind_body_ok run
  obtain ⟨kind, _, run⟩ := bind_lift_ok run
  have tail := infer_kind_cancel own x view packed kind calls ih mid out rest run
  obtain ⟨pre, cut⟩ := body_prefix _ _ read
  obtain ⟨suffix, same⟩ := tail.1
  refine ⟨⟨pre ++ suffix, by rw [cut, same, List.append_assoc]⟩, ?_⟩
  intro legal ready
  exact quiet_read_then_member (packed_eval_no_poll _ _) read tail.1
    (tail.2 (allReplies_suffix (cut ▸ legal)) ready)

private theorem mask_eval_no_poll (view : nbe.View) (e : U32) :
    (Twin.Body.Kernel.nbe.View.mask view e).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem l014_cancel_infer_loop_step (own : Option InputId) (x : In Engine.infer_compound_loop0.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound_loop0.index x)
      (members Engine.infer_compound_loop0.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.infer_compound_loop0.index = Engine.infer_compound_loop0.member from
    member_eq% Engine.infer_compound_loop0.index] at run
  rcases x with ⟨en, ck, env₁, e, p, f, a, head, hp, args, current, len, i, env₂, ctx⟩
  change en.aborted = false at ready
  unfold Engine.infer_compound_loop0.member at run
  obtain ⟨s, last, branch, tail⟩ := MBody.evalWith_bind_ok run
  have stop : s = .inl () → q = last → CancelMemberPost
      (cancelMemberExit Engine.infer_compound_loop0.index out) q rest := by
    rintro rfl rfl
    obtain ⟨_, _, tail⟩ := bind_lift_ok tail
    obtain ⟨empty, _, tail⟩ := bind_lift_ok tail
    cases empty with
    | true =>
      obtain ⟨⟨r, next⟩, mid, step, tail⟩ := bind_call_ok tail
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok tail
      cases Result.ok_injective finish
      have h : CancelMemberPost (cancelExit (resultFailed r) next) q rest :=
        (ih Engine.infer.index (en, false, current, head) q (r, next) rest step).2 legal ready
      exact h
    | false =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok tail
      cases Result.ok_injective finish
      exact .noReads (fun _ => ready) same.symm
  by_cases positive : len > 0#usize
  case neg =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg positive).symm.trans branch)
    exact stop (Result.ok_injective finish).symm same.symm
  replace branch := (evalWith_dite_pos positive).symm.trans branch
  obtain ⟨_, _, branch⟩ := bind_lift_ok branch
  obtain ⟨different, _, branch⟩ := bind_lift_ok branch
  cases different with
  | true =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok branch
    exact stop (Result.ok_injective finish).symm same.symm
  | false =>
    obtain ⟨⟨dom, body⟩, _, branch⟩ := bind_lift_ok branch
    obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨arg, _, branch⟩ := bind_lift_ok branch
    obtain ⟨⟨r, next⟩, mid, step, branch⟩ := bind_call_ok branch
    have post : CancelMemberPost (cancelExit (resultFailed r) next) q mid :=
      (ih Engine.eval.index (en, current, dom) q (r, next) mid step).2 legal ready
    obtain ⟨s₁, after, inner, wrap⟩ := MBody.evalWith_bind_ok branch
    cases r with
    | Err _ =>
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inner
      cases Result.ok_injective finish
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok wrap
      cases Result.ok_injective finish
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok tail
      cases Result.ok_injective finish
      exact post
    | Ok _ =>
      obtain ⟨pre, cut⟩ := consumed _ _ _ _ _ step
      obtain ⟨vw, _, inner⟩ := bind_lift_ok inner
      obtain ⟨mask, fork, read, inner⟩ := bind_body_ok inner
      obtain ⟨maskPre, maskCut, _⟩ := (mask_eval_no_poll vw body).eval_consumed read
      obtain ⟨bit, _, inner⟩ := bind_lift_ok inner
      obtain ⟨s₂, here, choose, inner⟩ := MBody.evalWith_bind_ok inner
      have legal' := allReplies_suffix (maskCut ▸ allReplies_suffix (cut ▸ legal))
      have argPost : CancelMemberPost (Sum.elim (fun pair => cancelExit false pair.1)
          (fun pair => cancelExit (resultFailed pair.1) pair.2) s₂) fork here := by
        by_cases needed : (bit != 0#u64) = true
        · obtain ⟨⟨r₂, next₂⟩, cursor, call, finish⟩ := bind_call_ok
            ((evalWith_dite_pos needed).symm.trans choose)
          obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
          have h : CancelMemberPost (cancelExit (resultFailed r₂) next₂) fork here :=
            (ih Engine.eval.index (next, env₁, arg) fork (r₂, next₂) here call).2 legal' (post.1 rfl)
          cases r₂ <;> cases Result.ok_injective done <;> exact h
        · obtain ⟨done, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg needed).symm.trans choose)
          cases Result.ok_injective done
          exact .noReads (fun _ => post.1 rfl) same.symm
      obtain ⟨u, hu⟩ := member_prefix consumed _ _ inner
      obtain ⟨v, hv⟩ := member_prefix consumed _ _ wrap
      obtain ⟨w, hw⟩ := member_prefix consumed _ _ tail
      have suffix : ∃ used, here = used ++ rest :=
        ⟨u ++ v ++ w, by rw [hu, hv, hw, List.append_assoc, List.append_assoc]⟩
      obtain ⟨used, eq⟩ := member_prefix consumed _ _ choose
      have fromFork : ∃ used, fork = used ++ rest := by
        obtain ⟨z, hz⟩ := suffix
        exact ⟨used ++ z, by rw [eq, hz, List.append_assoc]⟩
      have fromMid : ∃ used, mid = used ++ rest := by
        obtain ⟨z, hz⟩ := fromFork
        exact ⟨maskPre ++ z, by rw [maskCut, hz, List.append_assoc]⟩
      refine cancel_compose_after_false cut (post.false_of_success cut rfl) fromMid
        (quiet_read_then_member (mask_eval_no_poll vw body) read fromFork ?_)
      rcases s₂ with ⟨live, av⟩ | ⟨err, stopped⟩
      · refine cancel_compose_after_false eq (argPost.false_of_success eq rfl) suffix ?_
        obtain ⟨⟨env₃, extended⟩, ext, inner⟩ := bind_lift_ok inner
        have mode := Rec.nbe.Engine.extend.rec_mode live.native live.wanted live.aborted live.probe
          live current av (env₃, extended) ⟨rfl, rfl, rfl, rfl⟩ ext
        obtain ⟨view, _, inner⟩ := bind_lift_ok inner
        obtain ⟨packed, cursor, packedRun, inner⟩ := bind_body_ok inner
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inner
        obtain ⟨len', _, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok wrap
        cases Result.ok_injective finish
        obtain ⟨_, pc, _⟩ := (packed_eval_no_poll view body).eval_consumed packedRun
        have recCall := ih Engine.infer_compound_loop0.index
          (extended, ck, env₁, e, p, f, a, body, packed, args, env₃, len', i, env₂, ctx)
          last out rest (MBody.evalWith_call_ok tail)
        exact quiet_read_then_member (packed_eval_no_poll view body) packedRun recCall.1
          (recCall.2 (allReplies_suffix (pc ▸ allReplies_suffix (eq ▸ legal')))
            (mode.2.2.2.1.trans (argPost.1 rfl)))
      · obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok inner
        cases Result.ok_injective finish
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok wrap
        cases Result.ok_injective finish
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok tail
        cases Result.ok_injective finish
        exact argPost

private theorem eager_eval_no_poll (view : nbe.View) (a : U32) :
    (Twin.Body.Kernel.nbe.View.is_eager_argument view a).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem l014_cancel_check_argument_step (own : Option InputId) (x : In Engine.check_argument.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.check_argument.index x)
      (members Engine.check_argument.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.check_argument.index = Engine.check_argument.member from
    member_eq% Engine.check_argument.index] at run
  rcases x with ⟨en, e, env₁, a, dom, fnTy, remaining⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.check_argument.member at run
  obtain ⟨vw, _, run⟩ := bind_lift_ok run
  obtain ⟨eager, start, read, run⟩ := bind_body_ok run
  obtain ⟨_, initial, _⟩ := (eager_eval_no_poll vw a).eval_consumed read
  refine quiet_read_then_member (eager_eval_no_poll vw a) read (member_prefix consumed _ _ run) ?_
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed r) next) start mid :=
    (ih Engine.infer.index ({ en with eager := en.eager || eager }, true, env₁, a)
      start (r, next) mid step).2 (allReplies_suffix (initial ▸ legal)) ready
  have suffix := member_prefix consumed _ _ run
  obtain ⟨⟨live, verdict⟩, after, compareRun, tail⟩ := MBody.evalWith_bind_ok run
  cases r with
  | Err _ =>
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok compareRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok tail
    cases Result.ok_injective finish
    exact post
  | Ok ty =>
    obtain ⟨pre, cut⟩ := consumed _ _ _ _ _ step
    refine cancel_compose_after_false cut (post.false_of_success cut rfl) suffix ?_
    have legal' := allReplies_suffix (cut ▸ allReplies_suffix (initial ▸ legal))
    obtain ⟨⟨r₂, next₂⟩, cursor, call, compareRun⟩ := bind_call_ok compareRun
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok compareRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    have conv : CancelMemberPost (cancelExit (resultFailed r₂) next₂) mid after :=
      (ih Engine.conv_types.index (next, dom, ty) mid (r₂, next₂) after call).2 legal' (post.1 rfl)
    cases r₂ with
    | Err _ =>
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok tail
      cases Result.ok_injective finish
      exact conv
    | Ok same =>
      cases same with
      | true =>
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok tail
        cases Result.ok_injective finish
        exact conv
      | false =>
        obtain ⟨_, cut₂⟩ := consumed _ _ _ _ _ call
        refine cancel_compose_after_false cut₂ (conv.false_of_success cut₂ rfl)
          (member_prefix consumed _ _ tail) ?_
        obtain ⟨⟨r₃, next₃⟩, last, retry, tail⟩ := bind_call_ok tail
        have retried : CancelMemberPost (cancelExit (resultFailed r₃) next₃) after last :=
          (ih Engine.infer.index ({ next₂ with eager := en.eager }, true, env₁, a)
            after (r₃, next₃) last retry).2 (allReplies_suffix (cut₂ ▸ legal')) (conv.1 rfl)
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok tail
        cases r₃ with
        | Err _ =>
          cases Result.ok_injective finish
          exact retried
        | Ok _ =>
          obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
          cases Result.ok_injective finish
          obtain ⟨_, cut₃⟩ := consumed _ _ _ _ _ retry
          exact cancel_compose_after_false cut₃ (retried.false_of_success cut₃ rfl)
            ⟨[], rfl⟩ (.noReads (fun impossible => by cases impossible) rfl)

private theorem l014_cancel_whnf_step (own : Option InputId) (x : In Engine.whnf.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.whnf.index x)
      (members Engine.whnf.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun j y start value finish call => (ih j y start value finish call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.whnf.index = Engine.whnf.member from
    member_eq% Engine.whnf.index] at run
  rcases x with ⟨en, v⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.whnf.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨neutral, _, run⟩ := bind_lift_ok run
  cases neutral with
  | false =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact .noReads (fun _ => ready) same.symm
  | true =>
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    cases cached
    case some =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact .noReads (fun _ => ready) same.symm
    by_cases nested : en.in_whnf = true
    · exact (ih Engine.whnf_walk.index (en, v, false) q out rest
        (MBody.evalWith_call_ok ((evalWith_dite_pos nested).symm.trans run))).2 legal ready
    replace run := (evalWith_dite_neg nested).symm.trans run
    let active := { en with in_whnf := true }
    let walk : MBody pureSignature _ In Out (Out Engine.whnf.index) :=
      (MBody.call Engine.whnf_walk.index (active, v, false)).bind fun pair =>
        MBody.lift (Result.ok (pair.1, { pair.2 with in_whnf := false }))
    have walked : walk.evalWith calls walk.entry q = .ok (out, rest) →
        CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest := by
      intro h
      unfold walk at h
      obtain ⟨⟨r, next⟩, mid, step, h⟩ := bind_call_ok h
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective finish
      exact (ih Engine.whnf_walk.index (active, v, false) q (r, next) rest step).2 legal ready
    obtain ⟨inside, _, run⟩ := bind_lift_ok run
    by_cases activeFrame : inside = true
    · exact walked ((evalWith_dite_pos activeFrame).symm.trans run)
    replace run := (evalWith_dite_neg activeFrame).symm.trans run
    by_cases observe : alloc.vec.Vec.len en.s.vals >= en.admission.observe_at
    case neg => exact walked ((evalWith_dite_neg observe).symm.trans run)
    replace run := (evalWith_dite_pos observe).symm.trans run
    by_cases free : core.option.Option.is_none en.probe = true
    case neg => exact walked ((evalWith_dite_neg free).symm.trans run)
    replace run := (evalWith_dite_pos free).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨value, _, run⟩ := bind_lift_ok run
    cases value with
    | Neutral hd _ =>
      cases hd with
      | Const n _ cls =>
        cases cls with
        | Definition =>
          obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
          obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
          cases Result.ok_injective finish
          exact (ih Engine.observe_whnf.index (active, v, n, alloc.vec.Vec.len en.s.vals)
            q (r, next) rest step).2 legal ready
        | _ => exact walked run
      | _ => exact walked run
    | _ => exact walked run

private theorem charge_probe_cancel_post {en next : nbe.Engine} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit nbe.Fail} (ready : en.aborted = false)
    (run : (Engine.charge_probe en).eval (Engine.charge_probe en).entry q = .ok ((r, next), rest)) :
    CancelMemberPost (cancelExit (resultFailed r) next) q rest := by
  constructor
  · intro success
    cases r with
    | Err _ => cases success
    | Ok _ =>
      rw [Engine.charge_probe.eq_body] at run
      obtain ⟨⟨beat, live⟩, mid, step, run⟩ := body_bind_ok run
      obtain ⟨_, _, _, _, aborted, _⟩ := heartbeat_consumed_poll step
      obtain ⟨finish, _⟩ := body_lift_ok run
      cases beat with
      | Err _ => cases Result.ok_injective finish
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair] at finish
        cases h : live.probe with
        | none =>
          simp only [h] at finish
          cases Result.ok_injective finish
          exact aborted.trans ready
        | some left =>
          simp only [h] at finish
          split at finish
          · obtain ⟨_, _, finish⟩ := bind_eq_ok finish
            obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
            cases Result.ok_injective finish
          · obtain ⟨_, _, finish⟩ := bind_eq_ok finish
            cases Result.ok_injective finish
            exact aborted.trans ready
  · intro used cut cancelled
    obtain ⟨terminal, rfl, live, reached, plain⟩ := charge_probe_true_poll_exact run ready cut cancelled
    exact ⟨terminal, rfl, live, reached, plain⟩

private theorem l014_cancel_whnf_walk_loop_step (own : Option InputId) (x : In Engine.whnf_walk_inner_loop0.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.whnf_walk_inner_loop0.index x)
      (members Engine.whnf_walk_inner_loop0.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.whnf_walk_inner_loop0.index = Engine.whnf_walk_inner_loop0.member from
    member_eq% Engine.whnf_walk_inner_loop0.index] at run
  rcases x with ⟨cur, en, v, scanning, owned, trail, entry, tort, power, steps, ev, ctx⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2.1) q rest
  unfold Engine.whnf_walk_inner_loop0.member at run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached
  case some =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact .noReads (fun _ => ready) same.symm
  obtain ⟨s2, qg, gate, walk⟩ := MBody.evalWith_bind_ok run
  clear run
  -- A successor scan stops at a successor; charging its probe is the gate's only read.
  have hgate : (s2 = .inl en.known ∧ qg = q) ∨
      (∃ en1, s2 = .inr (.Ok cur, en1, owned, trail) ∧ CancelMemberPost (cancelExit false en1) q qg) ∨
      (∃ e2 en1, s2 = .inr (.Err e2, en1, owned, trail) ∧ CancelMemberPost (cancelExit true en1) q qg) := by
    cases scanning with
    | false =>
      rw [evalWith_dite_neg (p := (false = true)) (by decide)] at gate
      obtain ⟨gv, gq⟩ := MBody.evalWith_lift_ok gate
      exact .inl ⟨(Result.ok_injective gv).symm, gq⟩
    | true =>
      rw [evalWith_dite_pos (p := (true = true)) rfl] at gate
      obtain ⟨_, _, gate⟩ := bind_lift_ok gate
      obtain ⟨v3, _, gate⟩ := bind_lift_ok gate
      have leaf : ∀ {x}, (MBody.lift (In := In) (Out := Out) (Result.ok (Sum.inl x))).evalWith calls
          (MBody.lift (In := In) (Out := Out) (Result.ok (Sum.inl x))).entry q = .ok (s2, qg) →
          s2 = .inl x ∧ qg = q := fun gate => by
        obtain ⟨gv, gq⟩ := MBody.evalWith_lift_ok gate
        exact ⟨(Result.ok_injective gv).symm, gq⟩
      rcases v3 with ⟨hd3, sp3⟩ | _ | _ | _ | _ | _ | _ | _
      rotate_left
      all_goals try exact .inl (leaf gate)
      cases hd3 <;> try exact .inl (leaf gate)
      rename_i n3 l3 c3 _
      cases c3
      all_goals try exact .inl (leaf gate)
      obtain ⟨b, _, gate⟩ := bind_lift_ok gate
      obtain ⟨s3, q3, inner, outer⟩ := MBody.evalWith_bind_ok gate
      obtain ⟨ov, oq⟩ := MBody.evalWith_lift_ok outer
      by_cases succ : b = true
      case neg =>
        obtain ⟨iv, iq⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg succ).symm.trans inner)
        cases Result.ok_injective iv
        exact .inl ⟨(Result.ok_injective ov).symm, oq.trans iq⟩
      replace inner := (evalWith_dite_pos succ).symm.trans inner
      obtain ⟨_, _, inner⟩ := bind_lift_ok inner
      obtain ⟨len, _, inner⟩ := bind_lift_ok inner
      by_cases one : len = 1#u32
      case neg =>
        obtain ⟨iv, iq⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg one).symm.trans inner)
        cases Result.ok_injective iv
        exact .inl ⟨(Result.ok_injective ov).symm, oq.trans iq⟩
      replace inner := (evalWith_dite_pos one).symm.trans inner
      obtain ⟨_, _, inner⟩ := bind_lift_ok inner
      obtain ⟨s4, _, inner⟩ := bind_lift_ok inner
      by_cases fresh : s4.red = nbe.NONE
      case neg =>
        obtain ⟨iv, iq⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg fresh).symm.trans inner)
        cases Result.ok_injective iv
        exact .inr (.inl ⟨en, (Result.ok_injective ov).symm, .noReads (fun _ => ready) (oq.trans iq).symm⟩)
      obtain ⟨⟨rp, en1⟩, qp, charge, inner⟩ := bind_body_ok ((evalWith_dite_pos fresh).symm.trans inner)
      have paid := charge_probe_cancel_post ready charge
      obtain ⟨iv, iq⟩ := MBody.evalWith_lift_ok inner
      rw [← iq, ← oq] at paid
      cases rp with
      | Ok _ =>
        cases Result.ok_injective iv
        exact .inr (.inl ⟨en1, (Result.ok_injective ov).symm, paid⟩)
      | Err e2 =>
        cases Result.ok_injective iv
        exact .inr (.inr ⟨e2, en1, (Result.ok_injective ov).symm, paid⟩)
  rcases hgate with ⟨rfl, hqg⟩ | ⟨en1, rfl, post⟩ | ⟨e2, en1, rfl, post⟩
  rotate_left
  · obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok walk
    cases Result.ok_injective finish
    exact post
  · obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok walk
    cases Result.ok_injective finish
    exact post
  rw [hqg] at walk
  obtain ⟨⟨engine, path, here, slow⟩, prepare, walk⟩ := bind_lift_ok walk
  have live : engine.aborted = false := by
    split at prepare
    · obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
      split at prepare
      · iterate 3 obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        obtain ⟨⟨filtered, _⟩, keep, prepare⟩ := bind_eq_ok prepare
        obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        obtain ⟨⟨_, after⟩, copy, prepare⟩ := bind_eq_ok prepare
        iterate 2 obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        cases Result.ok_injective prepare
        have h := Rec.nbe.Engine.whnf_walk_inner_loop0_loop0.rec_mode en.native en.wanted
          en.aborted en.probe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ keep
        have k := Rec.nbe.region.Engine.checkpoint_region.rec_mode en.native en.wanted
          en.aborted en.probe filtered _ _ h.1 copy
        exact k.2.2.2.1.trans ready
      cases Result.ok_injective prepare
      exact ready
    cases Result.ok_injective prepare
    exact ready
  obtain ⟨⟨r, next⟩, mid, step, walk⟩ := bind_call_ok walk
  have post : CancelMemberPost (cancelExit (resultFailed r) next) q mid :=
    (ih Engine.step.index (engine, here, true) q (r, next) mid step).2 legal live
  cases r with
  | Err _ =>
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok walk
    cases Result.ok_injective finish
    exact post
  | Ok value =>
    obtain ⟨pre, cut⟩ := consumed _ _ _ _ _ step
    have postNext : next.aborted = false := post.1 rfl
    have legalMid : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (cut ▸ legal)
    cases value with
    | none =>
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok walk
      split at finish <;> [skip; obtain ⟨_, _, finish⟩ := bind_eq_ok finish] <;>
        cases Result.ok_injective finish <;> exact post
    | some val =>
      obtain ⟨_, _, walk⟩ := bind_lift_ok walk
      obtain ⟨_, _, walk⟩ := bind_lift_ok walk
      obtain ⟨isNeuB, _, walk⟩ := bind_lift_ok walk
      by_cases isNeu : isNeuB = true
      · replace walk := (evalWith_dite_pos isNeu).symm.trans walk
        obtain ⟨eqTort, _, walk⟩ := bind_lift_ok walk
        by_cases cyc : eqTort = true
        · replace walk := (evalWith_dite_pos cyc).symm.trans walk
          by_cases probing : core.option.Option.is_some next.probe = true
          · obtain ⟨selVal, hselEq⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos probing).symm.trans walk)
            subst hselEq
            obtain ⟨_, _, selVal⟩ := bind_eq_ok selVal
            obtain ⟨⟨_, _⟩, _, selVal⟩ := bind_eq_ok selVal
            cases Result.ok_injective selVal
            exact cancel_compose_after_false cut (post.false_of_success cut rfl) ⟨[], rfl⟩
              (.noReads (fun h => by cases h) rfl)
          · replace walk := (evalWith_dite_neg probing).symm.trans walk
            obtain ⟨lim, _, walk⟩ := bind_lift_ok walk
            by_cases isLim : lim = true
            · replace walk := (evalWith_dite_pos isLim).symm.trans walk
              obtain ⟨b4, _, walk⟩ := bind_lift_ok walk
              obtain ⟨⟨r2, nextH⟩, qH, beat, walk⟩ := bind_body_ok walk
              have beatPost := heartbeat_cancel_post (en := { next with budget := b4 }) postNext beat
              obtain ⟨selVal, hselEq⟩ := MBody.evalWith_lift_ok walk
              subst hselEq
              cases r2 with
              | Ok _ =>
                obtain ⟨_, _, selVal⟩ := bind_eq_ok selVal
                obtain ⟨⟨_, _⟩, _, selVal⟩ := bind_eq_ok selVal
                cases Result.ok_injective selVal
                obtain ⟨_, cutB⟩ := body_prefix _ _ beat
                exact cancel_compose_after_false cut (post.false_of_success cut rfl)
                  ⟨_, cutB⟩
                  (cancel_compose_after_false cutB (beatPost.false_of_success cutB rfl)
                    ⟨[], rfl⟩
                    (.noReads (fun h => by cases h) rfl))
              | Err _ =>
                cases Result.ok_injective selVal
                exact cancel_compose_after_false cut (post.false_of_success cut rfl)
                  (body_prefix _ _ beat) beatPost
            · obtain ⟨selVal, hselEq⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg isLim).symm.trans walk)
              subst hselEq
              obtain ⟨_, _, selVal⟩ := bind_eq_ok selVal
              obtain ⟨⟨_, _⟩, _, selVal⟩ := bind_eq_ok selVal
              cases Result.ok_injective selVal
              exact cancel_compose_after_false cut (post.false_of_success cut rfl) ⟨[], rfl⟩
                (.noReads (fun h => by cases h) rfl)
        · replace walk := (evalWith_dite_neg cyc).symm.trans walk
          iterate 3 obtain ⟨_, _, walk⟩ := bind_lift_ok walk
          refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ walk) ?_
          by_cases scan : scanning = true
          · exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos scan).symm.trans walk))).2 legalMid postNext
          replace walk := (evalWith_dite_neg scan).symm.trans walk
          by_cases threshold : alloc.vec.Vec.len next.s.vals ≥ next.region_at
          case neg => exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_neg threshold).symm.trans walk))).2 legalMid postNext
          replace walk := (evalWith_dite_pos threshold).symm.trans walk
          by_cases empty : core.option.Option.is_none next.region = true
          case neg => exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_neg empty).symm.trans walk))).2 legalMid postNext
          obtain ⟨⟨opened, current⟩, start, walk⟩ := bind_lift_ok ((evalWith_dite_pos empty).symm.trans walk)
          have started := Rec.nbe.region.Engine.maybe_open_region.rec_mode next.native next.wanted
            next.aborted next.probe next entry _ ⟨rfl, rfl, rfl, rfl⟩ start
          have live : current.aborted = false := started.2.2.2.1.trans postNext
          by_cases admitted : opened = true
          · exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos admitted).symm.trans walk))).2 legalMid live
          exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_neg admitted).symm.trans walk))).2 legalMid live
      · obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg isNeu).symm.trans walk)
        split at finish <;> [skip; obtain ⟨_, _, finish⟩ := bind_eq_ok finish] <;>
          cases Result.ok_injective finish <;> exact post

private theorem l014_cancel_observe_whnf_step (own : Option InputId) (x : In Engine.observe_whnf.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.observe_whnf.index x)
      (members Engine.observe_whnf.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun j y start value finish call => (ih j y start value finish call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.observe_whnf.index = Engine.observe_whnf.member from
    member_eq% Engine.observe_whnf.index] at run
  rcases x with ⟨en, v, n, start⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.observe_whnf.member at run
  obtain ⟨same, _, run⟩ := bind_lift_ok run
  obtain ⟨s, mid, branch, tail⟩ := MBody.evalWith_bind_ok run
  have walk : s = .inl () → mid = q → CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest := by
    rintro rfl eq
    subst mid
    obtain ⟨⟨r, next⟩, cursor, step, tail⟩ := bind_call_ok tail
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok tail
    have post : CancelMemberPost (cancelExit (resultFailed r) next) q rest :=
      (ih Engine.whnf_walk.index (en, v, false) q (r, next) rest step).2 legal ready
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    split at finish <;> cases Result.ok_injective finish <;> exact post
  cases same with
  | false =>
    obtain ⟨finish, eq⟩ := MBody.evalWith_lift_ok branch
    exact walk (Result.ok_injective finish).symm eq
  | true =>
    obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨limit, _, branch⟩ := bind_lift_ok branch
    obtain ⟨s₁, after, guardRun, wrap⟩ := MBody.evalWith_bind_ok branch
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok wrap
    by_cases large : start >= limit
    case neg =>
      obtain ⟨h, eq⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg large).symm.trans guardRun)
      cases Result.ok_injective h
      exact walk (Result.ok_injective finish).symm eq
    obtain ⟨cap, _, guardRun⟩ := bind_lift_ok ((evalWith_dite_pos large).symm.trans guardRun)
    obtain ⟨s₂, here, check, wrap₂⟩ := MBody.evalWith_bind_ok guardRun
    obtain ⟨finish₂, rfl⟩ := MBody.evalWith_lift_ok wrap₂
    have skip : s₂ = .inl () → mid = q → CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest := by
      rintro rfl eq
      cases Result.ok_injective finish₂
      exact walk (Result.ok_injective finish).symm eq
    by_cases below : start < cap
    case neg =>
      obtain ⟨h, eq⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg below).symm.trans check)
      exact skip (Result.ok_injective h).symm eq
    obtain ⟨size, _, check⟩ := bind_lift_ok ((evalWith_dite_pos below).symm.trans check)
    obtain ⟨_, _, check⟩ := bind_lift_ok check
    obtain ⟨threshold, _, check⟩ := bind_lift_ok check
    by_cases small : size < threshold
    case neg =>
      obtain ⟨h, eq⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg small).symm.trans check)
      exact skip (Result.ok_injective h).symm eq
    obtain ⟨⟨r, next⟩, cursor, step, check⟩ := bind_call_ok ((evalWith_dite_pos small).symm.trans check)
    obtain ⟨h, rfl⟩ := MBody.evalWith_lift_ok check
    cases Result.ok_injective h
    cases Result.ok_injective finish₂
    cases Result.ok_injective finish
    obtain ⟨h, rfl⟩ := MBody.evalWith_lift_ok tail
    cases Result.ok_injective h
    exact (ih reduction.Engine.scoped_whnf.index (en, v) q (r, next) rest step).2 legal ready

private theorem l014_cancel_scoped_whnf_step (own : Option InputId) (x : In reduction.Engine.scoped_whnf.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own reduction.Engine.scoped_whnf.index x)
      (members reduction.Engine.scoped_whnf.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun j y start value finish call => (ih j y start value finish call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members reduction.Engine.scoped_whnf.index = reduction.Engine.scoped_whnf.member from
    member_eq% reduction.Engine.scoped_whnf.index] at run
  rcases x with ⟨en, v⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold reduction.Engine.scoped_whnf.member at run
  obtain ⟨checkpoint, _, run⟩ := bind_lift_ok run
  obtain ⟨first, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨trial, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  have post : CancelMemberPost (cancelExit (resultFailed r) next) q rest :=
    (ih Engine.whnf_walk.index ({ en with first_trial_env := first, trial_evals := trial }, v, false)
      q (r, next) rest step).2 legal ready
  obtain ⟨_, _, finish⟩ := bind_eq_ok finish
  obtain ⟨admission, _, finish⟩ := bind_eq_ok finish
  obtain ⟨s, branch, finish⟩ := bind_eq_ok finish
  cases r with
  | Err _ =>
    cases Result.ok_injective branch
    obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact post
  | Ok val =>
    obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    obtain ⟨choice, selected, branch⟩ := bind_eq_ok branch
    have keep : choice = .inl next.s → CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest := by
      rintro rfl
      cases Result.ok_injective branch
      obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact post
    split at selected
    · dsimp only at selected
      split at selected
      · obtain ⟨cleared, _, selected⟩ := bind_eq_ok selected
        obtain ⟨restored, restore, selected⟩ := bind_eq_ok selected
        cases Result.ok_injective selected
        cases Result.ok_injective branch
        cases Result.ok_injective finish
        have h := Rec.nbe.reduction.ReductionCheckpoint.restore.rec_mode
          next.native next.wanted next.aborted next.probe checkpoint
          { next with admission := admission, first_trial_env := nbe.NONE, trial_evals := cleared }
          v val restored ⟨rfl, rfl, rfl, rfl⟩ restore
        exact ⟨fun _ => h.2.2.1.trans (post.1 rfl), fun used eq hp => by
          cases (show false = true from (post.2 used eq hp).2.1)⟩
      · exact keep (Result.ok_injective selected).symm
    · exact keep (Result.ok_injective selected).symm

private theorem l014_cancel_scoped_eval_step (own : Option InputId) (x : In reduction.Engine.scoped_eval.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own reduction.Engine.scoped_eval.index x)
      (members reduction.Engine.scoped_eval.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun j y start value finish call => (ih j y start value finish call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members reduction.Engine.scoped_eval.index = reduction.Engine.scoped_eval.member from
    member_eq% reduction.Engine.scoped_eval.index] at run
  rcases x with ⟨en, env₁, e, packed⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold reduction.Engine.scoped_eval.member at run
  iterate 5 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨entry, _, run⟩ := bind_lift_ok run
  obtain ⟨same, _, run⟩ := bind_lift_ok run
  obtain ⟨s, branch, tail⟩ := bind_lift_ok run
  have miss : s = .inl () → CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest := by
    rintro rfl
    obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok tail
    have post := infer_guard_cancel (child := fun engine => MBody.call
      reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
      ((env₁, packed), engine)) (fun engine live result stop step =>
      (ih reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
        ((env₁, packed), engine) q result stop (MBody.evalWith_call_ok step)).2 legal live)
      ready guarded
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    cases r with
    | Err _ =>
      cases Result.ok_injective finish
      exact post
    | Ok _ =>
      obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact post
  cases same with
  | false => exact miss (Result.ok_injective branch).symm
  | true =>
    rw [ite_eq_left rfl] at branch
    split at branch
    · cases Result.ok_injective branch
      obtain ⟨finish, eq⟩ := MBody.evalWith_lift_ok tail
      cases Result.ok_injective finish
      exact .noReads (fun _ => ready) eq.symm
    · exact miss (Result.ok_injective branch).symm

private theorem l014_cancel_reduction_step (own : Option InputId) (x : In Engine.step.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.step.index x)
      (members Engine.step.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.step.index = Engine.step.member from member_eq% Engine.step.index] at run
  rcases x with ⟨en, v, whnf⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.step.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨value, _, run⟩ := bind_lift_ok run
  cases value with
  | Neutral hd sp =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨slot, _, run⟩ := bind_lift_ok run
    dsimp only at run
    by_cases uncached : slot.red.bv = 4294967295#32
    · obtain ⟨⟨charge, live⟩, mid, step, run⟩ := bind_body_ok ((evalWith_dite_pos uncached).symm.trans run)
      have post := charge_probe_cancel_post ready step
      cases charge with
      | Err _ =>
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact post
      | Ok _ =>
        obtain ⟨pre, cut⟩ := body_prefix _ _ step
        refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
        obtain ⟨⟨r, next⟩, last, guardRun, run⟩ := MBody.evalWith_bind_ok run
        obtain ⟨depth, _, guardRun⟩ := bind_lift_ok guardRun
        have child : CancelMemberPost (cancelExit (resultFailed r) next) mid last := by
          by_cases limit : depth > live.depth_limit
          · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos limit).symm.trans guardRun)
            obtain ⟨_, _, finish⟩ := bind_eq_ok finish
            obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
            exact .noReads (fun impossible => by cases impossible) same.symm
          obtain ⟨⟨res, state⟩, cursor, call, done⟩ := bind_call_ok ((evalWith_dite_neg limit).symm.trans guardRun)
          obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok done
          obtain ⟨_, _, finish⟩ := bind_eq_ok finish
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
          exact (ih Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index
            ((hd, sp, v, whnf), { live with depth := depth }) mid (res, state) last call).2
              (allReplies_suffix (cut ▸ legal)) (post.1 rfl)
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
        cases r with
        | Err _ =>
          cases Result.ok_injective finish
          exact child
        | Ok _ =>
          iterate 2 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
          obtain ⟨_, write, finish⟩ := bind_eq_ok finish
          cases Result.ok_injective finish
          have frame := Rec.nbe.region.Engine.set_red.rec_mode next.native next.wanted next.aborted
            next.probe next _ _ _ ⟨rfl, rfl, rfl, rfl⟩ write
          exact CancelMemberPost.afterSuccess child rfl frame.2.2.1
    · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg uncached).symm.trans run)
      split at finish
      · simp only [eq_rec_constant] at finish
        cases Result.ok_injective finish
        exact .noReads (fun _ => ready) same.symm
      · cases Result.ok_injective finish
        exact .noReads (fun _ => ready) same.symm
  | _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact .noReads (fun _ => ready) same.symm

private theorem l014_cancel_step_closure_step (own : Option InputId) (x : In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index x)
      (members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member from
    member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
  rcases x with ⟨⟨head, sp, v, whnf⟩, en⟩
  rcases out with ⟨result, final⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed result) final) q rest
  unfold Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member at run
  cases head with
  | Var _ _ | Stuck _ =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    exact .noReads (fun _ => ready) same.symm
  | Let val0 _ =>
    obtain ⟨⟨r₂, next₂⟩, mid₂, call, run⟩ := bind_call_ok run
    have post₂ := (ih Engine.apply_spine.index (en, val0, sp) q (r₂, next₂) mid₂ call).2 legal ready
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    obtain ⟨r₃, hmap, finish⟩ := bind_eq_ok finish
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    unfold core.result.Result.map at hmap
    cases r₂ with
    | Err _ =>
      cases Result.ok_injective hmap
      exact post₂
    | Ok val =>
      obtain ⟨_, _, hmap⟩ := bind_eq_ok hmap
      cases Result.ok_injective hmap
      exact post₂
  | Const n ls cls =>
    cases cls with
    | Definition => exact (ih Engine.unfold.index (en, n, ls, sp, whnf) q (result, final) rest
        (MBody.evalWith_call_ok run)).2 legal ready
    | Recursor => exact (ih Engine.iota.index (en, n, ls, sp) q (result, final) rest
        (MBody.evalWith_call_ok run)).2 legal ready
    | QuotLift | QuotInd => exact (ih Engine.quot.index (en, n, ls, sp) q (result, final) rest
        (MBody.evalWith_call_ok run)).2 legal ready
    | Constructor =>
      obtain ⟨b1, _, run⟩ := bind_lift_ok run
      by_cases succ : b1 = true
      case neg =>
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg succ).symm.trans run)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        exact .noReads (fun _ => ready) same.symm
      replace run := (evalWith_dite_pos succ).symm.trans run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨len, _, run⟩ := bind_lift_ok run
      by_cases one : len = 1#u32
      case neg =>
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg one).symm.trans run)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        exact .noReads (fun _ => ready) same.symm
      replace run := (evalWith_dite_pos one).symm.trans run
      obtain ⟨⟨rd, first⟩, _, decl, run⟩ := bind_body_ok run
      refine quiet_read_then_member ?_ decl (member_prefix consumed _ _ run) ?_
      · reads_within
      cases rd with
      | Err _ =>
        obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        exact .noReads (fun h => by cases h) same.symm
      | Ok d =>
        have same := decl_success_frame decl
        subst first
        obtain ⟨_, cut⟩ := body_prefix _ _ decl
        have legal := allReplies_suffix (cut ▸ legal)
        obtain ⟨⟨en1, b2⟩, hpair, run1⟩ := bind_lift_ok run
        have hen1 : en1 = en := by
          cases hk : d.kind <;> simp only [hk] at hpair
          case Constructor =>
            obtain ⟨b3, _, hpair⟩ := bind_eq_ok hpair
            split at hpair <;> exact (Prod.mk.inj (Result.ok_injective hpair)).1.symm
          all_goals exact (Prod.mk.inj (Result.ok_injective hpair)).1.symm
        rcases hen1 with rfl
        dsimp only at run1
        by_cases okNat : b2 = true
        case neg =>
          replace run1 := (evalWith_dite_neg okNat).symm.trans run1
          obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
          exact .noReads (fun _ => ready) same.symm
        replace run1 := (evalWith_dite_pos okNat).symm.trans run1
        obtain ⟨⟨r, next⟩, mid, step, run1⟩ := bind_call_ok run1
        have post := (ih Engine.nat_from_whnf.index (en1, v) _ (r, next) mid step).2 legal ready
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run1
        cases r with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
          exact post
        | Ok opt =>
          cases opt with
          | none =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
            exact post
          | some num =>
            obtain ⟨⟨_, _⟩, mk, finish⟩ := bind_eq_ok finish
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
            exact post.afterSuccess rfl
              (Rec.nbe.Engine.nat.rec_mode next.native next.wanted next.aborted next.probe
                next num _ ⟨rfl, rfl, rfl, rfl⟩ mk).2.2.2.1
    | _ =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact .noReads (fun _ => ready) same.symm
  | Local _ =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨li, _, run⟩ := bind_lift_ok run
    cases h : li.value with
    | none =>
      dsimp only at run
      rw [h] at run
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact .noReads (fun _ => ready) same.symm
    | some expr =>
      dsimp only at run
      rw [h] at run
      obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
      have post : CancelMemberPost (cancelExit (resultFailed r) next) q mid :=
        (ih Engine.eval.index (en, nbe.ROOT, expr) q (r, next) mid step).2 legal ready
      cases r with
      | Err _ =>
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        exact post
      | Ok val =>
        obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
        refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
        obtain ⟨⟨r₂, next₂⟩, last, call, run⟩ := bind_call_ok run
        have child : CancelMemberPost (cancelExit (resultFailed r₂) next₂) mid last :=
          (ih Engine.apply_spine.index (next, val, sp) mid (r₂, next₂) last call).2
            (allReplies_suffix (cut ▸ legal)) (post.1 rfl)
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
        obtain ⟨_, mapRun, finish⟩ := bind_eq_ok finish
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
        unfold core.result.Result.map at mapRun
        cases r₂ with
        | Err _ =>
          cases Result.ok_injective mapRun
          exact child
        | Ok _ =>
          obtain ⟨_, _, mapRun⟩ := bind_eq_ok mapRun
          cases Result.ok_injective mapRun
          exact child
  | Proj n idx obj =>
    exact (ih Engine.step_proj.index (en, n, idx, obj, sp) q (result, final) rest
      (MBody.evalWith_call_ok run)).2 legal ready

private theorem l014_cancel_checked_head_type_step (own : Option InputId)
    (x : In Engine.checked_head_type.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.checked_head_type.index x)
      (members Engine.checked_head_type.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, head⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.checked_head_type.index = Engine.checked_head_type.member from
    member_eq% Engine.checked_head_type.index] at run
  unfold Engine.checked_head_type.member at run
  cases head with
  | Proj n i v =>
    obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
    have post : CancelMemberPost (cancelExit (resultFailed r) next) q mid :=
      (ih Engine.checked_type.index (en, v) q (r, next) mid step).2 legal ready
    cases r with
    | Err _ =>
      obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
      rw [← Result.ok_injective ret, same]
      exact post
    | Ok val =>
      obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
      have tail := ih Engine.projection_type.index (next, v, val, n, i, true) mid out rest
        (MBody.evalWith_call_ok run)
      exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
        (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
  | Const n ls cls =>
    obtain ⟨⟨r, next⟩, mid, validate, run⟩ := bind_body_ok run
    cases r with
    | Err _ =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .quiet (check_constant_quiet _ _ _) validate (fun impossible => by cases impossible)
    | Ok u =>
      cases u
      have same := check_constant_success_frame validate
      subst next
      obtain ⟨_, cut⟩ := body_prefix _ _ validate
      have tail := ih Engine.head_type.index (en, .Const n ls cls) mid out rest (MBody.evalWith_call_ok run)
      exact quiet_read_then_member (check_constant_quiet _ _ _) validate tail.1
        (tail.2 (allReplies_suffix (cut ▸ legal)) ready)
  | _ => exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready

private theorem binder_failure_cancel_post {en next : nbe.Engine} {dom : nbe.V} {f : nbe.Fail}
    {refused : Bool} {q rest : Cursor pureSignature}
    (post : CancelMemberPost (cancelExit refused en) q rest)
    (run : nbe.diagnostic.Engine.binder_failure en dom = .ok (f, next)) :
    CancelMemberPost (cancelExit refused next) q rest := by
  refine ⟨?_, ?_⟩
  · have mode := Rec.nbe.diagnostic.Engine.binder_failure.rec_mode en.native en.wanted
      en.aborted en.probe en dom (f, next) ⟨rfl, rfl, rfl, rfl⟩ run
    exact fun success => mode.2.2.2.1.trans (post.1 success)
  · intro used cut polled
    obtain ⟨terminal, failed, ready, reached, diagnostic, reason, stored⟩ := post.2 used cut polled
    change en.failure = some (.Error (.Unsupported diagnostic)) at stored
    unfold nbe.diagnostic.Engine.binder_failure at run
    rw [stored] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _⟩, borrow, run⟩ := bind_eq_ok run
    unfold core.option.Option.as_mut at borrow
    cases Result.ok_injective borrow
    cases Result.ok_injective run
    exact ⟨terminal, failed, ready, reached, diagnostic, reason, rfl⟩

private theorem l014_cancel_under_step (own : Option InputId)
    (x : In Engine.under01Boolcongruent_stepclosure.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.under01Boolcongruent_stepclosure.index x)
      (members Engine.under01Boolcongruent_stepclosure.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, dom, flag, left, right, depth⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2.1) q rest
  rw [show members Engine.under01Boolcongruent_stepclosure.index =
      Engine.under01Boolcongruent_stepclosure.member from
    member_eq% Engine.under01Boolcongruent_stepclosure.index] at run
  unfold Engine.under01Boolcongruent_stepclosure.member at run
  obtain ⟨⟨arg, fresh⟩, make, run⟩ := bind_lift_ok run
  have kept := Rec.nbe.Engine.fresh.rec_mode en.native en.wanted en.aborted en.probe
    en en.d dom (arg, fresh) ⟨rfl, rfl, rfl, rfl⟩ make
  obtain ⟨d, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next, cap⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed r) next) q mid :=
    (ih _ _ _ _ _ step).2 legal (kept.2.2.2.1.trans ready)
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  obtain ⟨decr, _, finish⟩ := bind_eq_ok finish
  obtain ⟨failed, _, finish⟩ := bind_eq_ok finish
  rcases cap with ⟨_, _, _, _⟩
  by_cases err : failed = true
  · rw [ite_eq_left err] at finish
    obtain ⟨⟨f, stopped⟩, failure, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact binder_failure_cancel_post (en := { next with d := decr }) post failure
  · rw [ite_eq_right err] at finish
    cases Result.ok_injective finish
    exact post

private theorem l014_cancel_instantiate_step (own : Option InputId) (x : In Engine.instantiate.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.instantiate.index x)
      (members Engine.instantiate.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  rcases x with ⟨en, p, a⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.instantiate.index = Engine.instantiate.member from
    member_eq% Engine.instantiate.index] at run
  unfold Engine.instantiate.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, _, run⟩ := bind_lift_ok run
  cases v with
  | Pi _ env₁ body =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    cases cached with
    | some _ =>
      obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) same.symm
    | none =>
      obtain ⟨args, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
      have post : CancelMemberPost (cancelExit (resultFailed r) next) q mid :=
        (ih Engine.eval_under_args.index (en, env₁, args, body) q (r, next) mid step).2 legal ready
      cases r with
      | Err _ =>
        obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
        rw [← Result.ok_injective ret, same]
        exact post
      | Ok _ =>
        obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
        obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        split at ret <;> [skip; obtain ⟨_, _, ret⟩ := bind_eq_ok ret] <;>
          rw [← Result.ok_injective ret, same] <;>
          exact post
  | LamType _ env₁ body =>
    obtain ⟨⟨id, next⟩, grow, run⟩ := bind_lift_ok run
    have mode := Rec.nbe.Engine.extend.rec_mode en.native en.wanted en.aborted en.probe
      en env₁ a (id, next) ⟨rfl, rfl, rfl, rfl⟩ grow
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal (mode.2.2.2.1.trans ready)
  | _ => exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

private theorem neutral_slice_abort (en : nbe.Engine) (h : nbe.Head) (sp : U32) (a : nbe.V)
    (out : core.result.Result nbe.V nbe.Fail × nbe.Engine)
    (run : (do
      let s ← lift (Array.to_slice (Array.make 1#usize (List.cons a List.nil)))
      let (v, next) ← nbe.Engine.neutral_apply_slice en h sp s
      Result.ok (core.result.Result.Ok v, next)) = Result.ok out) :
    out.2.aborted = en.aborted := by
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, step, done⟩ := bind_eq_ok run
  cases Result.ok_injective done
  exact (Rec.nbe.Engine.neutral_apply_slice.rec_mode en.native en.wanted en.aborted en.probe
    en _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ step).2.2.2.1

private theorem arithmetic_nat_abort {en next : nbe.Engine} {n : num_bigint.biguint.BigUint} {v : nbe.V}
    (run : en.nat n = .ok (v, next)) : next.aborted = en.aborted :=
  (Rec.nbe.Engine.nat.rec_mode en.native en.wanted en.aborted en.probe
    en n (v, next) ⟨rfl, rfl, rfl, rfl⟩ run).2.2.2.1

private theorem l014_cancel_apply_step (own : Option InputId) (x : In Engine.apply.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.apply.index x)
      (members Engine.apply.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  rcases x with ⟨en, f, a⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.apply.index = Engine.apply.member from member_eq% Engine.apply.index] at run
  unfold Engine.apply.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, _, run⟩ := bind_lift_ok run
  cases v with
  | Lam _ _ _ =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
  | Neutral h sp =>
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
    exact .noReads (fun _ => (neutral_slice_abort en h sp a out ret).trans ready) same.symm
  | _ =>
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    exact .noReads (fun _ => (Rec.nbe.Engine.apply_stuck.rec_mode en.native en.wanted en.aborted en.probe
      en f _ out ⟨rfl, rfl, rfl, rfl⟩ ret).2.2.2.1.trans ready) same.symm

private theorem l014_cancel_eval_under_args_mut_step (own : Option InputId)
    (x : In Engine.eval_under_args_mut.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_under_args_mut.index x)
      (members Engine.eval_under_args_mut.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.eval_under_args_mut.index = Engine.eval_under_args_mut.member from
    member_eq% Engine.eval_under_args_mut.index] at run
  rcases x with ⟨en, env₁, pushed, n, body⟩
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2.1) q rest
  unfold Engine.eval_under_args_mut.member at run
  obtain ⟨view, _, run⟩ := bind_lift_ok run
  obtain ⟨bp, mid, read, run⟩ := bind_body_ok run
  refine quiet_read_then_member (packed_eval_no_poll view body) read (member_prefix consumed _ _ run) ?_
  obtain ⟨_, readCut, _⟩ := (packed_eval_no_poll view body).eval_consumed read
  have valid := allReplies_suffix (readCut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  by_cases bound : b = true
  · replace run := (evalWith_dite_pos bound).symm.trans run
    obtain ⟨step, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, step⟩ := bind_eq_ok step
    obtain ⟨_, _, step⟩ := bind_eq_ok step
    apply CancelMemberPost.noReads _ same.symm
    intro _
    split at step
    · obtain ⟨_, _, step⟩ := bind_eq_ok step
      obtain ⟨_, _, step⟩ := bind_eq_ok step
      obtain ⟨_, _, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      exact ready
    · obtain ⟨_, _, step⟩ := bind_eq_ok step
      obtain ⟨_, _, step⟩ := bind_eq_ok step
      obtain ⟨⟨_, _⟩, lookup, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      exact (Rec.nbe.Engine.lookup.rec_mode en.native en.wanted en.aborted en.probe
        en _ _ _ ⟨rfl, rfl, rfl, rfl⟩ lookup).2.2.2.1.trans ready
  replace run := (evalWith_dite_neg bound).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨short, _, run⟩ := bind_lift_ok run
  by_cases root : short = 0#u16
  · replace run := (evalWith_dite_pos root).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact (ih _ _ _ _ _ call).2 valid ready
  replace run := (evalWith_dite_neg root).symm.trans run
  obtain ⟨free, _, run⟩ := bind_lift_ok run
  obtain ⟨s, after, selectRun, finish⟩ := MBody.evalWith_bind_ok run
  suffices post : match s with
    | .inl _ => ∃ used, mid = used ++ after ∧ AllFalsePolls used
    | .inr v => CancelMemberPost (cancelExit (resultFailed v.1) v.2.1) mid after by
    cases s with
    | inr v =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
      cases Result.ok_injective ret
      exact post
    | inl v =>
      obtain ⟨before, cut, quiet⟩ := post
      obtain ⟨_, _, finish⟩ := bind_lift_ok finish
      obtain ⟨iter, _, finish⟩ := bind_lift_ok finish
      obtain ⟨⟨e, env₂⟩, loop, finish⟩ := bind_lift_ok finish
      have mode := Rec.nbe.Engine.eval_under_args_mut_loop.rec_mode en.native en.wanted en.aborted en.probe
        iter { en with t := v.1, s := v.2.1 } v.2.2 _ ⟨rfl, rfl, rfl, rfl⟩ loop
      obtain ⟨⟨r, next⟩, _, call, finish⟩ := bind_call_ok finish
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
      cases Result.ok_injective ret
      have child := ih Engine.eval_memo.index (e, env₂, body, bp) _ _ _ call
      exact cancel_compose_after_false cut quiet child.1
        (child.2 (allReplies_suffix (cut ▸ valid)) (mode.1.2.2.1.trans ready))
  by_cases hasFree : free = true
  · replace selectRun := (evalWith_dite_pos hasFree).symm.trans selectRun
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok selectRun
    cases Result.ok_injective ret
    exact ⟨[], rfl, fun _ h => nomatch h⟩
  replace selectRun := (evalWith_dite_neg hasFree).symm.trans selectRun
  obtain ⟨o, _, selectRun⟩ := bind_lift_ok selectRun
  obtain ⟨⟨t, mask⟩, pos, maskRun, selectRun⟩ := MBody.evalWith_bind_ok selectRun
  have maskCut : ∃ used, mid = used ++ pos ∧ AllFalsePolls used := by
    cases o with
    | some _ =>
      exact ⟨[], (MBody.evalWith_lift_ok maskRun).2.symm, fun _ h => nomatch h⟩
    | none =>
      obtain ⟨allShort, _, maskRun⟩ := bind_lift_ok maskRun
      by_cases all : allShort = true
      · exact ⟨[], (MBody.evalWith_lift_ok ((evalWith_dite_pos all).symm.trans maskRun)).2.symm,
          fun _ h => nomatch h⟩
      replace maskRun := (evalWith_dite_neg all).symm.trans maskRun
      obtain ⟨_, _, maskRead, maskRun⟩ := bind_body_ok maskRun
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok maskRun
      have quiet : (Twin.Body.Kernel.scope_backend.Storage.mask_from_packed en.t.scope bp).ReadsWithin
          (fun site : PureSite => site ≠ .cancelPoll) := by reads_within
      obtain ⟨used, cut, noPoll⟩ := quiet.eval_consumed maskRead
      exact ⟨used, cut, (allFalsePolls_iff_not_hasTruePoll _).mpr (no_true_poll_of_no_poll noPoll)⟩
  obtain ⟨used, cut, quiet⟩ := maskCut
  obtain ⟨s₁, _, step, done⟩ := MBody.evalWith_bind_ok selectRun
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok done
  by_cases prune : (mask != scope_backend.ALL_VARIABLES) = true
  · replace step := (evalWith_dite_pos prune).symm.trans step
    obtain ⟨_, _, step⟩ := bind_lift_ok step
    obtain ⟨_, _, step⟩ := bind_lift_ok step
    obtain ⟨hit, _, step⟩ := bind_lift_ok step
    by_cases cached : hit = true
    · obtain ⟨ret₁, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos cached).symm.trans step)
      cases Result.ok_injective ret₁
      cases Result.ok_injective ret
      exact ⟨used, cut, quiet⟩
    replace step := (evalWith_dite_neg cached).symm.trans step
    obtain ⟨slice, _, step⟩ := bind_lift_ok step
    obtain ⟨⟨r, next⟩, pruned, step⟩ := bind_lift_ok step
    have mode := Rec.nbe.Engine.prune_pushed.rec_mode en.native en.wanted en.aborted en.probe
      { en with t } env₁ slice mask (r, next) ⟨rfl, rfl, rfl, rfl⟩ pruned
    cases r with
    | Ok val =>
      obtain ⟨⟨v, e⟩, _, call, step⟩ := bind_call_ok step
      obtain ⟨ret₁, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective ret₁
      cases Result.ok_injective ret
      have child := ih Engine.eval_memo_keyed.index (next, val, body, bp) _ _ _ call
      exact cancel_compose_after_false cut quiet child.1
        (child.2 (allReplies_suffix (cut ▸ valid)) (mode.2.2.2.1.trans ready))
    | Err _ =>
      obtain ⟨ret₁, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective ret₁
      cases Result.ok_injective ret
      exact cancel_compose_after_false (exit := cancelExit true next) cut quiet ⟨[], rfl⟩
        (.noReads (fun _ => mode.2.2.2.1.trans ready) rfl)
  obtain ⟨ret₁, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg prune).symm.trans step)
  cases Result.ok_injective ret₁
  cases Result.ok_injective ret
  exact ⟨used, cut, quiet⟩

private theorem l014_cancel_checked_type_step (own : Option InputId)
    (x : In Engine.checked_type.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.checked_type.index x)
      (members Engine.checked_type.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.checked_type.index = Engine.checked_type.member from
    member_eq% Engine.checked_type.index] at run
  unfold Engine.checked_type.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached with
  | some _ =>
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) same.symm
  | none =>
    obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
    have post := infer_guard_cancel (child := fun engine => MBody.call
      Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index
      (v, engine)) (fun engine live result stop step =>
      (ih Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index
        (v, engine) q result stop (MBody.evalWith_call_ok step)).2 legal live)
      ready guarded
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    cases r with
    | Err _ =>
      cases Result.ok_injective finish
      exact post
    | Ok _ =>
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      obtain ⟨_, write, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      have frame := Rec.nbe.region.Engine.insert_checked.rec_mode next.native next.wanted next.aborted
        next.probe next _ _ _ ⟨rfl, rfl, rfl, rfl⟩ write
      exact CancelMemberPost.afterSuccess post rfl frame.2.2.1

private theorem l014_cancel_congruent_closure_step (own : Option InputId)
    (x : In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index x)
      (members Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨⟨flag, left, right, depth⟩, en, arg⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2.1) q rest
  rw [show members Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index =
      Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member from
    member_eq% Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index] at run
  unfold Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member at run
  obtain ⟨s, after, pair, finish⟩ := MBody.evalWith_bind_ok run
  by_cases kind : flag = true <;>
    [replace pair := (evalWith_dite_pos kind).symm.trans pair;
     replace pair := (evalWith_dite_neg kind).symm.trans pair]
  all_goals
    obtain ⟨⟨r, first⟩, mid, step, pair⟩ := bind_call_ok pair
    have post : CancelMemberPost (cancelExit (resultFailed r) first) q mid :=
      (ih _ _ _ _ _ step).2 legal ready
    cases r with
    | Err _ =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok pair
      cases Result.ok_injective ret
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
      cases Result.ok_injective ret
      exact post
    | Ok val =>
      obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
      have valid := allReplies_suffix (cut ▸ legal)
      have suffix := member_prefix consumed _ _ pair
      refine cancel_compose_after_false cut (post.false_of_success cut rfl)
        (by obtain ⟨a, ha⟩ := suffix
            obtain ⟨b, hb⟩ := member_prefix consumed _ _ finish
            exact ⟨a ++ b, by rw [ha, hb, List.append_assoc]⟩) ?_
      obtain ⟨⟨r₂, second⟩, pos, step₂, pair⟩ := bind_call_ok pair
      have post₂ : CancelMemberPost (cancelExit (resultFailed r₂) second) mid pos :=
        (ih _ _ _ _ _ step₂).2 valid (post.1 rfl)
      cases r₂ with
      | Err _ =>
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok pair
        cases Result.ok_injective ret
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
        cases Result.ok_injective ret
        exact post₂
      | Ok val₂ =>
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok pair
        cases Result.ok_injective ret
        obtain ⟨_, cut₂⟩ := consumed _ _ _ _ _ step₂
        refine cancel_compose_after_false cut₂ (post₂.false_of_success cut₂ rfl)
          (member_prefix consumed _ _ finish) ?_
        first
        | replace finish := (evalWith_dite_pos kind).symm.trans finish
        | replace finish := (evalWith_dite_neg kind).symm.trans finish
        obtain ⟨⟨_, _, _⟩, _, call, finish⟩ := bind_call_ok finish
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
        cases Result.ok_injective ret
        exact (ih _ _ _ _ _ call).2 (allReplies_suffix (cut₂ ▸ valid)) (post₂.1 rfl)

private theorem l014_cancel_eval_memo_step (own : Option InputId)
    (x : In Engine.eval_memo.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_memo.index x)
      (members Engine.eval_memo.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, env₁, e, p⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.eval_memo.index = Engine.eval_memo.member from
    member_eq% Engine.eval_memo.index] at run
  unfold Engine.eval_memo.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨free, _, run⟩ := bind_lift_ok run
  by_cases localEnv : free = true
  · replace run := (evalWith_dite_pos localEnv).symm.trans run
    obtain ⟨bound, _, run⟩ := bind_lift_ok run
    by_cases nonzero : (bound != 0#u16) = true
    · replace run := (evalWith_dite_pos nonzero).symm.trans run
      exact infer_guard_cancel (en := en) (child := fun engine => MBody.call
        Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
        ((env₁, p), engine)) (fun engine live result stop step =>
        (ih _ _ _ _ _ (MBody.evalWith_call_ok step)).2 legal live) ready run
    replace run := (evalWith_dite_neg nonzero).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨root, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    cases cached with
    | some _ =>
      obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) same.symm
    | none =>
      obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
      have post := infer_guard_cancel (child := fun engine => MBody.call
        Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
        ((root, p), engine)) (fun engine live result stop step =>
        (ih Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
          ((root, p), engine) q result stop (MBody.evalWith_call_ok step)).2 legal live)
        ready guarded
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
      cases r with
      | Err _ =>
        cases Result.ok_injective finish
        exact post
      | Ok _ =>
        obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        split at finish <;> [skip; obtain ⟨_, _, finish⟩ := bind_eq_ok finish] <;>
          cases Result.ok_injective finish <;>
          exact post
  replace run := (evalWith_dite_neg localEnv).symm.trans run
  obtain ⟨⟨key, keyed⟩, mid, keyRun, run⟩ := bind_body_ok run
  refine quiet_read_then_member (fast_key_no_poll _ _ _ _) keyRun (member_prefix consumed _ _ run) ?_
  cases key with
  | Err _ =>
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun impossible => by cases impossible) same.symm
  | Ok val =>
    obtain ⟨_, cut⟩ := body_prefix _ _ keyRun
    exact (ih Engine.eval_memo_keyed.index (keyed, val, e, p) mid out rest
      (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
      ((fast_key_abort_frame keyRun).trans ready)

private theorem l014_cancel_eval_memo_keyed_step (own : Option InputId)
    (x : In Engine.eval_memo_keyed.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_memo_keyed.index x)
      (members Engine.eval_memo_keyed.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, key, e, p⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.eval_memo_keyed.index = Engine.eval_memo_keyed.member from
    member_eq% Engine.eval_memo_keyed.index] at run
  unfold Engine.eval_memo_keyed.member at run
  by_cases trial : key >= en.first_trial_env
  · replace run := (evalWith_dite_pos trial).symm.trans run
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
  replace run := (evalWith_dite_neg trial).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨inside, _, run⟩ := bind_lift_ok run
  by_cases active : inside = true
  · obtain ⟨cached, _, run⟩ := bind_lift_ok ((evalWith_dite_pos active).symm.trans run)
    cases cached
    case some =>
      obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) same.symm
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨binder, _, run⟩ := bind_lift_ok run
    by_cases direct : binder = true
    · obtain ⟨probe, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos direct).symm.trans run)
      have mode : Rec.RecModeFrame.holds en.native en.wanted en.aborted en.probe (α := core.result.Result nbe.V nbe.Fail × nbe.Engine) out := by
        cancel_mode probe
      exact .noReads (fun _ => mode.2.2.2.1.trans ready) same.symm
    replace run := (evalWith_dite_neg direct).symm.trans run
    obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
    have post := infer_guard_cancel (child := fun engine => MBody.call
      Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
      ((key, p), engine)) (fun engine live result stop step =>
      (ih Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
        ((key, p), engine) q result stop (MBody.evalWith_call_ok step)).2 legal live)
      ready guarded
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    cases r with
    | Err _ =>
      cases Result.ok_injective finish
      exact post
    | Ok _ =>
      obtain ⟨_, write, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      have frame := Rec.nbe.region.Engine.insert_eval_region.rec_mode next.native next.wanted
        next.aborted next.probe next _ _ _ ⟨rfl, rfl, rfl, rfl⟩ write
      exact CancelMemberPost.afterSuccess post rfl frame.2.2.1
  replace run := (evalWith_dite_neg active).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨binder, _, run⟩ := bind_lift_ok run
  by_cases direct : binder = true
  · obtain ⟨probe, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos direct).symm.trans run)
    have mode : Rec.RecModeFrame.holds en.native en.wanted en.aborted en.probe (α := core.result.Result nbe.V nbe.Fail × nbe.Engine) out := by
      cancel_mode probe
    exact .noReads (fun _ => mode.2.2.2.1.trans ready) same.symm
  replace run := (evalWith_dite_neg direct).symm.trans run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached with
  | some _ =>
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) same.symm
  | none =>
    obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
    have post := infer_guard_cancel (child := fun engine => MBody.call
      Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
      ((key, p), engine)) (fun engine live result stop step =>
      (ih Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
        ((key, p), engine) q result stop (MBody.evalWith_call_ok step)).2 legal live)
      ready guarded
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    cases r with
    | Err _ =>
      cases Result.ok_injective finish
      exact post
    | Ok _ =>
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact post

private theorem same_closure_live {en next : nbe.Engine} {x y : nbe.V} {answer : Bool}
    {q rest : Cursor pureSignature}
    (run : (Engine.same_closure en x y).eval (Engine.same_closure en x y).entry q =
      .ok ((.Ok answer, next), rest)) : next = en := by
  rw [Engine.same_closure.eq_body] at run
  iterate 4 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨s, branch, run⟩ := body_bind_lift_ok run
  rcases s with ⟨a, e, b, c, f, d⟩ | v
  · by_cases domain : (a != c) = true
    · cases Result.ok_injective (body_lift_ok ((body_dite_pos domain).symm.trans run)).1
      rfl
    replace run := (body_dite_neg domain).symm.trans run
    by_cases body : (b != d) = true
    · cases Result.ok_injective (body_lift_ok ((body_dite_pos body).symm.trans run)).1
      rfl
    replace run := (body_dite_neg body).symm.trans run
    obtain ⟨eq, _, run⟩ := body_bind_lift_ok run
    by_cases same : eq = true
    · cases Result.ok_injective (body_lift_ok ((body_dite_pos same).symm.trans run)).1
      rfl
    replace run := (body_dite_neg same).symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨l, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨r, _, run⟩ := body_bind_lift_ok run
    by_cases diff : (l.subst != r.subst) = true
    · cases Result.ok_injective (body_lift_ok ((body_dite_pos diff).symm.trans run)).1
      rfl
    replace run := (body_dite_neg diff).symm.trans run
    iterate 2
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
    have finish := (body_lift_ok run).1
    split at finish
    · cases Result.ok_injective finish
      rfl
    split at finish
    · cases Result.ok_injective finish
      rfl
    iterate 3 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    obtain ⟨res, _, finish⟩ := bind_eq_ok finish
    cases res with
    | Ok _ =>
      cases Result.ok_injective finish
      rfl
    | Err _ =>
      obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
  · cases Result.ok_injective (body_lift_ok run).1
    split at branch <;> try split at branch
    all_goals cases Result.ok_injective branch
    all_goals rfl

private theorem l014_cancel_congruent_body_step (own : Option InputId)
    (x : In Engine.congruent_body.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.congruent_body.index x)
      (members Engine.congruent_body.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, a, b, budget⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2.1) q rest
  rw [show members Engine.congruent_body.index = Engine.congruent_body.member from
    member_eq% Engine.congruent_body.index] at run
  unfold Engine.congruent_body.member at run
  obtain ⟨eq, _, run⟩ := bind_lift_ok run
  by_cases same : eq = true
  · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos same).symm.trans run)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  replace run := (evalWith_dite_neg same).symm.trans run
  by_cases zero : budget = 0#u32
  · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans run)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  replace run := (evalWith_dite_neg zero).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ step (member_prefix consumed _ _ run) ?_
  · reads_within
  cases r with
  | Err _ =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun impossible => by cases impossible) stop.symm
  | Ok val =>
    have live := same_closure_live step
    subst next
    by_cases yes : val = true
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans run)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    replace run := (evalWith_dite_neg yes).symm.trans run
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal)) ready

private theorem l014_cancel_congruent_step (own : Option InputId)
    (x : In Engine.congruent.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.congruent.index x)
      (members Engine.congruent.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, a, b, budget⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2.1) q rest
  rw [show members Engine.congruent.index = Engine.congruent.member from
    member_eq% Engine.congruent.index] at run
  unfold Engine.congruent.member at run
  obtain ⟨eq, _, run⟩ := bind_lift_ok run
  by_cases same : eq = true
  · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos same).symm.trans run)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  replace run := (evalWith_dite_neg same).symm.trans run
  by_cases zero : budget = 0#u32
  · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans run)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  replace run := (evalWith_dite_neg zero).symm.trans run
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  by_cases cached : hit = true
  · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos cached).symm.trans run)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  replace run := (evalWith_dite_neg cached).symm.trans run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ step (member_prefix consumed _ _ run) ?_
  · reads_within
  cases r with
  | Err _ =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun impossible => by cases impossible) stop.symm
  | Ok val =>
    have live := same_closure_live step
    subst next
    by_cases yes : val = true
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans run)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    replace run := (evalWith_dite_neg yes).symm.trans run
    obtain ⟨miss, _, run⟩ := bind_lift_ok run
    by_cases rejected : miss = true
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos rejected).symm.trans run)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    replace run := (evalWith_dite_neg rejected).symm.trans run
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    obtain ⟨⟨res, final, _⟩, _, call, run⟩ := bind_call_ok run
    have post : CancelMemberPost (cancelExit (resultFailed res) final) mid _ :=
      (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases res with
    | Err _ =>
      cases Result.ok_injective ret
      exact post
    | Ok _ =>
      obtain ⟨_, write, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      have frame := Rec.nbe.region.Engine.record_congruence_region.rec_mode final.native final.wanted
        final.aborted final.probe final _ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ write
      exact CancelMemberPost.afterSuccess post rfl frame.2.2.1

set_option hygiene false in
local macro "checked_child" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed r) next) _ mid :=
    (ih _ _ _ _ _ step).2 legal ready
  cases r
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  case' Ok =>
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
    refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
    have legal := allReplies_suffix (cut ▸ legal)
    have ready : next.aborted = false := post.1 rfl
))

private def CheckedArm (own : Option InputId) (v : nbe.V) (en : nbe.Engine) (val : nbe.Val) : Prop :=
  ∀ vw : nbe.View, nbe.Engine.view en = .ok vw → nbe.View.val vw v = .ok val →
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index (v, en))
      (Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member (v, en))

set_option hygiene false in
local macro "open_checked_arm" : tactic => `(tactic| (
  intro vw observedView observedValue calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member at run
  obtain ⟨view, hvw, run⟩ := bind_lift_ok run
  have same := Result.ok_injective (hvw.symm.trans observedView)
  subst view
  obtain ⟨val, hval, run⟩ := bind_lift_ok run
  cases Result.ok_injective (hval.symm.trans observedValue)
))

set_option hygiene false in
local macro "checked_under_post" : tactic => `(tactic| (
  obtain ⟨⟨res, final⟩, pos, underRun, run⟩ := MBody.evalWith_bind_ok run
  have underCut := member_prefix consumed _ _ underRun
  obtain ⟨⟨arg, fresh⟩, make, underRun⟩ := bind_lift_ok underRun
  have mode := Rec.nbe.Engine.fresh.rec_mode next.native next.wanted next.aborted next.probe
    next next.d _ (arg, fresh) ⟨rfl, rfl, rfl, rfl⟩ make
  obtain ⟨_, _, underRun⟩ := bind_lift_ok underRun
  obtain ⟨⟨r, inner⟩, _, call, underRun⟩ := bind_call_ok underRun
  have innerPost : CancelMemberPost (cancelExit (resultFailed r) inner) mid _ :=
    (ih _ _ _ _ _ call).2 legal (mode.2.2.2.1.trans ready)
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok underRun
  obtain ⟨decr, _, ret⟩ := bind_eq_ok ret
  obtain ⟨failed, _, ret⟩ := bind_eq_ok ret
  have endPost : CancelMemberPost (cancelExit (resultFailed res) final) mid pos := by
    by_cases err : failed = true
    · rw [ite_eq_left err] at ret
      obtain ⟨⟨_, _⟩, failure, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact binder_failure_cancel_post (en := { inner with d := decr }) innerPost failure
    rw [ite_eq_right err] at ret
    cases Result.ok_injective ret
    exact innerPost
))

set_option hygiene false in
local macro "checked_under" : tactic => `(tactic| (
  checked_under_post
  cases res
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact endPost
  case' Ok =>
    obtain ⟨_, cut⟩ := underCut
    refine cancel_compose_after_false cut (endPost.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
))

private theorem checked_arm_Lam (own : Option InputId) (v : nbe.V) (en : nbe.Engine)
    (dom : U32) (scope : nbe.EnvId) (body : U32) :
    CheckedArm own v en (.Lam dom scope body) := by
  open_checked_arm
  checked_child
  checked_child
  checked_child
  checked_under
  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
  rcases out with ⟨rOut, last⟩
  have frame : Rec.RecModeFrame.holds final.native final.wanted final.aborted final.probe
      (rOut, last) := by cancel_mode ret
  exact .noReads (fun _ => frame.2.2.2.1.trans (endPost.1 rfl)) stop.symm

private theorem checked_arm_Pi (own : Option InputId) (v : nbe.V) (en : nbe.Engine)
    (dom : U32) (scope : nbe.EnvId) (body : U32) :
    CheckedArm own v en (.Pi dom scope body) := by
  open_checked_arm
  checked_child
  checked_child
  checked_child
  checked_under
  obtain ⟨⟨_, _⟩, _, imaxRun, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ imaxRun (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
  rcases out with ⟨rOut, last⟩
  have frame : Rec.RecModeFrame.holds final.native final.wanted final.aborted final.probe
      (rOut, last) := by cancel_mode ret
  exact .noReads (fun _ => frame.2.2.2.1.trans (endPost.1 rfl)) stop.symm

private theorem checked_arm_LamType (own : Option InputId) (v : nbe.V) (en : nbe.Engine)
    (dom : nbe.V) (scope : nbe.EnvId) (body : U32) :
    CheckedArm own v en (.LamType dom scope body) := by
  open_checked_arm
  checked_child
  checked_child
  checked_under
  obtain ⟨⟨_, _⟩, _, imaxRun, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ imaxRun (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
  rcases out with ⟨rOut, last⟩
  have frame : Rec.RecModeFrame.holds final.native final.wanted final.aborted final.probe
      (rOut, last) := by cancel_mode ret
  exact .noReads (fun _ => frame.2.2.2.1.trans (endPost.1 rfl)) stop.symm

private theorem l014_cancel_checked_closure_step (own : Option InputId)
    (x : In Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index x)
      (members Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨v, en⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index = Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member from
    member_eq% Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index] at run
  have original := run
  unfold Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member at run
  obtain ⟨vw, hvw, run⟩ := bind_lift_ok run
  obtain ⟨node, hval, run⟩ := bind_lift_ok run
  cases node
  case Neutral | Nat => exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
  case Unused =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact .noReads (fun impossible => by cases impossible) stop.symm
  case Str =>
    rcases out with ⟨r, next⟩
    have step := MBody.evalWith_ofBody_ok (b := Engine.string_type en) run
    refine .quiet ?_ step ?_
    · reads_within
    intro success
    cases r with
    | Err _ => cases success
    | Ok _ => exact (string_ready step).trans ready
  case «Sort» =>
    obtain ⟨allowed, _, allow, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ allow (member_prefix consumed _ _ run) ?_
    · reads_within
    by_cases valid : allowed = true
    · replace run := (evalWith_dite_pos valid).symm.trans run
      obtain ⟨_, cut⟩ := body_prefix _ _ allow
      exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal)) ready
    replace run := (evalWith_dite_neg valid).symm.trans run
    obtain ⟨_, _, err, run⟩ := bind_body_ok run
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    refine .quiet ?_ err (fun impossible => by cases impossible)
    reads_within
  case Lam dom scope body =>
    exact (checked_arm_Lam own v en dom scope body vw hvw hval calls ih q out rest original).2 legal ready
  case Pi dom scope body =>
    exact (checked_arm_Pi own v en dom scope body vw hvw hval calls ih q out rest original).2 legal ready
  case LamType dom scope body =>
    exact (checked_arm_LamType own v en dom scope body vw hvw hval calls ih q out rest original).2 legal ready

private theorem literal_abort_frame {en next : nbe.Engine} {e : U32}
    {value : nbe.V} {q rest : Cursor pureSignature}
    (run : (Engine.literal en e).eval (Engine.literal en e).entry q = .ok ((value, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.literal.eq_body] at run
  obtain ⟨hit, _, _, run⟩ := body_bind_ok run
  cases hit with
  | some _ =>
    cases Result.ok_injective (body_lift_ok run).1
    rfl
  | none =>
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨kind, _, run⟩ := body_bind_lift_ok run
    cases kind
    case' Nat =>
      iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
    all_goals
      obtain ⟨finish, _⟩ := body_lift_ok run
      have mode : Rec.RecModeFrame.holds en.native en.wanted en.aborted en.probe
          (value, next) := by cancel_mode finish
      exact mode.2.2.2.1

private theorem l014_cancel_eval_leaf_step (own : Option InputId)
    (x : In Engine.eval_leaf.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_leaf.index x)
      (members Engine.eval_leaf.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, env₁, e, p⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.eval_leaf.index = Engine.eval_leaf.member from
    member_eq% Engine.eval_leaf.index] at run
  unfold Engine.eval_leaf.member at run
  obtain ⟨kind, _, run⟩ := bind_lift_ok run
  cases kind
  case Free =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
  case Nat | Str =>
    obtain ⟨⟨_, _⟩, _, lit, run⟩ := bind_body_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    refine .quiet ?_ lit (fun _ => (literal_abort_frame lit).trans ready)
    reads_within
  case «Sort» =>
    rcases out with ⟨r, last⟩
    obtain ⟨level, _, run⟩ := bind_lift_ok run
    by_cases zero : level = 0#u32
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans run)
      have mode : Rec.RecModeFrame.holds en.native en.wanted en.aborted en.probe
          (r, last) := by cancel_mode ret
      exact .noReads (fun _ => mode.2.2.2.1.trans ready) stop.symm
    replace run := (evalWith_dite_neg zero).symm.trans run
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨hit, _, run⟩ := bind_lift_ok run
    cases hit with
    | some _ =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    | none =>
      obtain ⟨⟨_, _⟩, _, imp, run⟩ := bind_body_ok run
      refine quiet_read_then_member ?_ imp (member_prefix consumed _ _ run) ?_
      · reads_within
      obtain ⟨⟨_, sub⟩, _, substRun, run⟩ := bind_body_ok run
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
      have mode : Rec.RecModeFrame.holds sub.native sub.wanted sub.aborted sub.probe
          (r, last) := by cancel_mode finish
      have live := (subst_level_abort_frame substRun).trans ((import_level_abort_frame imp).trans ready)
      refine .quiet ?_ substRun (fun _ => mode.2.2.2.1.trans live)
      reads_within
  case Const =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨empty, _, run⟩ := bind_lift_ok run
    by_cases mono : empty = true
    · replace run := (evalWith_dite_pos mono).symm.trans run
      obtain ⟨⟨_, _⟩, _, mk, run⟩ := bind_body_ok run
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      refine .quiet ?_ mk (fun _ => (constant_abort_frame mk).trans ready)
      reads_within
    replace run := (evalWith_dite_neg mono).symm.trans run
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨hit, _, run⟩ := bind_lift_ok run
    cases hit with
    | some _ =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    | none =>
      obtain ⟨⟨_, _⟩, _, imp, run⟩ := bind_body_ok run
      refine quiet_read_then_member (const_levels_quiet _ _) imp (member_prefix consumed _ _ run) ?_
      obtain ⟨⟨_, _⟩, _, sub, run⟩ := bind_body_ok run
      refine quiet_read_then_member (subst_list_quiet _ _ _) sub (member_prefix consumed _ _ run) ?_
      obtain ⟨⟨_, _⟩, _, mk, run⟩ := bind_body_ok run
      refine quiet_read_then_member ?_ mk (member_prefix consumed _ _ run) ?_
      · reads_within
      have live := (constant_abort_frame mk).trans
        ((subst_list_abort_frame sub).trans ((const_levels_abort_frame imp).trans ready))
      obtain ⟨i, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨len, _, run⟩ := bind_lift_ok run
      by_cases base : i < len
      · replace run := (evalWith_dite_pos base).symm.trans run
        obtain ⟨_, _, check, run⟩ := bind_body_ok run
        refine quiet_read_then_member ?_ check (member_prefix consumed _ _ run) ?_
        · reads_within
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
        split at ret
        · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
          split at ret <;> [skip; obtain ⟨_, _, ret⟩ := bind_eq_ok ret] <;>
            cases Result.ok_injective ret <;>
            exact .noReads (fun _ => live) stop.symm
        cases Result.ok_injective ret
        exact .noReads (fun _ => live) stop.symm
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg base).symm.trans run)
      cases Result.ok_injective ret
      exact .noReads (fun _ => live) stop.symm
  all_goals exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

private theorem l014_cancel_local_step (own : Option InputId)
    (x : In Engine.local.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.local.index x)
      (members Engine.local.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, i⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.local.index = Engine.local.member from
    member_eq% Engine.local.index] at run
  unfold Engine.local.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨s, branch, run⟩ := bind_lift_ok run
  cases s with
  | inr ans =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    split at branch <;> try split at branch
    all_goals cases Result.ok_injective branch
    exact .noReads (fun _ => ready) stop.symm
  | inl u =>
    cases u
    obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
    have post : CancelMemberPost (cancelExit (resultFailed r) next) q mid :=
      (ih Engine.make_local.index (en, i) q (r, next) mid step).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r with
    | Err _ =>
      cases Result.ok_injective ret
      exact post
    | Ok _ =>
      rcases out with ⟨answer, last⟩
      have mode : Rec.RecModeFrame.holds next.native next.wanted next.aborted next.probe
          (answer, last) := by cancel_mode ret
      refine ⟨fun _ => mode.2.2.2.1.trans (post.1 rfl), ?_⟩
      intro used cut polled
      exact False.elim ((allFalsePolls_iff_not_hasTruePoll _).mp (post.false_of_success cut rfl) polled)

private theorem l014_cancel_make_local_step (own : Option InputId)
    (x : In Engine.make_local.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.make_local.index x)
      (members Engine.make_local.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, i⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.make_local.index = Engine.make_local.member from
    member_eq% Engine.make_local.index] at run
  unfold Engine.make_local.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨entry, _, run⟩ := bind_lift_ok run
  cases entry with
  | none =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact .noReads (fun impossible => by cases impossible) stop.symm
  | some pair =>
    obtain ⟨hit, mid, lookup, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ lookup (member_prefix consumed _ _ run) ?_
    · reads_within
    cases hit with
    | some _ =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    | none =>
      obtain ⟨_, cut⟩ := body_prefix _ _ lookup
      obtain ⟨⟨r, next⟩, pos, step, run⟩ := bind_call_ok run
      have post : CancelMemberPost (cancelExit (resultFailed r) next) mid pos :=
        (ih Engine.eval.index (en, nbe.ROOT, pair.1) mid (r, next) pos step).2
          (allReplies_suffix (cut ▸ legal)) ready
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases r with
      | Err _ =>
        cases Result.ok_injective ret
        exact post
      | Ok _ =>
        rcases out with ⟨answer, last⟩
        have mode : Rec.RecModeFrame.holds next.native next.wanted next.aborted next.probe
            (answer, last) := by cancel_mode ret
        refine ⟨fun _ => mode.2.2.2.1.trans (post.1 rfl), ?_⟩
        intro used cut polled
        exact False.elim ((allFalsePolls_iff_not_hasTruePoll _).mp (post.false_of_success cut rfl) polled)

private theorem l014_cancel_congruent_step_loop_step (own : Option InputId)
    (x : In Engine.congruent_step_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.congruent_step_loop.index x)
      (members Engine.congruent_step_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨iter, en, tail⟩
  intro legal ready
  change en.aborted = false at ready
  rw [show members Engine.congruent_step_loop.index = Engine.congruent_step_loop.member from
    member_eq% Engine.congruent_step_loop.index] at run
  unfold Engine.congruent_step_loop.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item with
  | none =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  | some _ =>
    iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, next, budget⟩, mid, step, run⟩ := bind_call_ok run
    have post : CancelMemberPost (cancelExit (resultFailed r) next) q mid :=
      (ih _ _ _ _ _ step).2 legal ready
    obtain ⟨s, branch, run⟩ := bind_lift_ok run
    cases r with
    | Err _ =>
      cases Result.ok_injective branch
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact post
    | Ok val =>
      cases val with
      | true =>
        cases Result.ok_injective branch
        obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
        have child := ih _ _ _ _ _ (MBody.evalWith_call_ok run)
        exact cancel_compose_after_false cut (post.false_of_success cut rfl) child.1
          (child.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
      | false =>
        cases Result.ok_injective branch
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective ret
        exact post

private theorem eval_const_head_abort {en next : nbe.Engine} {env₁ : nbe.EnvId}
    {head : U32} {hp : scope_backend.PackedNode} {h : nbe.Head} {q rest : Cursor pureSignature}
    (run : (Engine.eval_const_head en env₁ head hp).eval
      (Engine.eval_const_head en env₁ head hp).entry q = .ok ((h, next), rest)) :
    next.aborted = en.aborted := by
  rw [Engine.eval_const_head.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨empty, _, run⟩ := body_bind_lift_ok run
  by_cases mono : empty = true
  · replace run := (body_dite_pos mono).symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    cases Result.ok_injective (body_lift_ok run).1
    rfl
  replace run := (body_dite_neg mono).symm.trans run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨node, _, run⟩ := body_bind_lift_ok run
  by_cases free : node.subst = nbe.NONE
  · replace run := (body_dite_pos free).symm.trans run
    obtain ⟨⟨_, _⟩, _, imp, run⟩ := body_bind_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    cases Result.ok_injective (body_lift_ok run).1
    exact const_levels_abort_frame imp
  replace run := (body_dite_neg free).symm.trans run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨hit, _, run⟩ := body_bind_lift_ok run
  cases hit with
  | some _ =>
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    cases Result.ok_injective (body_lift_ok run).1
    rfl
  | none =>
    obtain ⟨⟨_, _⟩, _, imp, run⟩ := body_bind_ok run
    obtain ⟨⟨_, _⟩, _, sub, run⟩ := body_bind_ok run
    obtain ⟨i, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨j, _, run⟩ := body_bind_lift_ok run
    by_cases cached : i < j
    · replace run := (body_dite_pos cached).symm.trans run
      obtain ⟨inside, _, run⟩ := body_bind_lift_ok run
      by_cases active : inside = true
      · replace run := (body_dite_pos active).symm.trans run
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, _, run⟩ := body_bind_ok run
        cases Result.ok_injective (body_lift_ok run).1
        exact (subst_list_abort_frame sub).trans (const_levels_abort_frame imp)
      replace run := (body_dite_neg active).symm.trans run
      iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      cases Result.ok_injective (body_lift_ok run).1
      exact (subst_list_abort_frame sub).trans (const_levels_abort_frame imp)
    replace run := (body_dite_neg cached).symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    cases Result.ok_injective (body_lift_ok run).1
    exact (subst_list_abort_frame sub).trans (const_levels_abort_frame imp)

-- Select generated continuations at the unary/spine split and at the constant
-- spine. Only the captures used by the selected body become parameters.
open Lean Meta Elab Term in
local elab "app_tail% " path:str : term => do
  let some e := (← getConstInfo ``Engine.eval_app.member).value? | throwError "missing eval_app body"
  let rec select (e : Expr) (steps : List Char) : MetaM Expr := do
    lambdaTelescope e fun xs body => do
      let body := body.consumeMData
      let part ← match steps with
        | [] => pure body
        | 'b' :: more =>
          unless body.isAppOf ``MBody.bind do throwError "expected eval_app bind"
          select body.appArg! more
        | arm :: more =>
          unless body.isAppOf ``dite do throwError "expected eval_app split, got {body.getAppFn}"
          select (if arm == '+' then body.appFn!.appArg! else body.appArg!) more
      mkLambdaFVars (xs.filter fun x => part.containsFVar x.fvarId!) part
  select e path.getString.toList

private noncomputable def unaryApp := app_tail% "bbbb+"
private noncomputable def spineApp := app_tail% "bbbb-"

private theorem unaryApp_cancel (own : Option InputId)
    (x : In Engine.eval_app.index) (fp : scope_backend.PackedNode) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app.index x)
      (unaryApp x fp) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, env₁, firstF, firstA⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold unaryApp at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨c, _, run⟩ := bind_lift_ok run
  by_cases constant : c = true
  · replace run := (evalWith_dite_pos constant).symm.trans run
    obtain ⟨⟨h, self⟩, _, hd, run⟩ := bind_body_ok run
    have quiet : (Engine.eval_const_head en env₁ firstF fp).ReadsWithin
        (fun site : PureSite => site ≠ .cancelPoll) := by reads_within
    refine quiet_read_then_member quiet hd (member_prefix consumed _ _ run) ?_
    obtain ⟨_, headCut, _⟩ := quiet.eval_consumed hd
    have legal := allReplies_suffix (headCut ▸ legal)
    have ready := (eval_const_head_abort hd).trans ready
    checked_child
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    rcases out with ⟨answer, last⟩
    refine .noReads (fun _ => ?_) stop.symm
    have mode : Rec.RecModeFrame.holds next.native next.wanted next.aborted next.probe
        (answer, last) := by cancel_mode ret
    exact mode.2.2.2.1.trans ready
  replace run := (evalWith_dite_neg constant).symm.trans run
  checked_child
  checked_child
  exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready

private theorem spineApp_cancel (own : Option InputId)
    (x : In Engine.eval_app.index) (fp : scope_backend.PackedNode) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app.index x)
      (spineApp x fp) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, env₁, firstF, firstA⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold spineApp at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pair, _, run⟩ := bind_lift_ok run
  obtain ⟨buf, _, run⟩ := bind_lift_ok run
  obtain ⟨view, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨⟨head, hp, args⟩, back⟩, _, peel, run⟩ := bind_body_ok run
  have quiet : (View.peel_apps_from view pair.1 2#usize buf (alloc.vec.Vec.new U32)).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by reads_within
  refine quiet_read_then_member quiet peel (member_prefix consumed _ _ run) ?_
  obtain ⟨_, peelCut, _⟩ := quiet.eval_consumed peel
  have legal := allReplies_suffix (peelCut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨c, _, run⟩ := bind_lift_ok run
  by_cases constant : c = true
  case neg =>
    replace run := (evalWith_dite_neg constant).symm.trans run
    checked_child
    obtain ⟨s, _, loop, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ loop).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases s <;> cases Result.ok_injective ret <;> exact post
  replace run := (evalWith_dite_pos constant).symm.trans run
  obtain ⟨⟨h, self⟩, start, hd, run⟩ := bind_body_ok run
  have quiet : (Engine.eval_const_head en env₁ head hp).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by reads_within
  refine quiet_read_then_member quiet hd (member_prefix consumed _ _ run) ?_
  obtain ⟨_, headCut, _⟩ := quiet.eval_consumed hd
  have legal := allReplies_suffix (headCut ▸ legal)
  have ready := (eval_const_head_abort hd).trans ready
  by_cases small : args.len ≤ 4#usize
  · exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos small).symm.trans run))).2 legal ready
  replace run := (evalWith_dite_neg small).symm.trans run
  by_cases fits : args.len ≤ nbe.SPINE
  · exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos fits).symm.trans run))).2 legal ready
  exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_neg fits).symm.trans run))).2 legal ready

private theorem l014_cancel_eval_app_step (own : Option InputId)
    (x : In Engine.eval_app.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app.index x)
      (members Engine.eval_app.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, env₁, firstF, firstA⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.eval_app.index = Engine.eval_app.member from
    member_eq% Engine.eval_app.index] at run
  unfold Engine.eval_app.member at run
  obtain ⟨vw, _, run⟩ := bind_lift_ok run
  obtain ⟨fp, _, read, run⟩ := bind_body_ok run
  refine quiet_read_then_member (packed_eval_no_poll vw firstF) read (member_prefix consumed _ _ run) ?_
  obtain ⟨_, cut, _⟩ := (packed_eval_no_poll vw firstF).eval_consumed read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  by_cases single : b = true
  · exact (unaryApp_cancel own (en, env₁, firstF, firstA) fp calls ih _ out rest
      ((evalWith_dite_pos single).symm.trans run)).2 legal ready
  exact (spineApp_cancel own (en, env₁, firstF, firstA) fp calls ih _ out rest
    ((evalWith_dite_neg single).symm.trans run)).2 legal ready

private theorem never_zero_success_frame {en next : nbe.Engine} {n : U32}
    {b : Bool} {q rest : Cursor pureSignature}
    (run : (Engine.never_zero en n).eval (Engine.never_zero en n).entry q = .ok ((.Ok b, next), rest)) :
    next = en := by
  rw [Engine.never_zero.eq_body] at run
  obtain ⟨⟨r, first⟩, _, decl, run⟩ := body_bind_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok d =>
    have same := decl_success_frame decl
    subst first
    dsimp only at run
    cases kind : d.kind <;> rw [kind] at run
    case Inductive =>
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
    all_goals exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm

-- The projection continuation receives either the original value or the
-- weak head normal form of the expanded string.
open Lean Meta Elab Term in
local elab "try_project_resume_body" : term => do
  let some e := (← getConstInfo ``Engine.try_project.member).value? | throwError "missing try_project body"
  let rec tail (e : Expr) (n : Nat) : MetaM Expr := do
    let n + 1 := n | return e
    lambdaTelescope e fun xs body => do
      let body := body.consumeMData
      unless body.isAppOf ``MBody.bind do throwError "expected try_project bind"
      let part ← tail body.appArg! n
      mkLambdaFVars (xs.filter fun x => part.containsFVar x.fvarId!) part
  tail e 3

private noncomputable def tryProjectResume := try_project_resume_body

private theorem try_project_resume_cancel (own : Option InputId) (x : In Engine.try_project.index)
    (en : nbe.Engine) (v : nbe.V) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.try_project.index (en, v, x.2.2))
      (tryProjectResume x (.inl (en, v))) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold tryProjectResume at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨val, observed, run⟩ := bind_lift_ok run
  cases val
  case Neutral head sp =>
    obtain ⟨s3, mid3, opStep, run⟩ := MBody.evalWith_bind_ok run
    have hop : CancelMemberPost (s3.elim (fun _ => cancelExit false en)
        (fun p => cancelExit (resultFailed p.1) p.2)) q mid3 := by
      by_cases hco : x.2.2.2.2 = true
      case neg =>
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hco).symm.trans opStep)
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
      have opStep := (evalWith_dite_pos hco).symm.trans opStep
      cases head with
      | Const cn cl cls =>
        obtain ⟨s4, mid4, clsStep, opStep⟩ := MBody.evalWith_bind_ok opStep
        have hcls : CancelMemberPost (s4.elim (fun _ => cancelExit false en)
            (fun p => cancelExit (resultFailed p.1) p.2)) q mid4 := by
          cases cls
          case Opaque =>
            obtain ⟨⟨rd, first⟩, _, decl, clsStep⟩ := bind_body_ok clsStep
            refine quiet_read_then_member ?_ decl (member_prefix consumed _ _ clsStep) ?_
            · reads_within
            cases rd with
            | Err _ =>
              obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok clsStep
              cases Result.ok_injective ret
              exact .noReads (fun h => by cases h) stop.symm
            | Ok _ =>
              have same := decl_success_frame decl
              subst first
              obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok clsStep
              cases Result.ok_injective ret
              exact .noReads (fun _ => ready) stop.symm
          all_goals
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok clsStep
            cases Result.ok_injective ret
            exact .noReads (fun _ => ready) stop.symm
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok opStep
        cases s4 <;> cases Result.ok_injective ret <;> exact hcls
      | _ =>
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok opStep
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
    cases s3
    case inr =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact hop
    case inl head1 =>
      obtain ⟨_, cut⟩ := member_prefix consumed _ _ opStep
      refine cancel_compose_after_false cut (hop.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
      have legal := allReplies_suffix (cut ▸ legal)
      cases head1
      case Const c _ cls =>
        cases cls
        case Constructor =>
          obtain ⟨⟨r, next⟩, _, decl, run⟩ := bind_body_ok run
          refine quiet_read_then_member ?_ decl (member_prefix consumed _ _ run) ?_
          · reads_within
          obtain ⟨_, cut⟩ := body_prefix _ _ decl
          have legal := allReplies_suffix (cut ▸ legal)
          cases r with
          | Err _ =>
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
            cases Result.ok_injective ret
            exact .noReads (fun h => by cases h) stop.symm
          | Ok d =>
            have same := decl_success_frame decl
            subst next
            dsimp only at run
            cases kind : d.kind <;> rw [kind] at run
            case Constructor induct params fields =>
              by_cases family : induct = x.2.2.1
              · replace run := (evalWith_dite_pos family).symm.trans run
                obtain ⟨i, _, run⟩ := bind_lift_ok run
                by_cases field : i < fields
                · replace run := (evalWith_dite_pos field).symm.trans run
                  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
                  obtain ⟨len, _, run⟩ := bind_lift_ok run
                  obtain ⟨arity, _, run⟩ := bind_lift_ok run
                  by_cases full : len = arity
                  · replace run := (evalWith_dite_pos full).symm.trans run
                    obtain ⟨⟨r, fresh⟩, _, nz, run⟩ := bind_body_ok run
                    refine quiet_read_then_member ?_ nz (member_prefix consumed _ _ run) ?_
                    · reads_within
                    cases r with
                    | Err _ =>
                      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
                      cases Result.ok_injective ret
                      exact .noReads (fun h => by cases h) stop.symm
                    | Ok b =>
                      have same := never_zero_success_frame nz
                      subst fresh
                      obtain ⟨_, cut⟩ := body_prefix _ _ nz
                      have legal := allReplies_suffix (cut ▸ legal)
                      by_cases skip : b = true
                      · replace run := (evalWith_dite_pos skip).symm.trans run
                        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
                        iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
                        cases Result.ok_injective ret
                        exact .noReads (fun _ => ready) stop.symm
                      replace run := (evalWith_dite_neg skip).symm.trans run
                      checked_child
                      checked_child
                      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
                      iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
                      cases Result.ok_injective ret
                      exact .noReads (fun _ => ready) stop.symm
                  · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg full).symm.trans run)
                    cases Result.ok_injective ret
                    exact .noReads (fun _ => ready) stop.symm
                · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg field).symm.trans run)
                  cases Result.ok_injective ret
                  exact .noReads (fun _ => ready) stop.symm
              · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg family).symm.trans run)
                cases Result.ok_injective ret
                exact .noReads (fun _ => ready) stop.symm
            all_goals
              obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
              cases Result.ok_injective ret
              exact .noReads (fun _ => ready) stop.symm
        all_goals
          obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
          cases Result.ok_injective ret
          exact .noReads (fun _ => ready) stop.symm
      all_goals
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
  all_goals
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨v5, _, ret⟩ := bind_eq_ok ret
    cases v5 with
    | LamType _ _ _ | Unused =>
      obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact .noReads (fun h => by cases h) stop.symm
    | _ =>
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm

private theorem l014_cancel_try_project_step (own : Option InputId)
    (x : In Engine.try_project.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.try_project.index x)
      (members Engine.try_project.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, s, n, i, checkOpaque⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.try_project.index = Engine.try_project.member from
    member_eq% Engine.try_project.index] at run
  unfold Engine.try_project.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨val, observed, run⟩ := bind_lift_ok run
  obtain ⟨route, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  cases val
  case Str =>
    obtain ⟨⟨r, next⟩, pos, expand, step⟩ := bind_call_ok step
    have post : CancelMemberPost (cancelExit (resultFailed r) next) q pos :=
      (ih _ _ _ _ _ expand).2 legal ready
    cases r with
    | Err _ =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective ret
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
      cases Result.ok_injective ret
      exact post
    | Ok value =>
      obtain ⟨_, pre⟩ := consumed _ _ _ _ _ expand
      have valid := allReplies_suffix (pre ▸ legal)
      have live : next.aborted = false := post.1 rfl
      cases value with
      | none =>
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
        cases Result.ok_injective ret
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
        cases Result.ok_injective ret
        exact post
      | some _ =>
        obtain ⟨⟨r, last⟩, _, whnf, step⟩ := bind_call_ok step
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
        have tail : CancelMemberPost (cancelExit (resultFailed r) last) pos mid :=
          (ih _ _ _ _ _ whnf).2 valid live
        obtain ⟨u, cut⟩ := consumed _ _ _ _ _ whnf
        obtain ⟨w, endCut⟩ := member_prefix consumed _ _ finish
        refine cancel_compose_after_false pre (post.false_of_success pre rfl)
          ⟨u ++ w, by rw [cut, endCut, List.append_assoc]⟩ ?_
        cases r with
        | Err _ =>
          cases Result.ok_injective ret
          obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
          cases Result.ok_injective ret
          exact tail
        | Ok v =>
          cases Result.ok_injective ret
          exact cancel_compose_after_false cut (tail.false_of_success cut rfl) ⟨w, endCut⟩
            ((try_project_resume_cancel own (en, s, n, i, checkOpaque) last v calls ih mid out rest finish).2
              (allReplies_suffix (cut ▸ valid)) (tail.1 rfl))
  all_goals
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective ret
    exact (try_project_resume_cancel own (en, s, n, i, checkOpaque) en s calls ih _ out rest finish).2 legal ready

private theorem l014_cancel_project_step (own : Option InputId)
    (x : In Engine.project.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.project.index x)
      (members Engine.project.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, s, n, i⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.project.index = Engine.project.member from
    member_eq% Engine.project.index] at run
  unfold Engine.project.member at run
  obtain ⟨⟨r, next⟩, mid, call, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed r) next) q mid :=
    (ih Engine.try_project.index (en, s, n, i, false) q (r, next) mid call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r with
  | Err _ =>
    cases Result.ok_injective ret
    exact post
  | Ok opt =>
    cases opt with
    | some _ =>
      cases Result.ok_injective ret
      exact post
    | none =>
      obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact post.afterSuccess rfl
        (Rec.nbe.Engine.neutral_proj.rec_mode next.native next.wanted next.aborted next.probe
          next s n i _ ⟨rfl, rfl, rfl, rfl⟩ mk).2.2.2.1

private theorem l014_cancel_step_proj_step (own : Option InputId)
    (x : In Engine.step_proj.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.step_proj.index x)
      (members Engine.step_proj.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, n, i, s, sp⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.step_proj.index = Engine.step_proj.member from
    member_eq% Engine.step_proj.index] at run
  unfold Engine.step_proj.member at run
  checked_child
  rename_i val _
  obtain ⟨same, _, run⟩ := bind_lift_ok run
  obtain ⟨s1, pos1, opBranch, run⟩ := MBody.evalWith_bind_ok run
  have hs1 : CancelMemberPost (s1.elim (cancelExit false)
      (fun p => cancelExit (resultFailed p.1) p.2)) mid pos1 := by
    by_cases hsame : same = true
    case neg =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hsame).symm.trans opBranch)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    have opBranch := (evalWith_dite_pos hsame).symm.trans opBranch
    obtain ⟨_, _, opBranch⟩ := bind_lift_ok opBranch
    obtain ⟨v1, _, opBranch⟩ := bind_lift_ok opBranch
    cases v1 with
    | Str _ =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok opBranch
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    | Neutral h _ =>
      cases h with
      | Const cn _ cls =>
        cases cls with
        | Opaque =>
          obtain ⟨⟨rd, first⟩, _, decl, opBranch⟩ := bind_body_ok opBranch
          refine quiet_read_then_member ?_ decl (member_prefix consumed _ _ opBranch) ?_
          · reads_within
          cases rd with
          | Err _ =>
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok opBranch
            cases Result.ok_injective ret
            exact .noReads (fun h => by cases h) stop.symm
          | Ok _ =>
            have eq := decl_success_frame decl
            subst first
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok opBranch
            cases Result.ok_injective ret
            exact .noReads (fun _ => ready) stop.symm
        | _ =>
          obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok opBranch
          cases Result.ok_injective ret
          exact .noReads (fun _ => ready) stop.symm
      | _ =>
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok opBranch
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
    | _ =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok opBranch
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
  cases s1
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact hs1
  case inl self2 =>
    obtain ⟨_, cut⟩ := member_prefix consumed _ _ opBranch
    refine cancel_compose_after_false cut (hs1.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
    have legal := allReplies_suffix (cut ▸ legal)
    have ready : self2.aborted = false := hs1.1 rfl
    obtain ⟨⟨r1, self3⟩, pos2, tpCall, run⟩ := bind_call_ok run
    have tpPost : CancelMemberPost (cancelExit (resultFailed r1) self3) pos1 pos2 :=
      (ih Engine.try_project.index (self2, val, n, i, true) pos1 (r1, self3) pos2 tpCall).2 legal ready
    cases r1 with
    | Err _ =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact tpPost
    | Ok opt =>
      cases opt with
      | none =>
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective ret
        exact tpPost
      | some field =>
        obtain ⟨_, cut2⟩ := consumed _ _ _ _ _ tpCall
        refine cancel_compose_after_false cut2 (tpPost.false_of_success cut2 rfl) (member_prefix consumed _ _ run) ?_
        obtain ⟨⟨r2, self4⟩, _, apCall, run⟩ := bind_call_ok run
        have apPost := (ih Engine.apply_spine.index (self3, field, sp) pos2 (r2, self4) _ apCall).2
          (allReplies_suffix (cut2 ▸ legal)) (tpPost.1 rfl)
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
        obtain ⟨_, mapRun, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        unfold core.result.Result.map at mapRun
        cases r2 with
        | Err _ => cases Result.ok_injective mapRun; exact apPost
        | Ok _ => obtain ⟨_, _, mapRun⟩ := bind_eq_ok mapRun; cases Result.ok_injective mapRun; exact apPost

private theorem l014_cancel_infer_for_conv_step (own : Option InputId)
    (x : In Engine.infer_for_conv.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_for_conv.index x)
      (members Engine.infer_for_conv.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.infer_for_conv.index = Engine.infer_for_conv.member from
    member_eq% Engine.infer_for_conv.index] at run
  unfold Engine.infer_for_conv.member at run
  obtain ⟨⟨r, next⟩, mid, call, run⟩ := bind_call_ok run
  have post := (ih Engine.value_type.index (en, v) q (r, next) mid call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r <;> cases Result.ok_injective ret <;> exact post

private theorem string_parts_success_frame {en next : nbe.Engine} {q rest : Cursor pureSignature}
    {parts : U32 × U32 × U32 × U32 × U32}
    (run : (Engine.string_parts en).eval (Engine.string_parts en).entry q =
      .ok ((.Ok parts, next), rest)) : next = en := by
  rw [Engine.string_parts.eq_body] at run
  iterate 5
    obtain ⟨⟨r, found⟩, _, known, run⟩ := body_bind_ok run
    cases r
    case Err => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    have same := known_success_frame known
    subst found
  exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm

set_option hygiene false in
local macro "string_parts_child" : tactic => `(tactic| (
  obtain ⟨⟨r, found⟩, mid, step, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ step (member_prefix consumed _ _ run) ?_
  · reads_within
  cases r
  case Err =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun h => by cases h) stop.symm
  case' Ok =>
    have same := string_parts_success_frame step
    subst found
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    have legal := allReplies_suffix (cut ▸ legal)
))

set_option hygiene false in
local macro "string_named_child" : tactic => `(tactic| (
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨_, next⟩, _, named, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ named (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ named
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := (named_abort_frame named).trans ready
))

private theorem l014_cancel_string_list_loop_step (own : Option InputId)
    (x : In Engine.string_list_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.string_list_loop.index x)
      (members Engine.string_list_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, chars, ofNat, list, cons, i⟩
  intro legal ready
  change en.aborted = false at ready
  rw [show members Engine.string_list_loop.index = Engine.string_list_loop.member from
    member_eq% Engine.string_list_loop.index] at run
  unfold Engine.string_list_loop.member at run
  by_cases more : i > 0#usize
  · replace run := (evalWith_dite_pos more).symm.trans run
    iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨v, fresh⟩, mk, run⟩ := bind_lift_ok run
    have ready := (arithmetic_nat_abort mk).trans ready
    checked_child
    checked_child
    checked_child
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)
  cases Result.ok_injective ret
  exact .noReads (fun _ => ready) stop.symm

private theorem l014_cancel_string_list_step (own : Option InputId)
    (x : In Engine.string_list.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.string_list.index x)
      (members Engine.string_list.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, s⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.string_list.index = Engine.string_list.member from
    member_eq% Engine.string_list.index] at run
  unfold Engine.string_list.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨value, _, run⟩ := bind_lift_ok run
  cases value
  case Str =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, literal, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ literal (member_prefix consumed _ _ run) ?_
    · reads_within
    obtain ⟨_, cut⟩ := body_prefix _ _ literal
    have legal := allReplies_suffix (cut ▸ legal)
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    string_parts_child
    iterate 4 string_named_child
    checked_child
    checked_child
    obtain ⟨result, _, loop, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ loop).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases result <;> cases Result.ok_injective ret <;> exact post
  all_goals exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

private theorem l014_cancel_string_constructor_step (own : Option InputId)
    (x : In Engine.string_constructor.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.string_constructor.index x)
      (members Engine.string_constructor.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, s⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.string_constructor.index = Engine.string_constructor.member from
    member_eq% Engine.string_constructor.index] at run
  unfold Engine.string_constructor.member at run
  obtain ⟨⟨supported, first⟩, _, step, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ step (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have same := string_expansion_abort_frame step
  have ready := same.trans ready
  by_cases allowed : supported = true
  case neg =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg allowed).symm.trans run)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  replace run := (evalWith_dite_pos allowed).symm.trans run
  checked_child
  string_parts_child
  string_named_child
  obtain ⟨⟨r, last⟩, _, applyRun, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ applyRun).2 legal ready
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  obtain ⟨_, mapRun, finish⟩ := bind_eq_ok finish
  cases Result.ok_injective finish
  unfold core.result.Result.map at mapRun
  cases r with
  | Err _ =>
    cases Result.ok_injective mapRun
    exact post
  | Ok _ =>
    obtain ⟨_, _, mapRun⟩ := bind_eq_ok mapRun
    cases Result.ok_injective mapRun
    exact post

-- A buffered neutral spine evaluates one argument at a time. The final
-- buffer conversion and neutral application are pure.
local macro "cancel_buffered_spine " input:ident " via " callee:ident " writes " writes:num : tactic =>
  `(tactic| (
    rcases ($input) with ⟨en, _, _, _, _, _, _, _, _, _, _, i, _tail⟩
    intro calls ih q out rest run
    have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro legal ready
    change en.aborted = false at ready
    change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
    by_cases more : i > 0#usize
    · replace run := (evalWith_dite_pos more).symm.trans run
      iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
      have post : CancelMemberPost (cancelExit (resultFailed r) next) q mid :=
        (ih _ _ _ _ _ step).2 legal ready
      cases r with
      | Err _ =>
        obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
        subst mid
        cases Result.ok_injective ret
        exact post
      | Ok _ =>
        obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
        iterate $writes obtain ⟨_, _, run⟩ := bind_lift_ok run
        have tail := ih $callee _ _ _ _ (MBody.evalWith_call_ok run)
        exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
          (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
    obtain ⟨finish, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)
    rcases out with ⟨r, last⟩
    have mode : Rec.RecModeFrame.holds en.native en.wanted en.aborted en.probe
        (r, last) := by cancel_mode finish
    exact .noReads (fun _ => mode.2.2.2.1.trans ready) stop.symm))

private theorem l014_cancel_eval_app_loop3_loop0_step (own : Option InputId)
    (x : In Engine.eval_app_loop3_loop0.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app_loop3_loop0.index x)
      (members Engine.eval_app_loop3_loop0.index x) := by
  rw [show members Engine.eval_app_loop3_loop0.index = Engine.eval_app_loop3_loop0.member from
    member_eq% Engine.eval_app_loop3_loop0.index]
  unfold Engine.eval_app_loop3_loop0.member
  cancel_buffered_spine x via Engine.eval_app_loop3_loop0.index writes 2

private theorem l014_cancel_eval_app_loop3_loop1_step (own : Option InputId)
    (x : In Engine.eval_app_loop3_loop1.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app_loop3_loop1.index x)
      (members Engine.eval_app_loop3_loop1.index x) := by
  rw [show members Engine.eval_app_loop3_loop1.index = Engine.eval_app_loop3_loop1.member from
    member_eq% Engine.eval_app_loop3_loop1.index]
  unfold Engine.eval_app_loop3_loop1.member
  cancel_buffered_spine x via Engine.eval_app_loop3_loop1.index writes 2

private theorem l014_cancel_eval_app_loop3_loop2_step (own : Option InputId)
    (x : In Engine.eval_app_loop3_loop2.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app_loop3_loop2.index x)
      (members Engine.eval_app_loop3_loop2.index x) := by
  rw [show members Engine.eval_app_loop3_loop2.index = Engine.eval_app_loop3_loop2.member from
    member_eq% Engine.eval_app_loop3_loop2.index]
  unfold Engine.eval_app_loop3_loop2.member
  cancel_buffered_spine x via Engine.eval_app_loop3_loop2.index writes 1

private def memberRouteExit {α : Type}
    (route : (nbe.Engine × α) ⊕ (core.result.Result nbe.V nbe.Fail × nbe.Engine)) :
    CancelMemberExit :=
  match route with
  | .inl p => cancelExit false p.1
  | .inr p => cancelExit (resultFailed p.1) p.2

set_option hygiene false in
local macro "reject_lifted_error" : tactic => `(tactic| (
  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
  obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact .noReads (fun h => by cases h) stop.symm))

set_option hygiene false in
local macro "continue_member_route" : tactic => `(tactic| (
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ guardRun
  cases route
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact guardPost
  case' inl =>
    refine cancel_compose_after_false cut (guardPost.false_of_success cut rfl)
      (member_prefix consumed _ _ run) ?_
    have legal := allReplies_suffix (cut ▸ legal)
    have ready := guardPost.1 rfl))

set_option hygiene false in
local macro "projection_flag " flag:term " on " engine:ident " from " branch:ident : tactic =>
  `(tactic| (
    by_cases flagged : $flag = true
    · replace $branch := (evalWith_dite_pos flagged).symm.trans $branch
      by_cases allowed : ($engine).unsafe_ = true
      · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos allowed).symm.trans $branch)
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
      replace $branch := (evalWith_dite_neg allowed).symm.trans $branch
      obtain ⟨_, _, step⟩ := bind_lift_ok $branch
      obtain ⟨_, _, read, step⟩ := bind_body_ok step
      refine quiet_read_then_member ?_ read (member_prefix consumed _ _ step) ?_
      · reads_within
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok step
      iterate 4 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact .noReads (fun h => by cases h) stop.symm
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg flagged).symm.trans $branch)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm))

open Lean Meta in
private def cancelContinuation (body : Expr) (path : List (Name × Nat)) : MetaM Expr := do
  let rec select (e : Expr) (steps : List (Name × Nat)) : MetaM Expr := do
    lambdaTelescope e fun xs body => do
      let body := body.consumeMData
      let pair :: steps := steps | return (← mkLambdaFVars xs body)
      unless body.isAppOf pair.1 do throwError "expected {pair.1}, got {body.getAppFn}"
      let part ← select (body.getAppArgs[body.getAppNumArgs - 1 - pair.2]!) steps
      mkLambdaFVars (xs.filter fun x => part.containsFVar x.fvarId!) part
  select body path

-- Select the continuation after declaration safety has been checked.
open Lean Meta Elab Term in
local elab "projection_resume_body" : term => do
  let some e := (← getConstInfo ``Engine.projection_type.member).value? | throwError "missing projection body"
  let step := (``MBody.bind, 0)
  let success := (``core.result.Result.casesOn, 1)
  cancelContinuation e ([step, success, step, step, (``nbe.Val.casesOn, 7), (``nbe.Head.casesOn, 0),
    (``dite, 0), step, success, step])

private noncomputable def projectionResume := projection_resume_body

private theorem projection_resume_cancel (own : Option InputId) (x : In Engine.projection_type.index)
    (a : core.result.Result nbe.V nbe.Fail × nbe.Engine) (val : nbe.V)
    (sp sn : U32) (ls : nbe.List) (info : nbe.Engine × env.Decl) :
    MBodySpec (L014CancelSpec own)
      (L014CancelSpec own Engine.projection_type.index (info.1, x.2))
      (projectionResume x a val sp sn ls (.inl info)) := by
  intro calls ih afterSafety out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change info.1.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) afterSafety rest
  unfold projectionResume at run
  rcases x with ⟨en, s, st, n, i, ck⟩
  cases kind : info.2.kind <;> dsimp only at run <;> rw [kind] at run
  case Inductive params indices ctors b b1 ix v result last =>
    by_cases indexed : (indices != 0#usize) = true
    · replace run := (evalWith_dite_pos indexed).symm.trans run
      reject_lifted_error
    replace run := (evalWith_dite_neg indexed).symm.trans run
    by_cases many : (ctors.len != 1#usize) = true
    · replace run := (evalWith_dite_pos many).symm.trans run
      reject_lifted_error
    replace run := (evalWith_dite_neg many).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨len, _, run⟩ := bind_lift_ok run
    by_cases bad : (len != params) = true
    · replace run := (evalWith_dite_pos bad).symm.trans run
      reject_lifted_error
    replace run := (evalWith_dite_neg bad).symm.trans run
    obtain ⟨route, mid, guardRun, run⟩ := MBody.evalWith_bind_ok run
    have guardPost : CancelMemberPost (memberRouteExit route) afterSafety mid := by
      by_cases check : ck = true
      · replace guardRun := (evalWith_dite_pos check).symm.trans guardRun
        obtain ⟨zero, _, level, guardRun⟩ := bind_body_ok guardRun
        refine quiet_read_then_member ?_ level (member_prefix consumed _ _ guardRun) ?_
        · reads_within
        obtain ⟨_, cut⟩ := body_prefix _ _ level
        have legal := allReplies_suffix (cut ▸ legal)
        obtain ⟨choice, _, step, guardRun⟩ := MBody.evalWith_bind_ok guardRun
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok guardRun
        have same : choice = route := by cases choice <;> exact Result.ok_injective ret
        subst route
        by_cases prop : zero = true
        · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos prop).symm.trans step)
          cases Result.ok_injective ret
          exact .noReads (fun _ => ready) stop.symm
        replace step := (evalWith_dite_neg prop).symm.trans step
        obtain ⟨⟨r, _⟩, _, call, step⟩ := bind_call_ok step
        have post := (ih _ _ _ _ _ call).2 legal ready
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
        cases r <;> cases Result.ok_injective ret <;> exact post
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    continue_member_route
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    checked_child
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨result, _, loop, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ loop).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases result <;> cases Result.ok_injective ret <;> exact post
  all_goals reject_lifted_error

private theorem l014_cancel_projection_type_step (own : Option InputId)
    (x : In Engine.projection_type.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.projection_type.index x)
      (members Engine.projection_type.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, s, st, n, i, ck⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.projection_type.index = Engine.projection_type.member from
    member_eq% Engine.projection_type.index] at run
  unfold Engine.projection_type.member at run
  checked_child
  rename_i val _
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨value, _, run⟩ := bind_lift_ok run
  cases value with
  | Neutral head sp =>
    cases head with
    | Const sn ls cls =>
      by_cases mismatch : (sn != n) = true
      · replace run := (evalWith_dite_pos mismatch).symm.trans run
        reject_lifted_error
      replace run := (evalWith_dite_neg mismatch).symm.trans run
      obtain ⟨⟨r, found⟩, afterDecl, decl, run⟩ := bind_body_ok run
      refine quiet_read_then_member ?_ decl (member_prefix consumed _ _ run) ?_
      · reads_within
      cases r
      case Err =>
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective ret
        exact .noReads (fun h => by cases h) stop.symm
      rename_i d
      have same := decl_success_frame decl
      subst found
      obtain ⟨_, cut⟩ := body_prefix _ _ decl
      have legal := allReplies_suffix (cut ▸ legal)
      obtain ⟨route, afterSafety, guardRun, run⟩ := MBody.evalWith_bind_ok run
      have guardPost : CancelMemberPost (memberRouteExit route) afterDecl afterSafety := by
        by_cases check : ck = true
        · replace guardRun := (evalWith_dite_pos check).symm.trans guardRun
          obtain ⟨first, after, safety, guardRun⟩ := MBody.evalWith_bind_ok guardRun
          have safetyPost : CancelMemberPost (match first with
              | .inl e => cancelExit false e
              | .inr p => cancelExit (resultFailed p.1) p.2) afterDecl after := by
            projection_flag d.unsafe_ on next from safety
          cases first with
          | inr _ =>
            obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok guardRun
            cases Result.ok_injective ret
            exact safetyPost
          | inl e =>
            obtain ⟨_, cut⟩ := member_prefix consumed _ _ safety
            refine cancel_compose_after_false cut (safetyPost.false_of_success cut rfl)
              (member_prefix consumed _ _ guardRun) ?_
            have ready := safetyPost.1 rfl
            projection_flag d.partial on e from guardRun
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
      continue_member_route
      rename_i info
      exact (projection_resume_cancel own (en, s, st, n, i, ck) (.Ok val, next)
        val sp sn ls info calls ih _ _ _ run).2 legal ready
    | _ => reject_lifted_error
  | _ => reject_lifted_error

open Lean Meta Elab Term in
local elab "compound_kind_body" : term => do
  let some e := (← getConstInfo ``Engine.infer_compound.member).value? | throwError "missing infer_compound body"
  let body := e.bindingBody!.consumeMData
  unless body.isAppOf ``MBody.bind do throwError "expected kind lookup"
  return e.updateLambdaE! e.bindingDomain! body.appArg!

private noncomputable def compoundKind :
    In Engine.infer_compound.index → scope_backend.PackedKind →
      MBody pureSignature _ In Out (Out Engine.infer_compound.index) := compound_kind_body

private def CompoundArm (own : Option InputId) (kind : scope_backend.PackedKind) : Prop :=
  ∀ x : In Engine.infer_compound.index,
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound.index x)
      (compoundKind x kind)

set_option hygiene false in
local macro "open_compound" : tactic => `(tactic| (
  intro x calls ih q out rest run
  rcases x with ⟨en, ck, env₁, e, p⟩
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold compoundKind at run))

set_option hygiene false in
local macro "compound_extra" : tactic => `(tactic| (
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, live, extra, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ extra (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ extra
  have legal := allReplies_suffix (cut ▸ legal)
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run))

private theorem compound_proj_cancel (own : Option InputId) : CompoundArm own .Proj := by
  open_compound
  compound_extra
  checked_child
  checked_child
  obtain ⟨⟨r, last⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed r) last) _ mid :=
    (ih _ _ _ _ _ step).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r with
  | Ok _ =>
    cases Result.ok_injective ret
    exact post
  | Err _ =>
    obtain ⟨_, replaceProj, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨(fun h => by cases h), ?_⟩
    intro used cut polled
    obtain ⟨terminal, _, clear, reached, diagnostic, reason, stored⟩ := post.2 used cut polled
    change last.failure = some (.Error (.Unsupported diagnostic)) at stored
    unfold nbe.diagnostic.Engine.replace_invalid_proj at replaceProj
    rw [stored] at replaceProj
    obtain ⟨_, _, replaceProj⟩ := bind_eq_ok replaceProj
    obtain ⟨⟨_, _⟩, borrow, replaceProj⟩ := bind_eq_ok replaceProj
    unfold core.option.Option.as_mut at borrow
    cases Result.ok_injective borrow
    cases Result.ok_injective replaceProj
    exact ⟨terminal, rfl, clear, reached, diagnostic, reason, rfl⟩

private theorem compound_let_cancel (own : Option InputId) : CompoundArm own .Let := by
  open_compound
  compound_extra
  obtain ⟨route, mid, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have guardPost : CancelMemberPost (memberRouteExit route) live mid := by
    by_cases check : ck = true
    · have run := (evalWith_dite_pos check).symm.trans guardRun
      iterate 4 checked_child
      obtain ⟨⟨r, last⟩, mid, step, run⟩ := bind_call_ok run
      have post : CancelMemberPost (cancelExit (resultFailed r) last) _ mid :=
        (ih _ _ _ _ _ step).2 legal ready
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases r with
      | Err _ =>
        cases Result.ok_injective ret
        exact post
      | Ok b =>
        cases b
        · obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
          cases Result.ok_injective ret
          refine ⟨(fun h => by cases h), ?_⟩
          intro used cut polled
          exact (Bool.noConfusion (post.2 used cut polled).2.1)
        cases Result.ok_injective ret
        exact post
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  continue_member_route
  rename_i letTuple
  rcases letTuple with ⟨_, _, _, letOpt⟩
  checked_child
  have hnext : next.aborted = false := post.1 rfl
  cases letOpt with
  | none =>
    obtain ⟨⟨inner, extended⟩, extend, run⟩ := bind_lift_ok run
    have mode := Rec.nbe.Engine.extend.rec_mode next.native next.wanted next.aborted next.probe
      next env₁ _ (inner, extended) ⟨rfl, rfl, rfl, rfl⟩ extend
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal (mode.2.2.2.1.trans hnext)
  | some letTy0 =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨wrapped, en1⟩, hwrap, run⟩ := bind_lift_ok run
    have mode1 := Rec.nbe.Engine.neutral_apply_head.rec_mode next.native next.wanted next.aborted next.probe
      next _ _ (wrapped, en1) ⟨rfl, rfl, rfl, rfl⟩ hwrap
    obtain ⟨⟨inner, extended⟩, extend, run⟩ := bind_lift_ok run
    have mode2 := Rec.nbe.Engine.extend.rec_mode en1.native en1.wanted en1.aborted en1.probe
      en1 env₁ _ (inner, extended) ⟨rfl, rfl, rfl, rfl⟩ extend
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal (mode2.2.2.2.1.trans (mode1.2.2.2.1.trans hnext))

private theorem source_binder_cancel {en next : nbe.Engine} {e : U32} {f : nbe.Fail}
    {q rest : Cursor pureSignature}
    (post : CancelMemberPost (cancelExit true en) q rest)
    (run : nbe.diagnostic.Engine.source_binder en e = .ok (f, next)) :
    CancelMemberPost (cancelExit true next) q rest := by
  refine ⟨(fun h => by cases h), ?_⟩
  intro used cut polled
  obtain ⟨terminal, _, clear, reached, diagnostic, reason, stored⟩ := post.2 used cut polled
  change en.failure = some (.Error (.Unsupported diagnostic)) at stored
  unfold nbe.diagnostic.Engine.source_binder at run
  rw [stored] at run
  obtain ⟨⟨_, _⟩, borrow, run⟩ := bind_eq_ok run
  unfold core.option.Option.as_mut at borrow
  cases Result.ok_injective borrow
  cases Result.ok_injective run
  exact ⟨terminal, rfl, clear, reached, diagnostic, reason, rfl⟩

private theorem compound_pi_cancel (own : Option InputId) : CompoundArm own .Pi := by
  open_compound
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  iterate 3 checked_child
  checked_under_post
  cases res
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    obtain ⟨⟨_, _⟩, annotate, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact source_binder_cancel endPost annotate
  obtain ⟨_, cut⟩ := underCut
  refine cancel_compose_after_false cut (endPost.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  obtain ⟨⟨_, _⟩, _, imaxRun, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ imaxRun (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
  rcases out with ⟨rOut, last⟩
  have frame : Rec.RecModeFrame.holds final.native final.wanted final.aborted final.probe
      (rOut, last) := by cancel_mode ret
  exact .noReads (fun _ => frame.2.2.2.1.trans (endPost.1 rfl)) stop.symm

private theorem compound_lam_cancel (own : Option InputId) : CompoundArm own .Lam := by
  open_compound
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨route, mid, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have guardPost : CancelMemberPost (memberRouteExit route) q mid := by
    by_cases check : ck = true
    · have run := (evalWith_dite_pos check).symm.trans guardRun
      checked_child
      obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
      have post := (ih _ _ _ _ _ call).2 legal ready
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases r <;> cases Result.ok_injective ret <;> exact post
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  continue_member_route
  checked_child
  by_cases check : ck = true
  · replace run := (evalWith_dite_pos check).symm.trans run
    checked_under_post
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    obtain ⟨failed, status, ret⟩ := bind_eq_ok ret
    cases res with
    | Err _ =>
      change Result.ok true = Result.ok failed at status
      cases Result.ok_injective status
      rw [ite_eq_left rfl] at ret
      obtain ⟨⟨_, _⟩, annotate, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact source_binder_cancel endPost annotate
    | Ok _ =>
      change Result.ok false = Result.ok failed at status
      cases Result.ok_injective status
      rw [ite_eq_right (by decide : false ≠ true)] at ret
      obtain ⟨_, cut⟩ := underCut
      refine cancel_compose_after_false cut (endPost.false_of_success cut rfl) ⟨[], rfl⟩ ?_
      rcases out with ⟨rOut, last⟩
      have frame : Rec.RecModeFrame.holds final.native final.wanted final.aborted final.probe
          (rOut, last) := by cancel_mode ret
      exact .noReads (fun _ => frame.2.2.2.1.trans (endPost.1 rfl)) rfl
  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)
  rcases out with ⟨rOut, last⟩
  have frame : Rec.RecModeFrame.holds next.native next.wanted next.aborted next.probe
      (rOut, last) := by cancel_mode ret
  exact .noReads (fun _ => frame.2.2.2.1.trans ready) stop.symm

open Lean Meta Elab Term in
local elab "compound_beta_body" : term => do
  let some e := (← getConstInfo ``Engine.infer_compound.member).value? | throwError "missing infer_compound body"
  let step := (``MBody.bind, 0)
  let success := (``core.result.Result.casesOn, 1)
  let yes := (``dite, 1)
  cancelContinuation e ([step, (``scope_backend.PackedKind.casesOn, 6), step, step, step, step, step, step, step,
    (``dite, 0), (``MBody.bind, 1), yes, yes, step, step, yes, step,
    step, success, step, success, step, success, step, success])

private noncomputable def compoundBeta := compound_beta_body

set_option hygiene false in
local macro "compound_extend " live:ident : tactic => `(tactic| (
  obtain ⟨⟨inner, extended⟩, extend, run⟩ := bind_lift_ok run
  have mode := Rec.nbe.Engine.extend.rec_mode ($live).native ($live).wanted ($live).aborted ($live).probe
    $live _ _ (inner, extended) ⟨rfl, rfl, rfl, rfl⟩ extend
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal (mode.2.2.2.1.trans ready)
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective ret
  exact post))

private theorem closed_abort {en next : nbe.Engine} {v : nbe.V} {b : Bool}
    (run : en.closed v = .ok (b, next)) : next.aborted = en.aborted :=
  (Rec.nbe.Engine.closed.rec_mode en.native en.wanted en.aborted en.probe
    en v (b, next) ⟨rfl, rfl, rfl, rfl⟩ run).2.2.2.1

private theorem compound_beta_cancel (own : Option InputId) (x : In Engine.infer_compound.index)
    (args : (U32 × scope_backend.PackedNode × Slice U32) × Std.Array U32 16#usize × alloc.vec.Vec U32)
    (binder : U32 × U32) (dom : nbe.V) (en : nbe.Engine) (bt : nbe.V) :
    MBodySpec (L014CancelSpec own)
      (fun q route rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (memberRouteExit route) q rest)
      (compoundBeta x args binder dom (.Ok bt, en) bt) := by
  intro calls ih q route rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold compoundBeta at run
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, live, eager, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ eager (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ eager
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, first⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed r) first) live mid :=
    (ih _ _ _ _ _ step).2 legal ready
  obtain ⟨⟨second, verdict⟩, after, checkRun, run⟩ := MBody.evalWith_bind_ok run
  have checked : CancelMemberPost (cancelExit (resultFailed verdict) second) live after := by
    cases r with
    | Err _ =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok checkRun
      cases Result.ok_injective ret
      exact post
    | Ok _ =>
      obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
      refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ checkRun) ?_
      obtain ⟨⟨_, _⟩, _, call, checkRun⟩ := bind_call_ok checkRun
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok checkRun
      cases Result.ok_injective ret
      exact (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl)
  cases verdict
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact checked
  rename_i matched
  obtain ⟨pre, firstCut⟩ := consumed _ _ _ _ _ step
  obtain ⟨more, secondCut⟩ := member_prefix consumed _ _ checkRun
  have cut : live = (pre ++ more) ++ after := by rw [firstCut, secondCut, List.append_assoc]
  refine cancel_compose_after_false cut (checked.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : second.aborted = false := checked.1 rfl
  by_cases same : matched = true
  · replace run := (evalWith_dite_pos same).symm.trans run
    obtain ⟨⟨closed, tested⟩, test, run⟩ := bind_lift_ok run
    have ready := (closed_abort test).trans ready
    by_cases done : closed = true
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos done).symm.trans run)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    replace run := (evalWith_dite_neg done).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, mask, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ mask (member_prefix consumed _ _ run) ?_
    · reads_within
    obtain ⟨_, cut⟩ := body_prefix _ _ mask
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨bit, _, run⟩ := bind_lift_ok run
    by_cases used : (bit != 0#u64) = true
    · replace run := (evalWith_dite_pos used).symm.trans run
      checked_child
      compound_extend next
    replace run := (evalWith_dite_neg used).symm.trans run
    compound_extend tested
  replace run := (evalWith_dite_neg same).symm.trans run
  obtain ⟨⟨retry, last⟩, _, call, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed retry) last) after _ :=
    (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases retry with
  | Err _ =>
    cases Result.ok_injective ret
    exact post
  | Ok _ =>
    iterate 2 obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨(fun h => by cases h), ?_⟩
    intro used cut polled
    exact Bool.noConfusion (post.2 used cut polled).2.1

private theorem compound_app_cancel (own : Option InputId) : CompoundArm own .App := by
  open_compound
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨args, live, peel, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ peel (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ peel
  have legal := allReplies_suffix (cut ▸ legal)
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases over : depth > en.depth_limit
  · replace run := (evalWith_dite_pos over).symm.trans run
    reject_lifted_error
  replace run := (evalWith_dite_neg over).symm.trans run
  obtain ⟨route, mid, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have guardPost : CancelMemberPost (memberRouteExit route) live mid := by
    by_cases check : ck = true
    · have run := (evalWith_dite_pos check).symm.trans guardRun
      by_cases one : args.1.2.2.len = 1#usize
      · replace run := (evalWith_dite_pos one).symm.trans run
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨lam, _, run⟩ := bind_lift_ok run
        by_cases beta : lam = true
        · replace run := (evalWith_dite_pos beta).symm.trans run
          obtain ⟨binder, _, run⟩ := bind_lift_ok run
          iterate 3 checked_child
          rename_i dom _
          checked_under_post
          cases res with
          | Err _ =>
            obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
            obtain ⟨⟨_, _⟩, annotate, ret⟩ := bind_eq_ok ret
            cases Result.ok_injective ret
            exact source_binder_cancel endPost annotate
          | Ok bt =>
            obtain ⟨_, cut⟩ := underCut
            refine cancel_compose_after_false cut (endPost.false_of_success cut rfl)
              (member_prefix consumed _ _ run) ?_
            exact compound_beta_cancel own (en, ck, env₁, e, p) args binder dom final bt
              calls ih _ _ _ run (allReplies_suffix (cut ▸ legal)) (endPost.1 rfl)
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg beta).symm.trans run)
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg one).symm.trans run)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    replace guardRun := (evalWith_dite_neg check).symm.trans guardRun
    obtain ⟨choice, _, step, guardRun⟩ := bind_call_ok guardRun
    have post := (ih _ _ _ _ _ step).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok guardRun
    cases choice <;> cases Result.ok_injective ret <;> exact post
  continue_member_route
  checked_child
  obtain ⟨choice, _, loop, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ loop).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases choice <;> cases Result.ok_injective ret <;> exact post

private theorem l014_cancel_infer_compound_step (own : Option InputId)
    (x : In Engine.infer_compound.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound.index x)
      (members Engine.infer_compound.index x) := by
  intro calls ih q out rest run
  rw [show members Engine.infer_compound.index = Engine.infer_compound.member from
    member_eq% Engine.infer_compound.index] at run
  unfold Engine.infer_compound.member at run
  obtain ⟨kind, _, run⟩ := bind_lift_ok run
  change MBody.evalWith calls (compoundKind x kind) (compoundKind x kind).entry q = .ok (out, rest) at run
  cases kind
  case App => exact compound_app_cancel own x calls ih q out rest run
  case Lam => exact compound_lam_cancel own x calls ih q out rest run
  case Pi => exact compound_pi_cancel own x calls ih q out rest run
  case Let => exact compound_let_cancel own x calls ih q out rest run
  case Proj => exact compound_proj_cancel own x calls ih q out rest run
  all_goals exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

private theorem subst_root_success_abort {en next : nbe.Engine} {n : U32}
    {ls : nbe.List} {root : nbe.EnvId} {q rest : Cursor pureSignature}
    (run : (Engine.subst_root en n ls).eval (Engine.subst_root en n ls).entry q =
      .ok ((.Ok root, next), rest)) : next.aborted = en.aborted := by
  rw [Engine.subst_root.eq_body] at run
  obtain ⟨⟨r, first⟩, _, decl, run⟩ := body_bind_ok run
  cases r
  case Err => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  have same := decl_success_frame decl
  subst first
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  have ret := (body_lift_ok run).1
  split at ret
  · cases Result.ok_injective ret
    rfl
  obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  obtain ⟨hit, _, ret⟩ := bind_eq_ok ret
  cases hit with
  | none =>
    iterate 6 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨_, write, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact (Rec.nbe.region.Engine.insert_subst_id.rec_mode en.native en.wanted en.aborted
      en.probe _ _ _ _ (by exact ⟨rfl, rfl, rfl, rfl⟩) write).2.2.1
  | some _ =>
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    rfl

private theorem l014_cancel_const_type_step (own : Option InputId)
    (x : In Engine.const_type.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.const_type.index x)
      (members Engine.const_type.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, n, ls⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.const_type.index = Engine.const_type.member from
    member_eq% Engine.const_type.index] at run
  unfold Engine.const_type.member at run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  obtain ⟨⟨r, first⟩, _, decl, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ decl (member_prefix consumed _ _ run) ?_
  · reads_within
  cases r
  case Err =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun h => by cases h) stop.symm
  rename_i d
  have same := decl_success_frame decl
  subst first
  obtain ⟨_, cut⟩ := body_prefix _ _ decl
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨levels, _, run⟩ := bind_lift_ok run
  by_cases mismatch : (d.params.len != levels.len) = true
  · replace run := (evalWith_dite_pos mismatch).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, diag, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ diag (member_prefix consumed _ _ run) ?_
    · reads_within
    reject_lifted_error
  replace run := (evalWith_dite_neg mismatch).symm.trans run
  obtain ⟨⟨r, next⟩, _, sub, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ sub (member_prefix consumed _ _ run) ?_
  · reads_within
  cases r
  case Err =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun h => by cases h) stop.symm
  obtain ⟨_, cut⟩ := body_prefix _ _ sub
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := (subst_root_success_abort sub).trans ready
  obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  split at ret
  · cases Result.ok_injective ret
    exact post
  obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact post

private theorem value_type_neutral_cancel (own : Option InputId) (en : nbe.Engine) (v : nbe.V)
    (h : nbe.Head) (sp : U32) (vw : nbe.View) (observed : en.view = .ok vw)
    (value : vw.val v = .ok (.Neutral h sp)) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.value_type.index (en, v))
      (Engine.value_type.member (en, v)) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  unfold Engine.value_type.member at run
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  have same := Result.ok_injective (observe.symm.trans observed)
  subst view
  obtain ⟨node, seen, run⟩ := bind_lift_ok run
  cases Result.ok_injective (seen.symm.trans value)
  obtain ⟨s, mid, step, branch⟩ := MBody.evalWith_bind_ok run
  have front : (s = Sum.inl h ∧ mid = q) ∨ CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest := by
    by_cases empty : sp.bv = 0#32
    · replace step := (evalWith_dite_pos empty).symm.trans step
      obtain ⟨proj, _, step⟩ := bind_lift_ok step
      by_cases isProj : proj = true
      · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos isProj).symm.trans step)
        exact .inl ⟨(Result.ok_injective ret).symm, stop⟩
      replace step := (evalWith_dite_neg isProj).symm.trans step
      obtain ⟨⟨r, last⟩, _, call, step⟩ := bind_call_ok step
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective ret
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
      cases Result.ok_injective ret
      exact .inr ((ih _ _ _ _ _ call).2 legal ready)
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg empty).symm.trans step)
    exact .inl ⟨(Result.ok_injective ret).symm, stop⟩
  rcases front with ⟨eq, same⟩ | done
  case inr => exact done
  subst s mid
  obtain ⟨hit, _, run⟩ := bind_lift_ok branch
  cases hit
  case some =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
  have post := infer_guard_cancel (child := fun engine => MBody.call
    Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
    ((h, sp), engine)) (fun engine live result stop step =>
    (ih _ _ _ _ _ (MBody.evalWith_call_ok step)).2 legal live) ready guarded
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, write, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  have frame := Rec.nbe.region.Engine.insert_type.rec_mode next.native next.wanted next.aborted
    next.probe next _ _ _ ⟨rfl, rfl, rfl, rfl⟩ write
  exact CancelMemberPost.afterSuccess post rfl frame.2.2.1

private theorem l014_cancel_value_type_step (own : Option InputId)
    (x : In Engine.value_type.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.value_type.index x)
      (members Engine.value_type.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.value_type.index = Engine.value_type.member from
    member_eq% Engine.value_type.index] at run
  have original := run
  unfold Engine.value_type.member at run
  obtain ⟨vw, observe, run⟩ := bind_lift_ok run
  obtain ⟨node, seen, run⟩ := bind_lift_ok run
  cases node
  case Neutral h sp =>
    exact (value_type_neutral_cancel own en v h sp vw observe seen calls ih q out rest original).2 legal ready
  case Str =>
    rcases out with ⟨r, next⟩
    have step := MBody.evalWith_ofBody_ok (b := Engine.string_type en) run
    refine .quiet ?_ step ?_
    · reads_within
    intro success
    cases r with
    | Err _ => cases success
    | Ok _ => exact (string_ready step).trans ready
  case Unused => reject_lifted_error
  case Nat =>
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨size, _, run⟩ := bind_lift_ok run
    by_cases big : size > (en, v).1.config.nat_max_size
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos big).symm.trans run)
      obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact .noReads (fun h => by cases h) stop.symm
    replace run := (evalWith_dite_neg big).symm.trans run
    obtain ⟨⟨r, first⟩, _, known, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ known (member_prefix consumed _ _ run) ?_
    · reads_within
    cases r
    case Err =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .noReads (fun h => by cases h) stop.symm
    have same := known_success_frame known
    subst first
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, next⟩, _, named, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ named (member_prefix consumed _ _ run) ?_
    · reads_within
    have ready := (named_abort_frame named).trans ready
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  case «Sort» =>
    obtain ⟨_, _, succ, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ succ (member_prefix consumed _ _ run) ?_
    · reads_within
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    rcases out with ⟨r, last⟩
    have frame : Rec.RecModeFrame.holds en.native en.wanted en.aborted en.probe
        (r, last) := by cancel_mode ret
    exact .noReads (fun _ => frame.2.2.2.1.trans ready) stop.symm
  all_goals
    checked_child
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    rcases out with ⟨res, last⟩
    have frame : Rec.RecModeFrame.holds next.native next.wanted next.aborted next.probe
        (res, last) := by cancel_mode ret
    exact .noReads (fun _ => frame.2.2.2.1.trans ready) stop.symm

private theorem l014_cancel_spine_type_step (own : Option InputId)
    (x : In Engine.spine_type.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.spine_type.index x)
      (members Engine.spine_type.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, h, sp, checked⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.spine_type.index = Engine.spine_type.member from
    member_eq% Engine.spine_type.index] at run
  unfold Engine.spine_type.member at run
  obtain ⟨s, mid, step, branch⟩ := MBody.evalWith_bind_ok run
  by_cases check : checked = true
  case' pos => replace step := (evalWith_dite_pos check).symm.trans step
  case' neg => replace step := (evalWith_dite_neg check).symm.trans step
  all_goals
    obtain ⟨⟨r, first⟩, _, call, step⟩ := bind_call_ok step
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases r
    case Err =>
      cases Result.ok_injective ret
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
      cases Result.ok_injective ret
      exact post
    cases Result.ok_injective ret
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ call
    refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ branch) ?_
    have legal := allReplies_suffix (cut ▸ legal)
    iterate 4 obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨s, _, loop, branch⟩ := bind_call_ok branch
    have final := (ih _ _ _ _ _ loop).2 legal (post.1 rfl)
    cases s <;> obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch <;>
      cases Result.ok_injective ret <;> exact final

private def spineRouteExit {α : Type}
    (route : (core.result.Result nbe.V nbe.Fail × nbe.Engine) ⊕ (nbe.Engine × α)) :
    CancelMemberExit :=
  route.elim (fun p => cancelExit (resultFailed p.1) p.2) (fun p => cancelExit false p.1)

private theorem l014_cancel_spine_type_loop_step (own : Option InputId)
    (x : In Engine.spine_type_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.spine_type_loop.index x)
      (members Engine.spine_type_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨iter, en, h, sp, checked, tail⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (out.elim (fun p => cancelExit (resultFailed p.1) p.2)
    (fun p => cancelExit (resultFailed p.1) p.2)) q rest
  rw [show members Engine.spine_type_loop.index = Engine.spine_type_loop.member from
    member_eq% Engine.spine_type_loop.index] at run
  unfold Engine.spine_type_loop.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact (ih _ _ _ _ _ call).2 legal ready
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed r) first) q mid :=
    (ih _ _ _ _ _ step).2 legal ready
  obtain ⟨route, after, branch, finish⟩ := MBody.evalWith_bind_ok run
  cases r
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases Result.ok_injective ret
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective ret
    exact post
  rename_i piOpt
  obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := post.1 rfl
  have routePost : CancelMemberPost (spineRouteExit route) mid after := by
    cases piOpt
    case none =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok branch
      iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact .noReads (fun h => by cases h) stop.symm
    obtain ⟨choice, pos, guardRun, run⟩ := MBody.evalWith_bind_ok branch
    have guardPost : CancelMemberPost (memberRouteExit choice) mid pos := by
      by_cases check : checked = true
      case neg =>
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
      have run := (evalWith_dite_pos check).symm.trans guardRun
      iterate 2 checked_child
      obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
      have post : CancelMemberPost (cancelExit (resultFailed r) last) _ _ :=
        (ih _ _ _ _ _ call).2 legal ready
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      obtain ⟨s, test, ret⟩ := bind_eq_ok ret
      cases r
      case Err =>
        cases Result.ok_injective test
        cases Result.ok_injective ret
        exact post
      rename_i b
      cases b
      · iterate 5 obtain ⟨_, _, test⟩ := bind_eq_ok test
        iterate 2 obtain ⟨⟨_, _⟩, _, test⟩ := bind_eq_ok test
        cases Result.ok_injective test
        cases Result.ok_injective ret
        obtain ⟨_, cut⟩ := consumed _ _ _ _ _ call
        exact cancel_compose_after_false cut (post.false_of_success cut rfl) ⟨[], rfl⟩
          (.noReads (fun h => by cases h) rfl)
      cases Result.ok_injective test
      cases Result.ok_injective ret
      exact post
    obtain ⟨res, _, applyRun, done⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok done
    have same : res = route := by cases res <;> exact Result.ok_injective ret
    subst route
    cases choice
    case inr =>
      cases Result.ok_injective (MBody.evalWith_lift_ok applyRun).1
      rw [(MBody.evalWith_lift_ok applyRun).2]
      exact guardPost
    obtain ⟨_, cut⟩ := member_prefix consumed _ _ guardRun
    refine cancel_compose_after_false cut (guardPost.false_of_success cut rfl)
      (member_prefix consumed _ _ applyRun) ?_
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨⟨r, last⟩, _, call, applyRun⟩ := bind_call_ok applyRun
    have final := (ih _ _ _ _ _ call).2 legal (guardPost.1 rfl)
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok applyRun
    cases r <;> cases Result.ok_injective ret <;> exact final
  cases route
  case inl =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective ret
    exact routePost
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  have child := ih _ _ _ _ _ (MBody.evalWith_call_ok finish)
  exact cancel_compose_after_false cut (routePost.false_of_success cut rfl) child.1
    (child.2 (allReplies_suffix (cut ▸ legal)) (routePost.1 rfl))

private theorem l014_cancel_is_prop_type_step (own : Option InputId) (x : In Engine.is_prop_type.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.is_prop_type.index x) (members Engine.is_prop_type.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.is_prop_type.index = Engine.is_prop_type.member from
    member_eq% Engine.is_prop_type.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.is_prop_type.member at run
  checked_child
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  obtain ⟨⟨answer, last⟩, pos, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have guardPost : CancelMemberPost (cancelExit (resultFailed answer) last) mid pos := by
    obtain ⟨depth, _, guardRun⟩ := bind_lift_ok guardRun
    by_cases over : depth > next.depth_limit
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans guardRun)
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact .noReads (fun h => by cases h) stop.symm
    replace guardRun := (evalWith_dite_neg over).symm.trans guardRun
    obtain ⟨⟨_, _⟩, _, call, guardRun⟩ := bind_call_ok guardRun
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok guardRun
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact post
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases answer
  case Err =>
    cases Result.ok_injective ret
    exact guardPost
  obtain ⟨_, write, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  have frame := Rec.nbe.region.Engine.insert_prop.rec_mode last.native last.wanted last.aborted
    last.probe last _ _ _ ⟨rfl, rfl, rfl, rfl⟩ write
  exact CancelMemberPost.afterSuccess guardPost rfl frame.2.2.1

private theorem level_eq_abort {en next : nbe.Engine} {a b : U32}
    {q rest : Cursor pureSignature} {answer : Bool}
    (run : (Engine.level_eq en a b).eval (Engine.level_eq en a b).entry q =
      .ok ((answer, next), rest)) : next.aborted = en.aborted := by
  rw [Engine.level_eq.eq_body] at run
  by_cases same : a = b
  · cases Result.ok_injective (body_lift_ok ((body_dite_pos same).symm.trans run)).1
    rfl
  replace run := (body_dite_neg same).symm.trans run
  iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨hit, _, run⟩ := body_bind_lift_ok run
  cases hit
  case some =>
    cases Result.ok_injective (body_lift_ok run).1
    rfl
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨_, _, ret⟩ := bind_eq_ok (body_lift_ok run).1
  cases Result.ok_injective ret
  rfl

private theorem l014_cancel_is_prop_closure_step (own : Option InputId) (x : In Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x) (members Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨v, en⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index = Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member from
    member_eq% Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, _, run⟩ := bind_lift_ok run
  cases node
  case Neutral =>
    iterate 2 checked_child
    obtain ⟨⟨_, _⟩, _, eq, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ eq (member_prefix consumed _ _ run) ?_
    · reads_within
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => (level_eq_abort eq).trans ready) stop.symm
  case «Sort» =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  case Pi | LamType =>
    checked_child
    obtain ⟨⟨arg, fresh⟩, make, run⟩ := bind_lift_ok run
    have mode := Rec.nbe.Engine.fresh.rec_mode next.native next.wanted next.aborted next.probe
      next next.d _ (arg, fresh) ⟨rfl, rfl, rfl, rfl⟩ make
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, inner⟩, _, call, run⟩ := bind_call_ok run
    have innerPost : CancelMemberPost (cancelExit (resultFailed r) inner) mid _ :=
      (ih _ _ _ _ _ call).2 legal (mode.2.2.2.1.trans ready)
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    obtain ⟨decr, _, ret⟩ := bind_eq_ok ret
    obtain ⟨failed, _, ret⟩ := bind_eq_ok ret
    by_cases err : failed = true
    · rw [ite_eq_left err] at ret
      obtain ⟨⟨_, _⟩, failure, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact binder_failure_cancel_post (en := { inner with d := decr }) innerPost failure
    rw [ite_eq_right err] at ret
    cases Result.ok_injective ret
    exact innerPost
  all_goals reject_lifted_error

private theorem l014_cancel_projection_type_loop0_step (own : Option InputId) (x : In Engine.projection_type_loop0.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.projection_type_loop0.index x) (members Engine.projection_type_loop0.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨iter, en, tail⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (out.elim (fun p => cancelExit (resultFailed p.1) p.2) (fun p => cancelExit false p.2)) q rest
  rw [show members Engine.projection_type_loop0.index = Engine.projection_type_loop0.member from
    member_eq% Engine.projection_type_loop0.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.projection_type_loop0.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    obtain ⟨s, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases s <;> cases Result.ok_injective ret <;> exact post
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  checked_child
  rename_i piOpt _
  cases piOpt
  case none => reject_lifted_error
  checked_child
  exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready

private theorem unused_binder_frame {en next : nbe.Engine} {v : nbe.V}
    {q rest : Cursor pureSignature} {answer : Bool}
    (unused : (Engine.binds_unused en v).eval (Engine.binds_unused en v).entry q =
      .ok ((answer, next), rest)) : next = en := by
  rw [Engine.binds_unused.eq_body] at unused
  obtain ⟨_, _, unused⟩ := body_bind_lift_ok unused
  obtain ⟨node, _, unused⟩ := body_bind_lift_ok unused
  cases node
  case Pi | LamType =>
    obtain ⟨_, _, unused⟩ := body_bind_lift_ok unused
    obtain ⟨_, _, _, unused⟩ := body_bind_ok unused
    obtain ⟨_, _, ret⟩ := bind_eq_ok (body_lift_ok unused).1
    cases Result.ok_injective ret
    rfl
  all_goals cases Result.ok_injective (body_lift_ok unused).1; rfl

private theorem projection_binder_frame {en next : nbe.Engine} {pi : nbe.Pi}
    {q rest : Cursor pureSignature} {answer : Bool}
    (run : (Engine.pi_uses_binder en pi).eval (Engine.pi_uses_binder en pi).entry q =
      .ok ((answer, next), rest)) : next = en := by
  rw [Engine.pi_uses_binder.eq_body] at run
  cases pi
  case Value =>
    obtain ⟨⟨_, first⟩, _, unused, run⟩ := body_bind_ok run
    cases Result.ok_injective (body_lift_ok run).1
    exact unused_binder_frame unused
  all_goals
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨_, _, ret⟩ := bind_eq_ok (body_lift_ok run).1
    cases Result.ok_injective ret
    rfl

set_option hygiene false in
local macro "projection_prop_check" : tactic => `(tactic| (
  obtain ⟨⟨r, last⟩, _, check, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed r) last) _ _ :=
    (ih _ _ _ _ _ check).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact post
  rename_i b
  cases b
  · obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ check
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) ⟨[], rfl⟩
      (.noReads (fun h => by cases h) rfl)
  cases Result.ok_injective ret
  exact post))

private theorem l014_cancel_projection_type_loop0_loop0_step (own : Option InputId) (x : In Engine.projection_type_loop0_loop0.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.projection_type_loop0_loop0.index x) (members Engine.projection_type_loop0_loop0.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨iter, en, s, st, n, i, ck, st1, sn, ls, sp, i1, v, i2, params, indices, ctors,
    b, b1, i3, v1, result, i4, b2, b3, o, params1, indices1, result1, prop, tail⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (out.elim (fun p => cancelExit (resultFailed p.1) p.2) (fun p => cancelExit false p.2)) q rest
  rw [show members Engine.projection_type_loop0_loop0.index = Engine.projection_type_loop0_loop0.member from
    member_eq% Engine.projection_type_loop0_loop0.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.projection_type_loop0_loop0.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  all_goals
    checked_child
    rename_i piOpt _
    cases piOpt
    case none => reject_lifted_error
  case none.Ok.some =>
    obtain ⟨⟨r, first⟩, after, call, run⟩ := bind_call_ok run
    have post : CancelMemberPost (cancelExit (resultFailed r) first) mid after :=
      (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨res, _, routeRun, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    have eq : res = out := by cases res <;> exact Result.ok_injective ret
    subst out
    cases r
    case Err =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok routeRun
      cases Result.ok_injective ret
      exact post
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ call
    refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ routeRun) ?_
    have legal := allReplies_suffix (cut ▸ legal)
    have ready := post.1 rfl
    obtain ⟨choice, pos, run, finish⟩ := MBody.evalWith_bind_ok routeRun
    have test : CancelMemberPost (memberRouteExit choice) after pos := by
      by_cases property : prop = true
      · replace run := (evalWith_dite_pos property).symm.trans run
        projection_prop_check
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg property).symm.trans run)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases choice <;> cases Result.ok_injective ret <;> exact test
  obtain ⟨⟨uses, first⟩, start, binder, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ binder (member_prefix consumed _ _ run) ?_
  · reads_within
  have same := projection_binder_frame binder
  subst first
  obtain ⟨_, cut⟩ := body_prefix _ _ binder
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨route, after, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have guardPost : CancelMemberPost (memberRouteExit route) start after := by
    by_cases needed : uses = true
    case neg =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg needed).symm.trans guardRun)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    replace guardRun := (evalWith_dite_pos needed).symm.trans guardRun
    obtain ⟨choice, pos, checkRun, run⟩ := MBody.evalWith_bind_ok guardRun
    have test : CancelMemberPost (memberRouteExit choice) start pos := by
      by_cases property : prop = true
      · have run := (evalWith_dite_pos property).symm.trans checkRun
        checked_child
        projection_prop_check
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg property).symm.trans checkRun)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    obtain ⟨res, _, projRun, done⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok done
    cases choice
    case inr =>
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok projRun
      cases Result.ok_injective eq
      cases Result.ok_injective ret
      exact test
    obtain ⟨_, cut⟩ := member_prefix consumed _ _ checkRun
    refine cancel_compose_after_false cut (test.false_of_success cut rfl) (member_prefix consumed _ _ projRun) ?_
    obtain ⟨⟨r, last⟩, _, call, projRun⟩ := bind_call_ok projRun
    have final := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) (test.1 rfl)
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok projRun
    cases r <;> cases Result.ok_injective eq <;> cases Result.ok_injective ret <;> exact final
  obtain ⟨res, pos, applyRun, done⟩ := MBody.evalWith_bind_ok run
  cases route
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok applyRun
    cases Result.ok_injective ret
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok done
    cases Result.ok_injective ret
    exact guardPost
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ guardRun
  refine cancel_compose_after_false cut (guardPost.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have stepPost : CancelMemberPost (spineRouteExit res) after pos := by
    obtain ⟨⟨r, last⟩, _, call, applyRun⟩ := bind_call_ok applyRun
    have final := (ih _ _ _ _ _ call).2 legal (guardPost.1 rfl)
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok applyRun
    cases r <;> cases Result.ok_injective ret <;> exact final
  cases res
  case inl =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok done
    cases Result.ok_injective ret
    exact stepPost
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ applyRun
  have child := ih _ _ _ _ _ (MBody.evalWith_call_ok done)
  exact cancel_compose_after_false cut (stepPost.false_of_success cut rfl) child.1
    (child.2 (allReplies_suffix (cut ▸ legal)) (stepPost.1 rfl))

private theorem apply_many_scan_same {args : Slice nbe.V} {en : nbe.Engine} {f : nbe.V}
    {i j : Usize} {d env₁ body env₂ body₁ body₂ : U32} {ev : env.Environment} {c : synthetic.Context}
    {q rest : Cursor pureSignature} {out : nbe.Engine × Usize × U32}
    (run : (Engine.apply_many_loop0_loop0 args en f i d env₁ body env₂ body₁ j body₂ ev c).eval
      (Engine.apply_many_loop0_loop0 args en f i d env₁ body env₂ body₁ j body₂ ev c).entry q =
        .ok (out, rest)) : out.1 = en := by
  rw [Engine.apply_many_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : Slice nbe.V × nbe.Engine × nbe.V × Usize × U32 × U32 × U32 ×
      U32 × U32 × Usize × U32 × env.Environment × synthetic.Context) _
      (r : nbe.Engine × Usize × U32) _ => r.1 = p.2.1)
    _ ?_ () (args, en, f, i, d, env₁, body, env₂, body₁, j, body₂, ev, c) q out rest run
  intro _ ⟨a, self, fn, pos, _⟩ calls ih start result stop step
  obtain ⟨route, mid, branch, finish⟩ := MBody.evalWith_bind_ok step
  cases route
  case inl =>
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    rfl
  refine (ih () _ mid result stop (MBody.evalWith_call_ok finish)).trans ?_
  by_cases more : pos < a.len
  case neg => cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans branch)).1
  obtain ⟨_, _, branch⟩ := bind_lift_ok ((evalWith_dite_pos more).symm.trans branch)
  obtain ⟨_, _, _, branch⟩ := bind_body_ok branch
  have ret := (MBody.evalWith_lift_ok branch).1
  iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  split at ret
  · cases Result.ok_injective ret
  obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
  obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  rfl

private abbrev ApplyManyRoute := (nbe.Engine × nbe.V × Usize) ⊕
  (nbe.Engine × nbe.V × Usize × env.Environment × synthetic.Context) ⊕
  (core.result.Result nbe.V nbe.Fail × nbe.Engine)

private def applyManyExit (s : ApplyManyRoute) : CancelMemberExit :=
  s.elim (fun p => cancelExit false p.1) fun branch =>
    branch.elim (fun p => cancelExit false p.1) (fun p => cancelExit (resultFailed p.1) p.2)

private theorem apply_many_slice_exit (en : nbe.Engine) (h : nbe.Head) (sp : U32)
    (args : Slice nbe.V) (i : Usize) (route : ApplyManyRoute)
    (run : (do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V)
        args { start := i }
      let (v, next) ← nbe.Engine.neutral_apply_slice en h sp s
      Result.ok (.inr (.inr (.Ok v, next)))) = Result.ok route) :
    (applyManyExit route).aborted = en.aborted := by
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, step, done⟩ := bind_eq_ok run
  cases Result.ok_injective done
  have same := (Rec.nbe.Engine.neutral_apply_slice.rec_mode en.native en.wanted en.aborted en.probe
    en _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ step).2.2.2.1
  exact same

private theorem l014_cancel_apply_many_loop0_step (own : Option InputId)
    (x : In Engine.apply_many_loop0.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.apply_many_loop0.index x)
      (members Engine.apply_many_loop0.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨args, en, f, i, ev, c⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.apply_many_loop0.index = Engine.apply_many_loop0.member from
    member_eq% Engine.apply_many_loop0.index] at run
  unfold Engine.apply_many_loop0.member at run
  by_cases more : i < args.len
  case neg =>
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) same.symm
  obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_pos more).symm.trans run)
  obtain ⟨v, viewRun, run⟩ := bind_lift_ok run
  clear viewRun
  cases v
  case Lam =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨next, _, _⟩, _, scan, run⟩ := bind_body_ok run
    have same : next = en := apply_many_scan_same scan
    subst next
    obtain ⟨_, cut⟩ := body_prefix _ _ scan
    refine quiet_read_then_member ?_ scan (member_prefix consumed _ _ run) ?_
    · reads_within
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, last⟩, mid, call, run⟩ := bind_call_ok run
    have legal := allReplies_suffix (cut ▸ legal)
    have child : CancelMemberPost (cancelExit (resultFailed r) last) _ mid :=
      (ih _ _ _ _ _ call).2 legal ready
    cases r with
    | Err _ =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact child
    | Ok _ =>
      obtain ⟨_, cut2⟩ := consumed _ _ _ _ _ call
      have tail := ih _ _ _ _ _ (MBody.evalWith_call_ok run)
      exact cancel_compose_after_false cut2 (child.false_of_success cut2 rfl) tail.1
        (tail.2 (allReplies_suffix (cut2 ▸ legal)) (child.1 rfl))
  case Neutral h sp =>
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, step, done⟩ := bind_eq_ok ret
    cases Result.ok_injective done
    exact .noReads (fun _ => (Rec.nbe.Engine.neutral_apply_slice.rec_mode en.native en.wanted
      en.aborted en.probe en h sp _ _ ⟨rfl, rfl, rfl, rfl⟩ step).2.2.2.1.trans ready) same.symm
  all_goals
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    exact .noReads (fun _ => (Rec.nbe.Engine.apply_stuck.rec_mode en.native en.wanted en.aborted en.probe
      en f _ out ⟨rfl, rfl, rfl, rfl⟩ ret).2.2.2.1.trans ready) same.symm

private theorem l014_cancel_conv_loop0_step (own : Option InputId)
    (x : In Engine.conv_inner_loop0.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_inner_loop0.index x)
      (members Engine.conv_inner_loop0.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, a, b, eager, owned, visited, entry, unfolded, ev, c⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2.1) q rest
  rw [show members Engine.conv_inner_loop0.index = Engine.conv_inner_loop0.member from
    member_eq% Engine.conv_inner_loop0.index] at run
  unfold Engine.conv_inner_loop0.member at run
  obtain ⟨equal, _, run⟩ := bind_lift_ok run
  by_cases same : equal = true
  · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos same).symm.trans run)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  replace step := (evalWith_dite_neg same).symm.trans run
  obtain ⟨⟨r, first⟩, _, check, step⟩ := bind_body_ok step
  refine quiet_read_then_member ?_ check (member_prefix consumed _ _ step) ?_
  · reads_within
  cases r
  case Err =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective ret
    exact .noReads (fun h => by cases h) stop.symm
  rename_i answer
  have live := same_closure_live check
  subst first
  by_cases yes : answer = true
  · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans step)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  replace step := (evalWith_dite_neg yes).symm.trans step
  obtain ⟨⟨r, next⟩, pos, charge, step⟩ := bind_body_ok step
  have paid := charge_probe_cancel_post ready charge
  cases r
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective ret
    exact paid
  obtain ⟨_, pre⟩ := body_prefix _ _ check
  obtain ⟨_, cut⟩ := body_prefix _ _ charge
  have valid := allReplies_suffix (cut ▸ allReplies_suffix (pre ▸ legal))
  refine cancel_compose_after_false cut (paid.false_of_success cut rfl) (member_prefix consumed _ _ step) ?_
  have ready : next.aborted = false := paid.1 rfl
  obtain ⟨⟨engine, x, y, path⟩, prepare, run⟩ := bind_lift_ok step
  have live : engine.aborted = false := by
    split at prepare
    · obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
      split at prepare
      · iterate 3 obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        obtain ⟨⟨filtered, _⟩, keep, prepare⟩ := bind_eq_ok prepare
        obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        obtain ⟨⟨_, after⟩, copy, prepare⟩ := bind_eq_ok prepare
        iterate 2 obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        cases Result.ok_injective prepare
        have h := Rec.nbe.Engine.conv_inner_loop0_loop0.rec_mode next.native next.wanted
          next.aborted next.probe _ next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          ⟨rfl, rfl, rfl, rfl⟩ keep
        have k := Rec.nbe.region.Engine.checkpoint_region.rec_mode next.native next.wanted
          next.aborted next.probe filtered _ _ h.1 copy
        exact k.2.2.2.1.trans ready
      cases Result.ok_injective prepare
      exact ready
    cases Result.ok_injective prepare
    exact ready
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  by_cases yes : hit = true
  · obtain ⟨done, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans run)
    cases Result.ok_injective done
    exact .noReads (fun _ => live) stop.symm
  obtain ⟨miss, _, run⟩ := bind_lift_ok ((evalWith_dite_neg yes).symm.trans run)
  by_cases no : miss = true
  · obtain ⟨done, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos no).symm.trans run)
    cases Result.ok_injective done
    exact .noReads (fun _ => live) stop.symm
  obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_neg no).symm.trans run)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, last⟩, cursor, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have guarded : CancelMemberPost (cancelExit (resultFailed r) last) pos cursor := by
    obtain ⟨depth, _, guardRun⟩ := bind_lift_ok guardRun
    by_cases limit : depth > engine.depth_limit
    · obtain ⟨done, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos limit).symm.trans guardRun)
      obtain ⟨_, _, done⟩ := bind_eq_ok done
      obtain ⟨⟨_, _⟩, _, done⟩ := bind_eq_ok done
      cases Result.ok_injective done
      exact .noReads (fun h => by cases h) stop.symm
    obtain ⟨⟨_, _⟩, _, call, guardRun⟩ := bind_call_ok ((evalWith_dite_neg limit).symm.trans guardRun)
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok guardRun
    obtain ⟨_, _, done⟩ := bind_eq_ok done
    cases Result.ok_injective done
    exact (ih _ _ _ _ _ call).2 valid live
  cases r with
  | Err _ =>
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    exact guarded
  | Ok st =>
    obtain ⟨sStep, hsStep, run1⟩ := bind_lift_ok run
    have hEqLast : match sStep with
        | .inl t => t.1 = last
        | .inr p => p.2.1 = last := by
      cases st <;> cases Result.ok_injective hsStep <;> rfl
    clear run
    cases sStep with
    | inr p =>
      obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok run1
      cases Result.ok_injective done
      dsimp only at hEqLast
      cases st with
      | Done _ => cases Result.ok_injective hsStep; exact guarded
      | Next _ _ => cases Result.ok_injective hsStep
      | Unfolded _ _ => cases Result.ok_injective hsStep
    | inl t =>
      rcases t with ⟨self5, unfolded1, aNext, bNext⟩
      dsimp only at hEqLast
      rcases hEqLast with rfl
      obtain ⟨_, cut⟩ := member_prefix consumed _ _ guardRun
      refine cancel_compose_after_false cut (guarded.false_of_success cut rfl) (member_prefix consumed _ _ run1) ?_
      have legalMid := allReplies_suffix (cut ▸ valid)
      have postNext : self5.aborted = false := guarded.1 rfl
      by_cases threshold : alloc.vec.Vec.len self5.s.vals ≥ self5.region_at
      case neg => exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_neg threshold).symm.trans run1))).2 legalMid postNext
      replace run1 := (evalWith_dite_pos threshold).symm.trans run1
      by_cases empty : core.option.Option.is_none self5.region = true
      case neg => exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_neg empty).symm.trans run1))).2 legalMid postNext
      obtain ⟨⟨opened, current⟩, start, run1⟩ := bind_lift_ok ((evalWith_dite_pos empty).symm.trans run1)
      have started := Rec.nbe.region.Engine.maybe_open_region.rec_mode self5.native self5.wanted
        self5.aborted self5.probe self5 entry _ ⟨rfl, rfl, rfl, rfl⟩ start
      have live : current.aborted = false := started.2.2.2.1.trans postNext
      by_cases admitted : opened = true
      · exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos admitted).symm.trans run1))).2 legalMid live
      exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_neg admitted).symm.trans run1))).2 legalMid live

private theorem l014_cancel_definition_step (own : Option InputId)
    (x : In Engine.definition.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.definition.index x)
      (members Engine.definition.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, n, ls⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.definition.index = Engine.definition.member from
    member_eq% Engine.definition.index] at run
  unfold Engine.definition.member at run
  obtain ⟨hidden, _, run⟩ := bind_lift_ok run
  by_cases hide : hidden = true
  · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos hide).symm.trans run)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  replace run := (evalWith_dite_neg hide).symm.trans run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  obtain ⟨⟨r, first⟩, _, decl, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ decl (member_prefix consumed _ _ run) ?_
  · reads_within
  cases r
  case Err =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun h => by cases h) stop.symm
  rename_i d
  have same := decl_success_frame decl
  subst first
  obtain ⟨_, cut⟩ := body_prefix _ _ decl
  have legal := allReplies_suffix (cut ▸ legal)
  dsimp only at run
  cases hk : d.kind <;> rw [hk] at run
  case Definition =>
    by_cases unsafeDecl : d.unsafe_ = true
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos unsafeDecl).symm.trans run)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    replace run := (evalWith_dite_neg unsafeDecl).symm.trans run
    by_cases partialDecl : d.partial = true
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos partialDecl).symm.trans run)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    replace run := (evalWith_dite_neg partialDecl).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨levels, _, run⟩ := bind_lift_ok run
    by_cases mismatch : (d.params.len != levels.len) = true
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos mismatch).symm.trans run)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    replace run := (evalWith_dite_neg mismatch).symm.trans run
    obtain ⟨⟨r, next⟩, _, sub, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ sub (member_prefix consumed _ _ run) ?_
    · reads_within
    cases r
    case Err =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .noReads (fun h => by cases h) stop.symm
    obtain ⟨_, cut⟩ := body_prefix _ _ sub
    have legal := allReplies_suffix (cut ▸ legal)
    have ready := (subst_root_success_abort sub).trans ready
    obtain ⟨⟨r, finalEn⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact post
    obtain ⟨_, write, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    have frame := Rec.nbe.region.Engine.insert_unfolded.rec_mode finalEn.native finalEn.wanted finalEn.aborted
      finalEn.probe finalEn _ _ _ ⟨rfl, rfl, rfl, rfl⟩ write
    exact CancelMemberPost.afterSuccess post rfl frame.2.2.1
  all_goals
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm


private theorem l014_cancel_pi_apply_step (own : Option InputId)
    (x : In Engine.pi_apply.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.pi_apply.index x)
      (members Engine.pi_apply.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, pi, a⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.pi_apply.index = Engine.pi_apply.member from
    member_eq% Engine.pi_apply.index] at run
  obtain ⟨route, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  cases pi
  case Value =>
    obtain ⟨⟨r, last⟩, _, call, step⟩ := bind_call_ok step
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    obtain ⟨_, mapRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective done
    unfold core.result.Result.map at mapRun
    cases r
    case Err =>
      cases Result.ok_injective mapRun
      exact post
    obtain ⟨_, _, mapRun⟩ := bind_eq_ok mapRun
    cases Result.ok_injective mapRun
    exact post
  all_goals
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective ret
    obtain ⟨_, _, finish⟩ := bind_lift_ok finish
    obtain ⟨_, _, packed, finish⟩ := bind_body_ok finish
    rcases out with ⟨r, last⟩
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
    have mode : Rec.RecModeFrame.holds en.native en.wanted en.aborted en.probe
        (r, last) := by cancel_mode done
    exact .quiet (by reads_within) packed (fun _ => mode.2.2.2.1.trans ready)

private def lamArgsExit (en : nbe.Engine) (route : Unit ⊕
    (nbe.Engine × nbe.EnvId × Usize × nbe.EnvId × nbe.V × U32 × Std.Array nbe.V 16#usize ×
      Usize × nbe.V × env.Environment × synthetic.Context) ⊕ Out Engine.eval_lam_args_loop0.index) :
    CancelMemberExit :=
  route.elim (fun _ => cancelExit false en) fun s =>
    s.elim (fun p => cancelExit false p.1) (fun p => cancelExit (resultFailed p.1) p.2)

private theorem l014_cancel_eval_lam_args_loop0_step (own : Option InputId)
    (x : In Engine.eval_lam_args_loop0.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_lam_args_loop0.index x)
      (members Engine.eval_lam_args_loop0.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨args, en, env₁, i, lenv, first, body, pushed, n, v, ev, c⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.eval_lam_args_loop0.index = Engine.eval_lam_args_loop0.member from
    member_eq% Engine.eval_lam_args_loop0.index] at run
  unfold Engine.eval_lam_args_loop0.member at run
  obtain ⟨route, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (lamArgsExit en route) q mid := by
    by_cases more : i > 0#usize
    case neg =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans step)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    obtain ⟨_, _, step⟩ := bind_lift_ok ((evalWith_dite_pos more).symm.trans step)
    obtain ⟨_, _, packed, step⟩ := bind_body_ok step
    refine quiet_read_then_member ?_ packed (member_prefix consumed _ _ step) ?_
    · reads_within
    obtain ⟨_, _, step⟩ := bind_lift_ok step
    obtain ⟨stop, _, step⟩ := bind_lift_ok step
    by_cases done : stop = true
    · obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos done).symm.trans step)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) same.symm
    replace step := (evalWith_dite_neg done).symm.trans step
    iterate 3 obtain ⟨_, _, step⟩ := bind_lift_ok step
    obtain ⟨⟨r, next⟩, _, call, step⟩ := bind_call_ok step
    obtain ⟨_, cut⟩ := body_prefix _ _ packed
    have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact post
    obtain ⟨⟨last, inner, count⟩, roll, ret⟩ := bind_eq_ok ret
    have mode : Rec.RecModeFrame.holds next.native next.wanted next.aborted next.probe
        (last, inner, count) := by cancel_mode roll
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun _ => mode.1.2.2.1.trans (post.1 rfl), fun used cut hit =>
      False.elim ((allFalsePolls_iff_not_hasTruePoll _).mp (post.false_of_success cut rfl) hit)⟩
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  rcases route with _ | _ | _
  · refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ finish) ?_
    obtain ⟨_, _, finish⟩ := bind_lift_ok finish
    obtain ⟨⟨r, _⟩, _, call, finish⟩ := bind_call_ok finish
    have child := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases r <;> cases Result.ok_injective ret <;> exact child
  · have child := ih _ _ _ _ _ (MBody.evalWith_call_ok finish)
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) child.1
      (child.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective ret
  exact post

private theorem l014_cancel_nat_from_whnf_loop_step (own : Option InputId)
    (x : In Engine.nat_from_whnf_loop0.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.nat_from_whnf_loop0.index x)
      (members Engine.nat_from_whnf_loop0.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v, succs, pending, ev, ctx⟩
  intro legal ready
  change en.aborted = false at ready
  rw [show members Engine.nat_from_whnf_loop0.index = Engine.nat_from_whnf_loop0.member from
    member_eq% Engine.nat_from_whnf_loop0.index] at run
  unfold Engine.nat_from_whnf_loop0.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  obtain ⟨s, mid, scan, tail⟩ := MBody.evalWith_bind_ok run
  clear run
  -- The scan reads only through the predecessor's walk; a continuing scan has not refused.
  have hin : CancelMemberPost (s.elim (fun t => cancelExit false t.1)
      (fun u => u.elim (fun a => cancelExit false a.1) (fun p => cancelExit (resultFailed p.1) p.2))) q mid := by
    cases hit
    case some =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok scan
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      split at ret
      · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        split at ret
        · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
          cases Result.ok_injective ret
          exact .noReads (fun h => by cases h) stop.symm
        · cases Result.ok_injective ret
          exact .noReads (fun _ => ready) stop.symm
      · cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
    obtain ⟨_, _, scan⟩ := bind_lift_ok scan
    obtain ⟨val, read, scan⟩ := bind_lift_ok scan
    clear read
    obtain ⟨s1, mid1, scan1, map1⟩ := MBody.evalWith_bind_ok scan
    obtain ⟨hmap1, e1⟩ := MBody.evalWith_lift_ok map1
    rw [e1]
    have stop1 : s1 = .inl () → mid1 = q →
        CancelMemberPost (s.elim (fun t => cancelExit false t.1)
          (fun u => u.elim (fun a => cancelExit false a.1) (fun p => cancelExit (resultFailed p.1) p.2))) q mid1 := by
      rintro rfl rfl
      cases Result.ok_injective hmap1
      exact .noReads (fun _ => ready) rfl
    cases val
    case Neutral h sp =>
      cases h
      case Const n ls cls =>
        cases cls
        case Constructor =>
          obtain ⟨_, _, scan1⟩ := bind_lift_ok scan1
          obtain ⟨route, zero, scan1⟩ := bind_lift_ok scan1
          obtain ⟨s3, mid3, scan3, map3⟩ := MBody.evalWith_bind_ok scan1
          obtain ⟨hmap3, e3⟩ := MBody.evalWith_lift_ok map3
          rw [e3]
          cases route
          case inr =>
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok scan3
            split at zero
            · split at zero
              · obtain ⟨gate, hgate, zero⟩ := bind_eq_ok zero
                cases gate with
                | inl _ =>
                  obtain ⟨_, _, zero⟩ := bind_eq_ok zero
                  cases Result.ok_injective zero
                  cases Result.ok_injective ret
                  cases Result.ok_injective hmap3
                  cases Result.ok_injective hmap1
                  exact .noReads (fun _ => ready) stop.symm
                | inr p =>
                  obtain ⟨f, s1, rfl⟩ : ∃ f s1, p = (.Err f, s1) := by
                    split at hgate
                    · split at hgate
                      · obtain ⟨⟨f, s1⟩, _, hgate⟩ := bind_eq_ok hgate
                        exact ⟨f, s1, (Sum.inr.inj (Result.ok_injective hgate)).symm⟩
                      · cases Result.ok_injective hgate
                    · cases Result.ok_injective hgate
                  cases Result.ok_injective zero
                  cases Result.ok_injective ret
                  cases Result.ok_injective hmap3
                  cases Result.ok_injective hmap1
                  exact .noReads (fun h => by cases h) stop.symm
              · cases Result.ok_injective zero
            · cases Result.ok_injective zero
          obtain ⟨isSucc, _, scan3⟩ := bind_lift_ok scan3
          obtain ⟨s4, mid4, scan4, map4⟩ := MBody.evalWith_bind_ok scan3
          obtain ⟨hmap4, e4⟩ := MBody.evalWith_lift_ok map4
          rw [e4]
          have stop4 : s4 = .inl () → mid4 = q →
              CancelMemberPost (s.elim (fun t => cancelExit false t.1)
                (fun u => u.elim (fun a => cancelExit false a.1)
                  (fun p => cancelExit (resultFailed p.1) p.2))) q mid4 := by
            rintro rfl rfl
            cases Result.ok_injective hmap4
            cases Result.ok_injective hmap3
            cases Result.ok_injective hmap1
            exact .noReads (fun _ => ready) rfl
          by_cases yes : isSucc = true
          case neg =>
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans scan4)
            exact stop4 (Result.ok_injective ret).symm stop
          replace scan4 := (evalWith_dite_pos yes).symm.trans scan4
          obtain ⟨_, _, scan4⟩ := bind_lift_ok scan4
          obtain ⟨len, _, scan4⟩ := bind_lift_ok scan4
          by_cases one : len = 1#u32
          case neg =>
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg one).symm.trans scan4)
            exact stop4 (Result.ok_injective ret).symm stop
          replace scan4 := (evalWith_dite_pos one).symm.trans scan4
          iterate 8 obtain ⟨_, _, scan4⟩ := bind_lift_ok scan4
          obtain ⟨⟨closed, first⟩, check, scan4⟩ := bind_lift_ok scan4
          have live := (closed_abort check).trans ready
          by_cases isClosed : closed = true
          case neg =>
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg isClosed).symm.trans scan4)
            cases Result.ok_injective ret
            cases Result.ok_injective hmap4
            cases Result.ok_injective hmap3
            cases Result.ok_injective hmap1
            exact .noReads (fun _ => live) stop.symm
          replace scan4 := (evalWith_dite_pos isClosed).symm.trans scan4
          iterate 2 obtain ⟨_, _, scan4⟩ := bind_lift_ok scan4
          obtain ⟨neutral, _, scan4⟩ := bind_lift_ok scan4
          by_cases walk : neutral = true
          case neg =>
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg walk).symm.trans scan4)
            cases Result.ok_injective ret
            cases Result.ok_injective hmap4
            cases Result.ok_injective hmap3
            cases Result.ok_injective hmap1
            exact .noReads (fun _ => live) stop.symm
          obtain ⟨⟨r, last⟩, q1, call, scan4⟩ := bind_call_ok ((evalWith_dite_pos walk).symm.trans scan4)
          have post := (ih _ _ _ _ _ call).2 legal live
          obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok scan4
          cases r
          case Err =>
            cases Result.ok_injective ret
            cases Result.ok_injective hmap4
            cases Result.ok_injective hmap3
            cases Result.ok_injective hmap1
            exact post
          case Ok =>
            cases Result.ok_injective ret
            cases Result.ok_injective hmap4
            cases Result.ok_injective hmap3
            cases Result.ok_injective hmap1
            exact post
        all_goals
          obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok scan1
          exact stop1 (Result.ok_injective ret).symm stop
      all_goals
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok scan1
        exact stop1 (Result.ok_injective ret).symm stop
    all_goals
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok scan1
      exact stop1 (Result.ok_injective ret).symm stop
  cases s with
  | inl t =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok tail
    cases Result.ok_injective ret
    exact hin
  | inr u =>
    cases u with
    | inr p =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok tail
      cases Result.ok_injective ret
      exact hin
    | inl a =>
      obtain ⟨_, cut⟩ := member_prefix consumed _ _ scan
      have child := ih _ _ _ _ _ (MBody.evalWith_call_ok tail)
      exact cancel_compose_after_false cut (hin.false_of_success cut rfl) child.1
        (child.2 (allReplies_suffix (cut ▸ legal)) (hin.1 rfl))

set_option hygiene false in
local macro "cancel_family_arguments " x:ident : tactic => `(tactic| (
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases ($x) with ⟨iter, en, left, right⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (out.elim (cancelExit false) (fun p => cancelExit (resultFailed p.1) p.2.1)) q rest
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ready
  cases r
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  rename_i equal
  by_cases yes : equal = true
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := consumed _ _ _ _ _ call
  have child := ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos yes).symm.trans run))
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) child.1
    (child.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))))

private theorem l014_cancel_constructor_of_family_loop_step (own : Option InputId)
    (x : In Engine.constructor_of_family_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.constructor_of_family_loop.index x)
      (members Engine.constructor_of_family_loop.index x) := by
  rw [show members Engine.constructor_of_family_loop.index = Engine.constructor_of_family_loop.member from
    member_eq% Engine.constructor_of_family_loop.index]
  unfold Engine.constructor_of_family_loop.member
  cancel_family_arguments x

private theorem l014_cancel_same_family_instance_loop_step (own : Option InputId)
    (x : In Engine.same_family_instance_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.same_family_instance_loop.index x)
      (members Engine.same_family_instance_loop.index x) := by
  rw [show members Engine.same_family_instance_loop.index = Engine.same_family_instance_loop.member from
    member_eq% Engine.same_family_instance_loop.index]
  unfold Engine.same_family_instance_loop.member
  cancel_family_arguments x

private theorem levels_eq_loop_abort {en : nbe.Engine} {a b : nbe.List} {iter : core.ops.range.Range Usize}
    {out : nbe.Engine ⊕ nbe.Engine} {q rest : Cursor pureSignature}
    (run : (Engine.levels_eq_loop iter en a b).eval (Engine.levels_eq_loop iter en a b).entry q =
      .ok (out, rest)) : (out.elim id id).aborted = en.aborted := by
  rw [Engine.levels_eq_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.ops.range.Range Usize × nbe.Engine × nbe.List × nbe.List) _
      (r : nbe.Engine ⊕ nbe.Engine) _ => (r.elim id id).aborted = p.2.1.aborted)
    _ ?_ () (iter, en, a, b) q out rest run
  intro _ ⟨it, self, left, right⟩ calls ih start result stop step
  obtain ⟨⟨item, it'⟩, _, step⟩ := bind_lift_ok step
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok step).1
    rfl
  iterate 6 obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨⟨same, next⟩, mid, eq, step⟩ := bind_body_ok step
  by_cases yes : same = true
  · exact (ih () (it', next, left, right) mid result stop
      (MBody.evalWith_call_ok ((evalWith_dite_pos yes).symm.trans step))).trans (level_eq_abort eq)
  cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans step)).1
  exact level_eq_abort eq

private theorem levels_eq_abort {en next : nbe.Engine} {a b : nbe.List}
    {q rest : Cursor pureSignature} {answer : Bool}
    (run : (Engine.levels_eq en a b).eval (Engine.levels_eq en a b).entry q =
      .ok ((answer, next), rest)) : next.aborted = en.aborted := by
  rw [Engine.levels_eq.eq_body] at run
  obtain ⟨same, _, run⟩ := body_bind_lift_ok run
  by_cases yes : same = true
  · cases Result.ok_injective (body_lift_ok ((body_dite_pos yes).symm.trans run)).1
    rfl
  obtain ⟨_, _, run⟩ := body_bind_lift_ok ((body_dite_neg yes).symm.trans run)
  obtain ⟨s, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨s', _, run⟩ := body_bind_lift_ok run
  by_cases mismatch : (s.len != s'.len) = true
  · cases Result.ok_injective (body_lift_ok ((body_dite_pos mismatch).symm.trans run)).1
    rfl
  obtain ⟨out, _, loop, run⟩ := body_bind_ok ((body_dite_neg mismatch).symm.trans run)
  have frame := levels_eq_loop_abort loop
  cases out <;> cases Result.ok_injective (body_lift_ok run).1 <;> exact frame

set_option hygiene false in
local macro "family_stop" : tactic => `(tactic| (
  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective ret
  exact .noReads (fun _ => ready) stop.symm))

set_option hygiene false in
local macro "family_levels" : tactic => `(tactic| (
  obtain ⟨⟨equal, first⟩, _, levelsRun, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ levelsRun (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ levelsRun
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := (levels_eq_abort levelsRun).trans ready
  by_cases sameLevels : equal = true
  case neg =>
    replace run := (evalWith_dite_neg sameLevels).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos sameLevels).symm.trans run))

set_option hygiene false in
local macro "family_finish" : tactic => `(tactic| (
  obtain ⟨res, _, loop, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ loop).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases res <;> cases Result.ok_injective ret <;> exact post))

private theorem l014_cancel_constructor_of_family_step (own : Option InputId)
    (x : In Engine.constructor_of_family.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.constructor_of_family.index x)
      (members Engine.constructor_of_family.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, induct, levels, sp, params, expected⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.constructor_of_family.index = Engine.constructor_of_family.member from
    member_eq% Engine.constructor_of_family.index] at run
  unfold Engine.constructor_of_family.member at run
  checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, read, run⟩ := bind_lift_ok run
  clear read
  cases v
  case Neutral h esp =>
    cases h
    case Const n ls cls =>
      by_cases wrong : (n != induct) = true
      · replace run := (evalWith_dite_pos wrong).symm.trans run
        family_stop
      replace run := (evalWith_dite_neg wrong).symm.trans run
      iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨size, _, run⟩ := bind_lift_ok run
      by_cases small : size < params
      · replace run := (evalWith_dite_pos small).symm.trans run
        family_stop
      replace run := (evalWith_dite_neg small).symm.trans run
      family_levels
      iterate 6 obtain ⟨_, _, run⟩ := bind_lift_ok run
      family_finish
    all_goals family_stop
  all_goals family_stop

private theorem l014_cancel_same_family_instance_step (own : Option InputId)
    (x : In Engine.same_family_instance.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.same_family_instance.index x)
      (members Engine.same_family_instance.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, actual, expected⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.same_family_instance.index = Engine.same_family_instance.member from
    member_eq% Engine.same_family_instance.index] at run
  unfold Engine.same_family_instance.member at run
  iterate 2 checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, read, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨right, read', run⟩ := bind_lift_ok run
  clear read read'
  cases left with
  | Neutral h asp =>
    cases right with
    | Neutral h' esp =>
      cases h with
      | Const n ls cls =>
        cases h' with
        | Const n' ls' cls' =>
          by_cases wrong : (n != n') = true
          · replace run := (evalWith_dite_pos wrong).symm.trans run
            family_stop
          replace run := (evalWith_dite_neg wrong).symm.trans run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨i, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨j, _, run⟩ := bind_lift_ok run
          by_cases mismatch : (i != j) = true
          · replace run := (evalWith_dite_pos mismatch).symm.trans run
            family_stop
          replace run := (evalWith_dite_neg mismatch).symm.trans run
          family_levels
          iterate 9 obtain ⟨_, _, run⟩ := bind_lift_ok run
          family_finish
        | _ => family_stop
      | _ => family_stop
    | _ => family_stop
  | _ => family_stop

set_option hygiene false in
local macro "cancel_decl_read" : tactic => `(tactic| (
  obtain ⟨⟨r, first⟩, _, decl, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ decl (member_prefix consumed _ _ run) ?_
  · reads_within
  cases r
  case Err =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun h => by cases h) stop.symm
  rename_i d
  have same := decl_success_frame decl
  subst first
  obtain ⟨_, cut⟩ := body_prefix _ _ decl
  have legal := allReplies_suffix (cut ▸ legal)))

private theorem l014_cancel_declared_signature_step (own : Option InputId)
    (x : In Engine.declared_signature.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.declared_signature.index x)
      (members Engine.declared_signature.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, n⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.declared_signature.index = Engine.declared_signature.member from
    member_eq% Engine.declared_signature.index] at run
  unfold Engine.declared_signature.member at run
  cancel_decl_read
  obtain ⟨⟨levels, u⟩, _, params, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ params (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ params
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨ids, listed⟩, step, run⟩ := bind_lift_ok run
  have kept := Rec.nbe.Engine.list.rec_mode en.native en.wanted en.aborted en.probe
    { en with s := { en.s with u } } levels.deref (ids, listed) ⟨rfl, rfl, rfl, rfl⟩ step
  have ready : listed.aborted = false := kept.2.2.2.1.trans ready
  checked_child
  exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready

private theorem l014_cancel_conv_spines_loop_step (own : Option InputId)
    (x : In Engine.conv_spines_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_spines_loop.index x)
      (members Engine.conv_spines_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨iter, en, args⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (out.elim (cancelExit false) (fun p => cancelExit (resultFailed p.1) p.2.1)) q rest
  rw [show members Engine.conv_spines_loop.index = Engine.conv_spines_loop.member from
    member_eq% Engine.conv_spines_loop.index] at run
  unfold Engine.conv_spines_loop.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none => family_stop
  obtain ⟨route, skip, run⟩ := bind_lift_ok run
  cases route
  case inr =>
    split at skip
    case isFalse => cases Result.ok_injective skip
    iterate 2 obtain ⟨_, _, skip⟩ := bind_eq_ok skip
    split at skip <;> cases Result.ok_injective skip
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨different, _, run⟩ := bind_lift_ok run
  obtain ⟨branch, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  by_cases ne : different = true
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg ne).symm.trans step)
    cases Result.ok_injective ret
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok finish)).2 legal ready
  obtain ⟨⟨r, first⟩, _, call, step⟩ := bind_call_ok ((evalWith_dite_pos ne).symm.trans step)
  have post := (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
  cases r
  case Err =>
    cases Result.ok_injective ret
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective done
    exact post
  rename_i equal
  cases equal
  case false =>
    cases Result.ok_injective ret
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective done
    exact post
  cases Result.ok_injective ret
  obtain ⟨_, cut⟩ := consumed _ _ _ _ _ call
  have child := ih _ _ _ _ _ (MBody.evalWith_call_ok finish)
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) child.1
    (child.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem l014_cancel_conv_spines_step (own : Option InputId)
    (x : In Engine.conv_spines.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_spines.index x)
      (members Engine.conv_spines.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, x, y⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv_spines.index = Engine.conv_spines.member from
    member_eq% Engine.conv_spines.index] at run
  unfold Engine.conv_spines.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨right, _, run⟩ := bind_lift_ok run
  by_cases same : left.2 = right.2
  · replace run := (evalWith_dite_pos same).symm.trans run
    family_stop
  replace run := (evalWith_dite_neg same).symm.trans run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len', _, run⟩ := bind_lift_ok run
  by_cases mismatch : (len != len') = true
  · replace run := (evalWith_dite_pos mismatch).symm.trans run
    family_stop
  replace run := (evalWith_dite_neg mismatch).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (route.elim (fun p => cancelExit false p.1)
      (fun p => cancelExit (resultFailed p.1) p.2)) q mid := by
    cases node
    case Neutral =>
      rename_i head _
      cases head
      case Const =>
        obtain ⟨⟨r, first⟩, _, call, step⟩ := bind_call_ok step
        have child := (ih _ _ _ _ _ call).2 legal ready
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
        cases r
        case Err =>
          cases Result.ok_injective ret
          exact child
        obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        exact child
      all_goals
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok step
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
    all_goals
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
  cases route
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := post.1 rfl
  family_finish

private theorem l014_cancel_static_proof_step (own : Option InputId)
    (x : In Engine.static_proof.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.static_proof.index x)
      (members Engine.static_proof.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, v⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.static_proof.index = Engine.static_proof.member from
    member_eq% Engine.static_proof.index] at run
  unfold Engine.static_proof.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    cases h
    case Var =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      split at ret
      · iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        split at ret <;> cases Result.ok_injective ret <;> exact .noReads (fun _ => ready) stop.symm
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    case Const =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨k, _, run⟩ := bind_lift_ok run
      by_cases over : k ≥ 64#u32
      · replace run := (evalWith_dite_pos over).symm.trans run
        family_stop
      obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_neg over).symm.trans run)
      have post := (ih _ _ _ _ _ call).2 legal ready
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases r
      case Err =>
        cases Result.ok_injective ret
        exact post
      iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact post
    case Let =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      split at ret
      · iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        split at ret <;> cases Result.ok_injective ret <;> exact .noReads (fun _ => ready) stop.symm
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    all_goals
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      split at ret <;> (cases Result.ok_injective ret; exact .noReads (fun _ => ready) stop.symm)
  all_goals family_stop

set_option hygiene false in
local macro "cancel_stop_if_true" : tactic => `(tactic| (
  obtain ⟨stop, _, run⟩ := bind_lift_ok run
  by_cases yes : stop = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    family_stop
  replace run := (evalWith_dite_neg yes).symm.trans run))

private theorem l014_cancel_proof_irrelevant_step (own : Option InputId)
    (x : In Engine.proof_irrelevant.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.proof_irrelevant.index x)
      (members Engine.proof_irrelevant.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, x, y⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.proof_irrelevant.index = Engine.proof_irrelevant.member from
    member_eq% Engine.proof_irrelevant.index] at run
  unfold Engine.proof_irrelevant.member at run
  iterate 2
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    cancel_stop_if_true
  iterate 2
    checked_child
    cancel_stop_if_true
  iterate 2 checked_child
  rename_i isProp _
  by_cases yes : isProp = true
  case neg =>
    replace run := (evalWith_dite_neg yes).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos yes).symm.trans run
  checked_child
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  obtain ⟨_, mapRun, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  unfold core.result.Result.map at mapRun
  cases r
  case Err =>
    cases Result.ok_injective mapRun
    exact post
  obtain ⟨_, _, mapRun⟩ := bind_eq_ok mapRun
  cases Result.ok_injective mapRun
  exact post

private theorem l014_cancel_conv_structure_fields_loop_step (own : Option InputId)
    (x : In Engine.conv_structure_fields_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_structure_fields_loop.index x)
      (members Engine.conv_structure_fields_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨iter, en, args⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (out.elim (cancelExit false) (fun p => cancelExit (resultFailed p.1) p.2.1)) q rest
  rw [show members Engine.conv_structure_fields_loop.index = Engine.conv_structure_fields_loop.member from
    member_eq% Engine.conv_structure_fields_loop.index] at run
  unfold Engine.conv_structure_fields_loop.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none => family_stop
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  checked_child
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  checked_child
  rename_i equal _
  by_cases yes : equal = true
  · exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos yes).symm.trans run))).2 legal ready
  replace run := (evalWith_dite_neg yes).symm.trans run
  family_stop

private theorem l014_cancel_conv_structure_fields_step (own : Option InputId)
    (x : In Engine.conv_structure_fields.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_structure_fields.index x)
      (members Engine.conv_structure_fields.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, x, y, induct, params, fields⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv_structure_fields.index = Engine.conv_structure_fields.member from
    member_eq% Engine.conv_structure_fields.index] at run
  unfold Engine.conv_structure_fields.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨size, _, run⟩ := bind_lift_ok run
    obtain ⟨arity, _, run⟩ := bind_lift_ok run
    by_cases wrong : (size != arity) = true
    · replace run := (evalWith_dite_pos wrong).symm.trans run
      family_stop
    replace run := (evalWith_dite_neg wrong).symm.trans run
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    family_finish
  all_goals family_stop

private theorem l014_cancel_conv_structure_eta_loop_step (own : Option InputId)
    (x : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x)
      (members Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨iter, en, saved, induct, params, fields, x, y, t⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index = Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member from
    member_eq% Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index] at run
  unfold Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none => exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases over : depth ≥ en.depth_limit
  · replace run := (evalWith_dite_pos over).symm.trans run
    reject_lifted_error
  replace run := (evalWith_dite_neg over).symm.trans run
  checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    replace run := (evalWith_dite_neg isPi).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos isPi).symm.trans run
  checked_child
  obtain ⟨⟨_, bound⟩, fresh, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  have ready : bound.aborted = false :=
    (Rec.nbe.Engine.fresh.rec_mode next.native next.wanted next.aborted next.probe
      next _ _ _ ⟨rfl, rfl, rfl, rfl⟩ fresh).2.2.2.1.trans ready
  iterate 3 checked_child
  exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready

private theorem l014_cancel_conv_structure_eta_writeback_step (own : Option InputId)
    (x : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x)
      (members Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro calls ih q out rest run
  refine ⟨member_prefix (fun i y q w mid call => (ih i y q w mid call).1) _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index = Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member from
    member_eq% Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  rcases x with ⟨⟨vx, vy, vt, applied, arity, en, saved, induct, params, fields⟩, ⟨⟩⟩
  unfold Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member at run
  dsimp only at run
  obtain ⟨⟨res, enOut⟩, mid, call, finish⟩ := MBody.evalWith_bind_ok run
  obtain ⟨returned, rfl⟩ := MBody.evalWith_lift_ok finish
  cases Result.ok_injective returned
  exact (ih Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index
    ({ start := applied, «end» := arity }, en, saved, induct, params, fields, vx, vy, vt) q
    (res, enOut) rest (MBody.evalWith_call_ok call)).2 legal ready

private theorem l014_cancel_conv_unit_step (own : Option InputId)
    (x : In Engine.conv_unit.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_unit.index x)
      (members Engine.conv_unit.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, x, y⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv_unit.index = Engine.conv_unit.member from
    member_eq% Engine.conv_unit.index] at run
  unfold Engine.conv_unit.member at run
  iterate 2
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    cancel_stop_if_true
  iterate 2 checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    cases h
    case Const n ls cls =>
      cases cls
      case Inductive =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨structureTest, _, test, run⟩ := bind_body_ok run
        refine quiet_read_then_member ?_ test (member_prefix consumed _ _ run) ?_
        · reads_within
        obtain ⟨_, cut⟩ := body_prefix _ _ test
        have legal := allReplies_suffix (cut ▸ legal)
        by_cases structureOK : structureTest = true
        case neg =>
          replace run := (evalWith_dite_neg structureOK).symm.trans run
          family_stop
        replace run := (evalWith_dite_pos structureOK).symm.trans run
        cancel_decl_read
        dsimp only at run
        cases kind : d.kind <;> rw [kind] at run
        case Inductive params indices ctors b b1 ix v result last =>
          iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨size, _, run⟩ := bind_lift_ok run
          by_cases wrong : (size != params) = true
          · replace run := (evalWith_dite_pos wrong).symm.trans run
            family_stop
          replace run := (evalWith_dite_neg wrong).symm.trans run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          cancel_decl_read
          obtain ⟨empty, _, run⟩ := bind_lift_ok run
          by_cases unit : empty = true
          case neg =>
            replace run := (evalWith_dite_neg unit).symm.trans run
            family_stop
          replace run := (evalWith_dite_pos unit).symm.trans run
          checked_child
          exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
        all_goals family_stop
      all_goals family_stop
    all_goals family_stop
  all_goals family_stop

private theorem l014_cancel_conv_structure_eta_step (own : Option InputId)
    (x : In Engine.conv_structure_eta.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_structure_eta.index x)
      (members Engine.conv_structure_eta.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, x, y⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv_structure_eta.index = Engine.conv_structure_eta.member from
    member_eq% Engine.conv_structure_eta.index] at run
  unfold Engine.conv_structure_eta.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    cases h
    case Const n ls cls =>
      obtain ⟨isOp, _, run⟩ := bind_lift_ok run
      by_cases opq : isOp = true
      · replace run := (evalWith_dite_pos opq).symm.trans run
        cancel_decl_read
        family_stop
      replace run := (evalWith_dite_neg opq).symm.trans run
      obtain ⟨notCtor, _, run⟩ := bind_lift_ok run
      by_cases nc : notCtor = true
      · replace run := (evalWith_dite_pos nc).symm.trans run
        family_stop
      replace run := (evalWith_dite_neg nc).symm.trans run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      cancel_stop_if_true
      cancel_decl_read
      dsimp only at run
      cases kind : d.kind <;> rw [kind] at run
      case Constructor =>
        obtain ⟨arity, _, run⟩ := bind_lift_ok run
        iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨applied, _, run⟩ := bind_lift_ok run
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨structureTest, _, test, run⟩ := bind_body_ok run
        refine quiet_read_then_member ?_ test (member_prefix consumed _ _ run) ?_
        · reads_within
        obtain ⟨_, cut⟩ := body_prefix _ _ test
        have legal := allReplies_suffix (cut ▸ legal)
        by_cases structureOK : structureTest = true
        case neg =>
          replace run := (evalWith_dite_neg structureOK).symm.trans run
          family_stop
        replace run := (evalWith_dite_pos structureOK).symm.trans run
        by_cases over : applied > arity
        · replace run := (evalWith_dite_pos over).symm.trans run
          family_stop
        replace run := (evalWith_dite_neg over).symm.trans run
        iterate 3 checked_child
        rename_i equal _
        by_cases yes : equal = true
        case neg =>
          replace run := (evalWith_dite_neg yes).symm.trans run
          family_stop
        replace run := (evalWith_dite_pos yes).symm.trans run
        obtain ⟨⟨res, c2, back⟩, _, call, run⟩ := bind_call_ok run
        have post := (ih _ _ _ _ _ call).2 legal ready
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective ret
        exact post
      all_goals family_stop
    all_goals family_stop
  all_goals family_stop

private theorem l014_cancel_conv_eta_closure_step (own : Option InputId)
    (x : In Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index x)
      (members Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨⟨x, y⟩, en, arg⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index = Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.member from
    member_eq% Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.index] at run
  unfold Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once.member at run
  iterate 2 checked_child
  exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready

set_option hygiene false in
local macro "cancel_under_tail" : tactic => `(tactic| (
  obtain ⟨⟨arg, fresh⟩, make, run⟩ := bind_lift_ok run
  have mode := Rec.nbe.Engine.fresh.rec_mode next.native next.wanted next.aborted next.probe
    next next.d _ (arg, fresh) ⟨rfl, rfl, rfl, rfl⟩ make
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, inner⟩, _, call, run⟩ := bind_call_ok run
  have innerPost : CancelMemberPost (cancelExit (resultFailed r) inner) mid _ :=
    (ih _ _ _ _ _ call).2 legal (mode.2.2.2.1.trans ready)
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  obtain ⟨decr, _, ret⟩ := bind_eq_ok ret
  obtain ⟨failed, _, ret⟩ := bind_eq_ok ret
  by_cases err : failed = true
  · rw [ite_eq_left err] at ret
    obtain ⟨⟨_, _⟩, failure, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact binder_failure_cancel_post (en := { inner with d := decr }) innerPost failure
  rw [ite_eq_right err] at ret
  cases Result.ok_injective ret
  exact innerPost))

private theorem l014_cancel_conv_eta_step (own : Option InputId)
    (x : In Engine.conv_eta.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_eta.index x)
      (members Engine.conv_eta.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, x, y⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv_eta.index = Engine.conv_eta.member from
    member_eq% Engine.conv_eta.index] at run
  unfold Engine.conv_eta.member at run
  iterate 2 checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    replace run := (evalWith_dite_neg isPi).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos isPi).symm.trans run
  iterate 3 checked_child
  rename_i equal _
  by_cases yes : equal = true
  case neg =>
    replace run := (evalWith_dite_neg yes).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos yes).symm.trans run
  cancel_under_tail

private theorem l014_cancel_major_premise_loop_step (own : Option InputId)
    (x : In Engine.major_premise_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.major_premise_loop.index x)
      (members Engine.major_premise_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨args, iter, en, n, ls, ty⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (out.elim (fun p => cancelExit (resultFailed p.1) p.2)
    (fun p => cancelExit (resultFailed p.1) p.2)) q rest
  rw [show members Engine.major_premise_loop.index = Engine.major_premise_loop.member from
    member_eq% Engine.major_premise_loop.index] at run
  unfold Engine.major_premise_loop.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item <;> checked_child
  all_goals
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨pi, _, run⟩ := bind_lift_ok run
    by_cases isPi : pi = true
    case neg =>
      replace run := (evalWith_dite_neg isPi).symm.trans run
      try obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨_, _⟩, _, diag, run⟩ := bind_body_ok run
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .quiet (by reads_within) diag (fun h => by cases h)
    replace run := (evalWith_dite_pos isPi).symm.trans run
  · obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  · checked_child
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready

private theorem l014_cancel_fields_are_proofs_step (own : Option InputId)
    (x : In Engine.fields_are_proofs.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.fields_are_proofs.index x)
      (members Engine.fields_are_proofs.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, ty⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.fields_are_proofs.index = Engine.fields_are_proofs.member from
    member_eq% Engine.fields_are_proofs.index] at run
  unfold Engine.fields_are_proofs.member at run
  checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    replace run := (evalWith_dite_neg isPi).symm.trans run
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    repeat' split at ret
    all_goals
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
  replace run := (evalWith_dite_pos isPi).symm.trans run
  iterate 2 checked_child
  rename_i equal _
  by_cases yes : equal = true
  case neg =>
    replace run := (evalWith_dite_neg yes).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos yes).symm.trans run
  cancel_under_tail

private theorem l014_cancel_proof_only_structure_loop_step (own : Option InputId)
    (x : In Engine.proof_only_structure_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.proof_only_structure_loop.index x)
      (members Engine.proof_only_structure_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨iter, en, ty, start⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (out.elim (fun p => cancelExit (resultFailed p.1) p.2)
    (fun p => cancelExit (resultFailed p.1) p.2.1)) q rest
  rw [show members Engine.proof_only_structure_loop.index = Engine.proof_only_structure_loop.member from
    member_eq% Engine.proof_only_structure_loop.index] at run
  unfold Engine.proof_only_structure_loop.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    replace run := (evalWith_dite_neg isPi).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos isPi).symm.trans run
  checked_child
  exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready

private theorem l014_cancel_proof_only_structure_step (own : Option InputId)
    (x : In Engine.proof_only_structure.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.proof_only_structure.index x)
      (members Engine.proof_only_structure.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, induct, ls, sp⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.proof_only_structure.index = Engine.proof_only_structure.member from
    member_eq% Engine.proof_only_structure.index] at run
  unfold Engine.proof_only_structure.member at run
  cancel_decl_read
  dsimp only at run
  cases kind : d.kind <;> rw [kind] at run
  case Inductive =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    checked_child
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    family_finish
  all_goals family_stop

private theorem l014_cancel_telescope_signature_step (own : Option InputId)
    (x : In Engine.telescope_signature.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.telescope_signature.index x)
      (members Engine.telescope_signature.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, ty, k⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.telescope_signature.index = Engine.telescope_signature.member from
    member_eq% Engine.telescope_signature.index] at run
  unfold Engine.telescope_signature.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  by_cases full : k ≥ 64#u32
  · replace run := (evalWith_dite_pos full).symm.trans run
    family_stop
  replace run := (evalWith_dite_neg full).symm.trans run
  checked_child
  obtain ⟨⟨zero, first⟩, start, eq, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ eq (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ eq
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := (level_eq_abort eq).trans ready
  obtain ⟨⟨marked, sig⟩, pos, mark, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (cancelExit false marked) start pos := by
    by_cases yes : zero = true
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans mark)
      iterate 4 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    obtain ⟨_, _, test, mark⟩ := bind_body_ok ((evalWith_dite_neg yes).symm.trans mark)
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok mark
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact .quiet (by reads_within) test (fun _ => ready)
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ mark
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : marked.aborted = false := post.1 rfl
  checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    replace run := (evalWith_dite_neg isPi).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos isPi).symm.trans run
  iterate 2 checked_child
  obtain ⟨⟨_, next⟩, mid, eq, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ eq (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ eq
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := (level_eq_abort eq).trans ready
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  checked_under_post
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases res
  case Err =>
    cases Result.ok_injective ret
    exact endPost
  iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact endPost

private theorem l014_cancel_type_level_closure_step (own : Option InputId)
    (x : In Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index x)
      (members Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨ty, en⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index = Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member from
    member_eq% Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index] at run
  unfold Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at run
  checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral =>
    checked_child
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
  case Pi | LamType =>
    iterate 2 checked_child
    checked_under
    obtain ⟨⟨_, _⟩, _, imaxRun, run⟩ := bind_body_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .quiet (by reads_within) imaxRun (fun _ => endPost.1 rfl)
  case «Sort» =>
    obtain ⟨⟨_, _⟩, _, succRun, run⟩ := bind_body_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .quiet (by reads_within) succRun (fun _ => ready)
  all_goals reject_lifted_error

private theorem l014_cancel_k_constructor_step (own : Option InputId)
    (x : In Engine.k_constructor.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.k_constructor.index x)
      (members Engine.k_constructor.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, induct, params, major⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.k_constructor.index = Engine.k_constructor.member from
    member_eq% Engine.k_constructor.index] at run
  unfold Engine.k_constructor.member at run
  iterate 2 checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    cases h
    case Const n ls cls =>
      by_cases wrong : (n != induct) = true
      · replace run := (evalWith_dite_pos wrong).symm.trans run
        family_stop
      replace run := (evalWith_dite_neg wrong).symm.trans run
      iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨size, _, run⟩ := bind_lift_ok run
      by_cases small : size < params
      · replace run := (evalWith_dite_pos small).symm.trans run
        family_stop
      replace run := (evalWith_dite_neg small).symm.trans run
      cancel_decl_read
      dsimp only at run
      cases kind : d.kind <;> rw [kind] at run
      case Inductive =>
        obtain ⟨ctor, _, run⟩ := bind_lift_ok run
        cases ctor
        case none => family_stop
        obtain ⟨⟨_, _⟩, _, mk, run⟩ := bind_body_ok run
        refine quiet_read_then_member ?_ mk (member_prefix consumed _ _ run) ?_
        · reads_within
        obtain ⟨_, cut⟩ := body_prefix _ _ mk
        have legal := allReplies_suffix (cut ▸ legal)
        have ready := (constant_abort_frame mk).trans ready
        iterate 5 obtain ⟨_, _, run⟩ := bind_lift_ok run
        iterate 2 checked_child
        obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
        have post := (ih _ _ _ _ _ call).2 legal ready
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
        cases r
        case Err =>
          cases Result.ok_injective ret
          exact post
        rename_i equal
        cases equal <;> cases Result.ok_injective ret <;> exact post
      all_goals family_stop
    all_goals family_stop
  all_goals family_stop

private theorem nat_constructor_abort {en next : nbe.Engine} {v value : nbe.V}
    {q rest : Cursor pureSignature}
    (run : (Engine.nat_constructor en v).eval (Engine.nat_constructor en v).entry q =
      .ok ((.Ok value, next), rest)) : next.aborted = en.aborted := by
  rw [Engine.nat_constructor.eq_body] at run
  iterate 4 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨zero, _, run⟩ := body_bind_lift_ok run
  by_cases yes : zero = true
  case' pos => replace run := (body_dite_pos yes).symm.trans run
  case' neg => replace run := (body_dite_neg yes).symm.trans run
  all_goals
    obtain ⟨⟨r, first⟩, _, known, run⟩ := body_bind_ok run
    cases r
    case Err => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    have same := known_success_frame known
    subst first
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, named⟩, _, mk, run⟩ := body_bind_ok run
    have finish := (body_lift_ok run).1
    have mode : Rec.RecModeFrame.holds named.native named.wanted named.aborted named.probe
        ((core.result.Result.Ok value : core.result.Result nbe.V nbe.Fail), next) := by cancel_mode finish
    exact mode.2.2.2.1.trans (named_abort_frame mk)

set_option hygiene false in
local macro "cancel_map_step" : tactic => `(tactic| (
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  obtain ⟨_, mapRun, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  unfold core.result.Result.map at mapRun
  cases r
  case Err =>
    cases Result.ok_injective mapRun
    exact post
  obtain ⟨_, _, mapRun⟩ := bind_eq_ok mapRun
  cases Result.ok_injective mapRun
  exact post))

set_option hygiene false in
local macro "cancel_cold_nat" : tactic => `(tactic| (
  obtain ⟨⟨r, first⟩, _, mk, run⟩ := bind_body_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact .quiet (by reads_within) mk (fun h => by cases h)
  cases Result.ok_injective ret
  exact .quiet (by reads_within) mk (fun _ => (nat_constructor_abort mk).trans ready)))

set_option hygiene false in
local macro "cancel_cold_string" : tactic => `(tactic| (
  checked_child
  rename_i expanded _
  cases expanded
  case none => family_stop
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r <;> cases Result.ok_injective ret <;> exact post))

set_option hygiene false in
local macro "cancel_cold_eta" : tactic => `(tactic| (
  checked_child
  rename_i matched _
  by_cases yes : matched = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    family_stop
  replace run := (evalWith_dite_neg yes).symm.trans run
  cancel_map_step))

private theorem check_proj_opaque_live {en next : nbe.Engine} {v : nbe.V}
    {q rest : Cursor pureSignature}
    (run : (Engine.check_proj_opaque en v).eval (Engine.check_proj_opaque en v).entry q =
      .ok ((.Ok (), next), rest)) : next = en := by
  rw [Engine.check_proj_opaque.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨v2, _, run⟩ := body_bind_lift_ok run
  cases v2 with
  | Neutral h _ =>
    cases h with
    | Proj _ _ _ =>
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨v4, _, run⟩ := body_bind_lift_ok run
      cases v4 with
      | Neutral h2 _ =>
        cases h2 with
        | Const _ _ cls =>
          cases cls with
          | Opaque =>
            obtain ⟨⟨rd, first⟩, _, decl, run⟩ := body_bind_ok run
            cases rd with
            | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
            | Ok _ =>
              have h1 := decl_success_frame decl
              have h2 := (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2
              exact h2.symm.trans h1
          | _ => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
        | _ => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
      | _ => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
    | _ => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
  | _ => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm

-- Select the value comparison before the structure and unit fallbacks.
open Lean Meta Elab Term in
local elab "cold_route_body" : term => do
  let some e := (← getConstInfo ``Engine.conv_cold.member).value? | throwError "missing cold conversion body"
  let step := (``MBody.bind, 0)
  let left := (``Sum.casesOn, 1)
  let pre := [step, step, step, step, left, step, step, step, step, left, step, left, step, left]
  cancelContinuation e (pre ++ [step, (``core.result.Result.casesOn, 1), (``Option.casesOn, 1),
    step, step, step, step, (``MBody.bind, 1)])

private noncomputable def coldRoute := cold_route_body

private theorem cold_route_cancel (own : Option InputId) (x : In Engine.conv_cold.index)
    (a : core.result.Result (Option Bool) nbe.Fail × nbe.Engine) (left right : nbe.Val) :
    MBodySpec (L014CancelSpec own)
      (fun q route pos => AllReplies (LegalReply pureClosures own) q → a.2.aborted = false →
        CancelMemberPost (route.elim (cancelExit false)
          (fun p => cancelExit (resultFailed p.1) p.2)) q pos)
      (coldRoute x a left right) := by
  intro calls ih q route pos run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold coldRoute at run
  cases left
  case Neutral =>
    cases right
    case Lam => cancel_cold_eta
    case Nat => cancel_cold_nat
    case Str => cancel_cold_string
    all_goals family_stop
  case Lam =>
    cases right
    case Neutral => cancel_cold_eta
    case Lam => cancel_map_step
    all_goals family_stop
  case Nat =>
    cases right
    case Neutral => cancel_cold_nat
    all_goals family_stop
  case Str =>
    cases right
    case Neutral => cancel_cold_string
    all_goals family_stop
  all_goals family_stop

open Lean Meta Elab Term in
local elab "cold_stuck_body" : term => do
  let some e := (← getConstInfo ``Engine.conv_cold.member).value? | throwError "missing cold conversion body"
  let step := (``MBody.bind, 0)
  let left := (``Sum.casesOn, 1)
  cancelContinuation e ([step, step, step, step, left, step, step, step, step, left, (``MBody.bind, 1)])

private noncomputable def coldStuck := cold_stuck_body

private theorem cold_stuck_cancel (own : Option InputId) (x : In Engine.conv_cold.index)
    (en : nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q route pos => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (route.elim (cancelExit false)
          (fun p => cancelExit (resultFailed p.1) p.2)) q pos)
      (coldStuck x en) := by
  intro calls ih q s2 pos2 b2 legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold coldStuck at b2
  by_cases hu : x.2.2.2 = true
  case neg =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hu).symm.trans b2)
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  have run := (evalWith_dite_pos hu).symm.trans b2
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v5, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v7, _, run⟩ := bind_lift_ok run
  cases v5 with
  | Neutral hx spx =>
    cases v7 with
    | Neutral hy spy =>
      cases hx with
      | Stuck fx =>
        cases hy with
        | Stuck fy =>
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨i0, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨i1, _, run⟩ := bind_lift_ok run
          by_cases hlen : i0 = i1
          case neg =>
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hlen).symm.trans run)
            cases Result.ok_injective ret
            exact .noReads (fun _ => ready) stop.symm
          replace run := (evalWith_dite_pos hlen).symm.trans run
          checked_child
          rename_i bEq _
          by_cases hEq : bEq = true
          case neg =>
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hEq).symm.trans run)
            cases Result.ok_injective ret
            exact .noReads (fun _ => ready) stop.symm
          replace run := (evalWith_dite_pos hEq).symm.trans run
          checked_child
          rename_i bSp _
          obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
          cases bSp <;> (cases Result.ok_injective ret; exact .noReads (fun _ => ready) stop.symm)
        | _ => obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run; cases Result.ok_injective ret; exact .noReads (fun _ => ready) stop.symm
      | _ => obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run; cases Result.ok_injective ret; exact .noReads (fun _ => ready) stop.symm
    | _ => obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run; cases Result.ok_injective ret; exact .noReads (fun _ => ready) stop.symm
  | _ => obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run; cases Result.ok_injective ret; exact .noReads (fun _ => ready) stop.symm

set_option hygiene false in
local macro "cancel_cold_cpo " cur:ident nextPos:ident nextEn:ident : tactic => `(tactic| (
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b_cpo, _, run⟩ := bind_lift_ok run
  obtain ⟨s_cpo, $nextPos, cpoBranch, run⟩ := MBody.evalWith_bind_ok run
  have hCpo : CancelMemberPost (s_cpo.elim (cancelExit false)
      (fun p => cancelExit (resultFailed p.1) p.2)) $cur $nextPos := by
    by_cases hbc : b_cpo = true
    case neg =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hbc).symm.trans cpoBranch)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    replace cpoBranch := (evalWith_dite_pos hbc).symm.trans cpoBranch
    obtain ⟨⟨r_cpo, e_cpo⟩, _, cpoCall, cpoBranch⟩ := bind_body_ok cpoBranch
    refine quiet_read_then_member ?_ cpoCall (member_prefix consumed _ _ cpoBranch) ?_
    · reads_within
    cases r_cpo with
    | Err _ =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok cpoBranch
      cases Result.ok_injective ret
      exact .noReads (fun h => by cases h) stop.symm
    | Ok u =>
      cases u
      have heq := check_proj_opaque_live cpoCall
      subst e_cpo
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok cpoBranch
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
  rcases s_cpo with $nextEn | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact hCpo
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ cpoBranch
  refine cancel_compose_after_false cut (hCpo.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : nbe.Engine.aborted $nextEn = false := hCpo.1 rfl))

private theorem l014_cancel_conv_cold_step (own : Option InputId)
    (x : In Engine.conv_cold.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_cold.index x)
      (members Engine.conv_cold.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨en, x, y, unfolded⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (cancelExit (resultFailed out.1) out.2) q rest
  rw [show members Engine.conv_cold.index = Engine.conv_cold.member from
    member_eq% Engine.conv_cold.index] at run
  unfold Engine.conv_cold.member at run
  cancel_cold_cpo q pos0 en1
  cancel_cold_cpo pos0 pos1 en2
  obtain ⟨s2, pos2, b2, run⟩ := MBody.evalWith_bind_ok run
  have hS2 := cold_stuck_cancel own (en, x, y, unfolded) en2 calls ih pos1 s2 pos2 b2 legal ready
  cases s2
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact hS2
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ b2
  refine cancel_compose_after_false cut (hS2.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := hS2.1 rfl
  obtain ⟨s3, pos3, b3, run⟩ := MBody.evalWith_bind_ok run
  have hS3 : CancelMemberPost (s3.elim (cancelExit false)
      (fun p => cancelExit (resultFailed p.1) p.2)) pos2 pos3 := by
    by_cases hu : unfolded = true
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos hu).symm.trans b3)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    have run := (evalWith_dite_neg hu).symm.trans b3
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨bSt, _, run⟩ := bind_lift_ok run
    by_cases hSt : bSt = true
    case neg =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hSt).symm.trans run)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    replace run := (evalWith_dite_pos hSt).symm.trans run
    checked_child
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  cases s3
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact hS3
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ b3
  refine cancel_compose_after_false cut (hS3.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := hS3.1 rfl
  checked_child
  rename_i decision _
  cases decision
  case some => family_stop
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, read, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨right, read', run⟩ := bind_lift_ok run
  clear read read'
  obtain ⟨route, pos, branch, run⟩ := MBody.evalWith_bind_ok run
  have post := cold_route_cancel own (en, x, y, unfolded) (.Ok none, next) left right
    calls ih mid route pos branch legal ready
  cases route
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := post.1 rfl
  iterate 2
    checked_child
    rename_i equal _
    by_cases yes : equal = true
    · replace run := (evalWith_dite_pos yes).symm.trans run
      family_stop
    replace run := (evalWith_dite_neg yes).symm.trans run
  cancel_map_step

set_option hygiene false in
local macro "cancel_binder_prefix" : tactic => `(tactic| (
  cancel_stop_if_true
  obtain ⟨⟨r, first⟩, _, check, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ check (member_prefix consumed _ _ run) ?_
  · reads_within
  cases r
  case Err =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun h => by cases h) stop.symm
  rename_i matched
  have same := same_closure_live check
  subst first
  by_cases yes : matched = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    family_stop
  replace run := (evalWith_dite_neg yes).symm.trans run
  obtain ⟨_, cut⟩ := body_prefix _ _ check
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases over : depth ≥ en.depth_limit
  · replace run := (evalWith_dite_pos over).symm.trans run
    reject_lifted_error
  replace run := (evalWith_dite_neg over).symm.trans run
  iterate 2 checked_child))

private def binderConvExit (r : core.result.Result Bool nbe.Fail × nbe.V × nbe.V × nbe.Engine) :=
  cancelExit (resultFailed r.1) r.2.2.2

set_option hygiene false in
local macro "cancel_binder_domains" : tactic => `(tactic| (
  obtain ⟨ne, _, run⟩ := bind_lift_ok run
  obtain ⟨route, pos, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (route.elim (cancelExit false) binderConvExit) mid pos := by
    by_cases different : ne = true
    case neg =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg different).symm.trans branch)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    obtain ⟨⟨r, first⟩, _, call, branch⟩ := bind_call_ok ((evalWith_dite_pos different).symm.trans branch)
    have child := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact child
    rename_i equal
    cases equal <;> cases Result.ok_injective ret <;> exact child
  cases route
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  rename_i current
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : current.aborted = false := post.1 rfl))

private theorem l014_cancel_lambda_loop_step (own : Option InputId)
    (x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x)
      (members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨left, right, en, base⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (binderConvExit out) q rest
  rw [show members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index = Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member from
    member_eq% Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index] at run
  unfold Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member at run
  cancel_binder_prefix
  cancel_binder_domains
  obtain ⟨⟨arg, fresh⟩, make, run⟩ := bind_lift_ok run
  have mode := Rec.nbe.Engine.fresh.rec_mode current.native current.wanted current.aborted current.probe
    current current.d _ (arg, fresh) ⟨rfl, rfl, rfl, rfl⟩ make
  have ready : fresh.aborted = false := mode.2.2.2.1.trans ready
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  iterate 2 checked_child
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨both, _, run⟩ := bind_lift_ok run
  by_cases lambdas : both = true
  · exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos lambdas).symm.trans run))).2 legal ready
  replace run := (evalWith_dite_neg lambdas).symm.trans run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective ret
  exact post

private theorem l014_cancel_pi_loop_step (own : Option InputId)
    (x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x)
      (members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  rcases x with ⟨left, right, en, base⟩
  intro legal ready
  change en.aborted = false at ready
  change CancelMemberPost (binderConvExit out) q rest
  rw [show members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index = Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member from
    member_eq% Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index] at run
  unfold Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member at run
  cancel_binder_prefix
  cancel_binder_domains
  obtain ⟨⟨unused, first⟩, afterRead, check, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ check (member_prefix consumed _ _ run) ?_
  · reads_within
  have same := unused_binder_frame check
  subst first
  obtain ⟨_, cut⟩ := body_prefix _ _ check
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨selection, stop, choose, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (cancelExit false (selection.elim id Prod.fst)) afterRead stop := by
    by_cases skip : unused = true
    case neg =>
      obtain ⟨ret, done⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg skip).symm.trans choose)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) done.symm
    obtain ⟨⟨other, second⟩, _, check, choose⟩ := bind_body_ok ((evalWith_dite_pos skip).symm.trans choose)
    have same := unused_binder_frame check
    subst second
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok choose
    cases other <;> cases Result.ok_injective ret <;> exact .quiet (by reads_within) check (fun _ => ready)
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ choose
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨bound, arg⟩, make, run⟩ := bind_lift_ok run
  have ready : bound.aborted = false := by
    cases selection with
    | inr pair =>
      rcases pair with ⟨_, _⟩
      cases Result.ok_injective make
      exact post.1 rfl
    | inl engine =>
      obtain ⟨⟨_, _⟩, fresh, make⟩ := bind_eq_ok make
      obtain ⟨_, _, make⟩ := bind_eq_ok make
      cases Result.ok_injective make
      exact (Rec.nbe.Engine.fresh.rec_mode engine.native engine.wanted engine.aborted engine.probe
        engine _ _ _ ⟨rfl, rfl, rfl, rfl⟩ fresh).2.2.2.1.trans (post.1 rfl)
  iterate 2 checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases leftPi : pi = true
  case' pos =>
    replace run := (evalWith_dite_pos leftPi).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨pi', _, run⟩ := bind_lift_ok run
    by_cases rightPi : pi' = true
    · exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos rightPi).symm.trans run))).2 legal ready
    replace run := (evalWith_dite_neg rightPi).symm.trans run
  case' neg => replace run := (evalWith_dite_neg leftPi).symm.trans run
  all_goals
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post

open Lean Meta Elab Term in
local elab "app_loop_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.eval_app_loop3.member).value? | throwError "missing application body"
  let next := (``MBody.bind, 0)
  let first := (``MBody.bind, 1)
  let route := [(``dite, 1), next, next, first]
  let neutral := route ++ [(``nbe.Val.casesOn, 7)]
  match phase.getId with
  | `route => cancelContinuation e route
  | `neutral => cancelContinuation e neutral
  | `lambda => cancelContinuation e (route ++ [(``nbe.Val.casesOn, 6)])
  | _ => throwError "unknown application branch"

private noncomputable def appRoute := app_loop_part route
private noncomputable def appNeutral := app_loop_part neutral
private noncomputable def appLambda := app_loop_part lambda

private abbrev AppLoopDone := core.result.Result nbe.V nbe.Fail × nbe.Engine

private def appRouteExit (p : nbe.Engine × nbe.V × Usize ⊕ AppLoopDone) : CancelMemberExit :=
  p.elim (fun t => cancelExit false t.1) (fun d => cancelExit (resultFailed d.1) d.2)

set_option hygiene false in
local macro "app_head_quiet" : tactic => `(tactic| (
  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective ret
  exact .noReads (fun _ => ready) stop.symm))

set_option hygiene false in
local macro "app_buffer_cancel" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective ret
  exact (ih _ _ _ _ _ call).2 legal ready))

private theorem app_neutral_cancel (own : Option InputId) (x : In Engine.eval_app_loop3.index)
    (h : nbe.Head) (sp : U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (appRouteExit out) q rest) (appNeutral x h sp) := by
  intro calls ih q out rest run legal ready
  unfold appNeutral at run
  let i := x.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases small : i ≤ 4#usize
  · replace run := (evalWith_dite_pos small).symm.trans run
    app_buffer_cancel
  replace run := (evalWith_dite_neg small).symm.trans run
  by_cases fits : i ≤ nbe.SPINE
  · replace run := (evalWith_dite_pos fits).symm.trans run
    app_buffer_cancel
  replace run := (evalWith_dite_neg fits).symm.trans run
  app_buffer_cancel

private def appLambdaExit (p : nbe.Engine × nbe.V × Usize ⊕ AppLoopDone) : CancelMemberExit :=
  p.elim (fun t => cancelExit false t.1) (fun d => cancelExit (resultFailed d.1) d.2)

private theorem app_lambda_cancel (own : Option InputId) (x : In Engine.eval_app_loop3.index)
    (dom : U32) (env₁ : nbe.EnvId) (body : U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (appRouteExit out) q rest) (appLambda x dom env₁ body) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold appLambda at run
  obtain ⟨i, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  checked_child
  obtain ⟨path, pos, branch, run⟩ := MBody.evalWith_bind_ok run
  have chosen : CancelMemberPost (path.elim (cancelExit false) appLambdaExit) mid pos := by
    by_cases zero : i = 0#usize
    · have run := (evalWith_dite_pos zero).symm.trans branch
      app_head_quiet
    obtain ⟨_, _, branch⟩ := bind_lift_ok ((evalWith_dite_neg zero).symm.trans branch)
    obtain ⟨_, _, read, branch⟩ := bind_body_ok branch
    refine quiet_read_then_member ?_ read (member_prefix consumed _ _ branch) ?_
    · reads_within
    obtain ⟨_, cut⟩ := body_prefix _ _ read
    obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨stop, _, branch⟩ := bind_lift_ok branch
    by_cases done : stop = true
    · have run := (evalWith_dite_pos done).symm.trans branch
      app_head_quiet
    obtain ⟨⟨r, _⟩, _, call, branch⟩ := bind_call_ok ((evalWith_dite_neg done).symm.trans branch)
    have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases r <;> cases Result.ok_injective ret <;> exact post
  obtain ⟨result, cursor, step, finish⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (appLambdaExit result) mid cursor := by
    cases path
    case inr =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective ret
      exact chosen
    obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
    refine cancel_compose_after_false cut (chosen.false_of_success cut rfl) (member_prefix consumed _ _ step) ?_
    obtain ⟨_, _, step⟩ := bind_lift_ok step
    obtain ⟨⟨r, _⟩, _, call, step⟩ := bind_call_ok step
    have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) (chosen.1 rfl)
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases r <;> cases Result.ok_injective ret <;> exact post
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
  obtain ⟨_, wrap, ret⟩ := bind_eq_ok ret
  cases result <;> cases Result.ok_injective wrap <;> cases Result.ok_injective ret <;> exact post

private theorem app_route_cancel (own : Option InputId) (x : In Engine.eval_app_loop3.index)
    (node : nbe.Val) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (appRouteExit out) q rest) (appRoute x node) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  cases node with
  | Neutral h sp => exact app_neutral_cancel own x h sp calls ih q out rest run legal ready
  | Lam dom env₁ body => exact app_lambda_cancel own x dom env₁ body calls ih q out rest run legal ready
  | _ =>
    unfold appRoute at run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    checked_child
    obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r <;> cases Result.ok_injective ret <;> exact post

private theorem l014_cancel_eval_app_loop3_step (own : Option InputId)
    (x : In Engine.eval_app_loop3.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.eval_app_loop3.index x)
      (members Engine.eval_app_loop3.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.1.aborted = false at ready
  rw [show members Engine.eval_app_loop3.index = Engine.eval_app_loop3.member from
    member_eq% Engine.eval_app_loop3.index] at run
  unfold Engine.eval_app_loop3.member at run
  by_cases more : x.2.2.2.2.2.2.2.2.2.2.2.1 > 0#usize
  case neg =>
    have run := (evalWith_dite_neg more).symm.trans run
    app_head_quiet
  obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_pos more).symm.trans run)
  obtain ⟨node, _, run⟩ := bind_lift_ok run
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post := app_route_cancel own x node calls ih q route mid step legal ready
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  obtain ⟨_, ret, finish⟩ := bind_lift_ok run
  rcases route with _ | _ <;> cases Result.ok_injective ret
  · have child := ih _ _ _ _ _ (MBody.evalWith_call_ok finish)
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) child.1
      (child.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective ret
    exact post

open Lean Meta Elab Term in
local elab "increment_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.increment_operand_loop.member).value? | throwError "missing increment loop"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let view := [step, step]
  match phase.getId with
  | `scan => cancelContinuation e (view ++ [start, (``nbe.Val.casesOn, 7), step, start,
      (``Option.casesOn, 1), step, step, start])
  | `read => cancelContinuation e (view ++ [start])
  | `resume => cancelContinuation e (view ++ [step, start, (``Sum.casesOn, 1)])
  | _ => throwError "unknown increment phase"

private noncomputable def incrementScan := increment_part scan
private noncomputable def incrementRead := increment_part read
private noncomputable def incrementResume := increment_part resume

private abbrev IncrementInput := In Engine.increment_operand_loop.index
private abbrev IncrementAnswer := Out Engine.increment_operand_loop.index

private def incrementFinal (p : IncrementAnswer) := cancelExit (resultFailed p.1) p.2
private def incrementExit (s : (nbe.Engine × nbe.V) ⊕ IncrementInput ⊕ IncrementAnswer) :=
  s.elim (fun p => cancelExit false p.1) fun branch =>
    branch.elim (fun p => cancelExit false p.1) incrementFinal
private def incrementNext (s : IncrementAnswer ⊕ IncrementInput) :=
  s.elim incrementFinal (fun p => cancelExit false p.1)

private theorem increment_scan_same (x : IncrementInput) (head : nbe.Head) (sp : U32) (slot : nbe.Slot)
    (calls : (i : _) → In i → Core pureSignature (Out i)) (q rest : Cursor pureSignature)
    (next : IncrementInput)
    (run : (incrementScan x head sp slot).evalWith calls (incrementScan x head sp slot).entry q =
      .ok (.inr next, rest)) : next.1 = x.1 ∧ rest = q := by
  unfold incrementScan at run
  obtain ⟨step, rfl⟩ := MBody.evalWith_lift_ok run
  refine ⟨?_, rfl⟩
  split at step
  case isFalse => cases Result.ok_injective step
  obtain ⟨_, _, step⟩ := bind_eq_ok step
  obtain ⟨choice, fork, step⟩ := bind_eq_ok step
  cases choice <;> cases Result.ok_injective step
  split at fork
  case isFalse => cases Result.ok_injective fork
  iterate 2 obtain ⟨_, _, fork⟩ := bind_eq_ok fork
  obtain ⟨choice, branch, fork⟩ := bind_eq_ok fork
  cases choice <;> cases Result.ok_injective fork
  split at branch
  case isFalse => cases Result.ok_injective branch
  iterate 5 obtain ⟨_, _, branch⟩ := bind_eq_ok branch
  obtain ⟨choice, read, branch⟩ := bind_eq_ok branch
  cases choice <;> cases Result.ok_injective branch
  split at read
  case isFalse => cases Result.ok_injective read
  iterate 3 obtain ⟨_, _, read⟩ := bind_eq_ok read
  split at read
  case isFalse => cases Result.ok_injective read
  iterate 2 obtain ⟨_, _, read⟩ := bind_eq_ok read
  cases Result.ok_injective read
  rfl

private theorem increment_read_cancel (own : Option InputId) (x : IncrementInput) (v : nbe.Val) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (incrementExit out) q rest) (incrementRead x v) := by
  intro calls ih q out rest run legal ready
  unfold incrementRead at run
  cases v
  case Neutral head sp =>
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    obtain ⟨route, _, branch, finish⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    have same : route = out := by cases route <;> exact Result.ok_injective ret
    subst out
    cases cached
    case some =>
      obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok branch
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) same.symm
    obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨slot, _, branch⟩ := bind_lift_ok branch
    obtain ⟨choice, _, scan, resume⟩ := MBody.evalWith_bind_ok branch
    cases choice
    case inr next =>
      obtain ⟨eq, rfl⟩ := increment_scan_same x head sp slot calls _ _ next scan
      obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok resume
      cases Result.ok_injective ret
      exact .noReads (fun _ => (congrArg nbe.Engine.aborted eq).trans ready) same.symm
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok scan
    obtain ⟨⟨r, first⟩, _, call, branch⟩ := bind_call_ok resume
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases r
    case Err => cases Result.ok_injective ret; exact post
    rename_i opt
    cases opt <;> cases Result.ok_injective ret <;> exact post
  all_goals
    obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) same.symm

private def incrementPopExit (s : IncrementAnswer ⊕ IncrementInput ⊕ IncrementAnswer) :=
  s.elim incrementFinal fun branch => branch.elim (fun p => cancelExit false p.1) incrementFinal

/-- A refusal computed without reads after a successful prefix. -/
private theorem CancelMemberPost.refuse_after {q rest : Cursor pureSignature} {en : nbe.Engine}
    {exit : CancelMemberExit} (post : CancelMemberPost (cancelExit false en) q rest)
    (refused : exit.refused = true) : CancelMemberPost exit q rest := by
  refine ⟨fun h => (by rw [refused] at h; cases h), fun used cut truePoll => ?_⟩
  exact Bool.noConfusion (post.2 used cut truePoll).2.1

private def incrementFrontExit
    (s : (nbe.Engine × Option num_bigint.biguint.BigUint × Option num_bigint.biguint.BigUint) ⊕
      IncrementAnswer) :=
  s.elim (fun t => cancelExit false t.1) incrementFinal

private theorem increment_resume_cancel (own : Option InputId) (x : IncrementInput) (p : nbe.Engine × nbe.V) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → p.1.aborted = false →
        CancelMemberPost (incrementNext out) q rest) (incrementResume x p) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold incrementResume at run
  obtain ⟨⟨r, first⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post : CancelMemberPost (cancelExit (resultFailed r) first) q mid := child.2 legal ready
  obtain ⟨choice, _, branch, finish⟩ := MBody.evalWith_bind_ok run
  suffices done : CancelMemberPost (incrementNext choice) q rest by
    have ret := (MBody.evalWith_lift_ok finish).1
    rcases choice with _ | _ <;> cases Result.ok_injective ret <;> exact done
  obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok finish
  cases r
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases Result.ok_injective ret
    exact post
  rename_i number
  obtain ⟨_, cut⟩ := child.1
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ branch) ?_
  have fixed := post.1 rfl
  have legal₁ := allReplies_suffix (cut ▸ legal)
  obtain ⟨s3, m3, front, back⟩ := MBody.evalWith_bind_ok branch
  have frontPost : CancelMemberPost (incrementFrontExit s3) mid m3 := by
    cases number with
    | none =>
      obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok front
      cases Result.ok_injective ret
      exact .noReads (fun _ => fixed) same.symm
    | some val =>
      obtain ⟨b, _, front⟩ := bind_lift_ok front
      by_cases empty : b = true
      · obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos empty).symm.trans front)
        cases Result.ok_injective ret
        exact .noReads (fun _ => fixed) same.symm
      replace front := (evalWith_dite_neg empty).symm.trans front
      obtain ⟨⟨r1, self3⟩, m2, call, front⟩ := bind_call_ok front
      have post2 : CancelMemberPost (cancelExit (resultFailed r1) self3) mid m2 :=
        (ih _ _ _ _ _ call).2 legal₁ fixed
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok front
      obtain ⟨s4, h4, ret⟩ := bind_eq_ok ret
      cases r1 with
      | Err _ =>
        cases Result.ok_injective h4
        cases Result.ok_injective ret
        exact post2
      | Ok val1 =>
        obtain ⟨s5, h5, h4⟩ := bind_eq_ok h4
        cases val1 with
        | none =>
          cases Result.ok_injective h5
          cases Result.ok_injective h4
          cases Result.ok_injective ret
          exact post2
        | some b1 =>
          iterate 6 obtain ⟨_, _, h5⟩ := bind_eq_ok h5
          split at h5
          · obtain ⟨⟨_, _⟩, _, h5⟩ := bind_eq_ok h5
            cases Result.ok_injective h5
            cases Result.ok_injective h4
            cases Result.ok_injective ret
            exact post2.refuse_after rfl
          · cases Result.ok_injective h5
            cases Result.ok_injective h4
            cases Result.ok_injective ret
            exact post2
  obtain ⟨_, frontCut⟩ := member_prefix consumed _ _ front
  obtain ⟨s4, m4, arm, fin⟩ := MBody.evalWith_bind_ok back
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok fin
  have hchoice : choice = s4 := by rcases s4 with _ | _ <;> exact (Result.ok_injective ret).symm
  subst hchoice
  rcases s3 with ⟨t, number1, increment⟩ | answer
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok arm
    cases Result.ok_injective ret
    exact frontPost
  refine cancel_compose_after_false frontCut (frontPost.false_of_success frontCut rfl)
    (member_prefix consumed _ _ arm) ?_
  have fixedT : t.aborted = false := frontPost.1 rfl
  have legal₃ := allReplies_suffix (frontCut ▸ legal₁)
  obtain ⟨s5, stamp, arm⟩ := bind_lift_ok arm
  have fixedT : s5.aborted = false := by
    have mode : Rec.RecModeFrame.holds t.native t.wanted t.aborted t.probe s5 := by
      cancel_mode stamp
    exact mode.2.2.1.trans fixedT
  obtain ⟨b, _, arm⟩ := bind_lift_ok arm
  obtain ⟨s6, m6, inner, fin6⟩ := MBody.evalWith_bind_ok arm
  obtain ⟨ret6, hm6⟩ := MBody.evalWith_lift_ok fin6
  rw [hm6]
  have hs6 : choice = s6 := by rcases s6 with _ | _ <;> exact (Result.ok_injective ret6).symm
  subst hs6
  by_cases empty : b = true
  · obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos empty).symm.trans inner)
    cases Result.ok_injective ret
    exact .noReads (fun _ => fixedT) same.symm
  replace inner := (evalWith_dite_neg empty).symm.trans inner
  obtain ⟨s7, fin7, inner⟩ := bind_lift_ok inner
  have pop : s7 = .inl () → CancelMemberPost (incrementNext choice) m3 m6 := by
    intro h7
    subst h7
    obtain ⟨⟨item, _⟩, _, inner⟩ := bind_lift_ok inner
    cases item
    case none =>
      obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok inner
      cases Result.ok_injective ret
      exact .noReads (fun _ => fixedT) same.symm
    obtain ⟨_, _, inner⟩ := bind_lift_ok inner
    obtain ⟨v, _, inner⟩ := bind_lift_ok inner
    cases v with
    | Neutral head sp =>
      cases head with
      | Const _ _ _ =>
        obtain ⟨⟨r, next⟩, _, call, inner⟩ := bind_call_ok inner
        have tail := (ih _ _ _ _ _ call).2 legal₃ fixedT
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok inner
        cases r
        case Err =>
          cases Result.ok_injective ret
          exact tail
        obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        obtain ⟨_, write, ret⟩ := bind_eq_ok ret
        obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        have frame := Rec.nbe.region.Engine.set_red.rec_mode next.native next.wanted next.aborted
          next.probe next _ _ _ ⟨rfl, rfl, rfl, rfl⟩ write
        exact CancelMemberPost.afterSuccess tail rfl frame.2.2.1
      | _ => exact (vis_not_ok (MBody.evalWith_lift_ok inner).1).elim
    | _ => exact (vis_not_ok (MBody.evalWith_lift_ok inner).1).elim
  cases number1 with
  | none => exact pop (Result.ok_injective fin7).symm
  | some number1 =>
    cases increment with
    | none => exact pop (Result.ok_injective fin7).symm
    | some step =>
      obtain ⟨⟨_, _, _⟩, endRun, fin7⟩ := bind_eq_ok fin7
      cases Result.ok_injective fin7
      obtain ⟨ret, same⟩ := MBody.evalWith_lift_ok inner
      cases Result.ok_injective ret
      have mode := Rec.nbe.Engine.finish_increment_pending.rec_mode s5.native s5.wanted s5.aborted
        s5.probe s5 _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ endRun
      exact .noReads (fun _ => mode.2.1.2.2.1.trans fixedT) same.symm

private theorem l014_cancel_increment_loop_step (own : Option InputId)
    (x : In Engine.increment_operand_loop.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.increment_operand_loop.index x)
      (members Engine.increment_operand_loop.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  rw [show members Engine.increment_operand_loop.index = Engine.increment_operand_loop.member from
    member_eq% Engine.increment_operand_loop.index] at run
  unfold Engine.increment_operand_loop.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, _, run⟩ := bind_lift_ok run
  obtain ⟨route, mid, read, run⟩ := MBody.evalWith_bind_ok run
  have front := increment_read_cancel own x v calls ih _ _ _ read legal ready
  obtain ⟨next, pos, branch, finish⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (incrementNext next) q pos := by
    rcases route with p | _ | _
    · obtain ⟨_, cut⟩ := member_prefix consumed _ _ read
      exact cancel_compose_after_false cut (front.false_of_success cut rfl) (member_prefix consumed _ _ branch)
        (increment_resume_cancel own x p calls ih _ _ _ branch (allReplies_suffix (cut ▸ legal)) (front.1 rfl))
    all_goals
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
      cases Result.ok_injective ret
      exact front
  cases next
  case inl =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, before⟩ := member_prefix consumed _ _ read
  obtain ⟨_, after⟩ := member_prefix consumed _ _ branch
  have child := ih _ _ _ _ _ (MBody.evalWith_call_ok finish)
  rw [after, ← List.append_assoc] at before
  exact cancel_compose_after_false before (post.false_of_success before rfl) child.1
    (child.2 (allReplies_suffix (before ▸ legal)) (post.1 rfl))

open Lean Meta Elab Term in
local elab "quot_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.quot.member).value? | throwError "missing quotient body"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let major := List.replicate 6 step ++ [(``dite, 0)] ++ List.replicate 4 step ++
    [(``core.result.Result.casesOn, 1), step, step, (``nbe.Val.casesOn, 7), (``nbe.Head.casesOn, 0),
      (``nbe.Class.casesOn, 3), step, step, (``dite, 0)] ++ List.replicate 4 step
  match phase.getId with
  | `test => cancelContinuation e (major ++ [start])
  | `resume => cancelContinuation e (major ++ [step])
  | `finish => cancelContinuation e (major ++ [step, step])
  | _ => throwError "unknown quotient phase"

private noncomputable def quotTest := quot_part test
private noncomputable def quotResume := quot_part resume
private noncomputable def quotFinish := quot_part finish
private abbrev QuotInput := In Engine.quot.index
private abbrev QuotAnswer := Out Engine.quot.index

private def quotExit (p : QuotAnswer) := cancelExit (resultFailed p.1) p.2
private def quotRoute (s : (nbe.Engine × Bool) ⊕ QuotAnswer) :=
  s.elim (fun p => cancelExit false p.1) quotExit
private def quotChoice (en : nbe.Engine) (s : nbe.Store ⊕ QuotAnswer ⊕ (nbe.Engine × Bool)) :=
  s.elim (fun _ => cancelExit false en) (fun r => r.elim quotExit (fun p => cancelExit false p.1))

private theorem quot_finish_cancel (own : Option InputId) (x : QuotInput) (idx len : Usize)
    (sp : U32) (s : (nbe.Engine × Bool) ⊕ QuotAnswer) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q →
        ∀ start, CancelMemberPost (quotRoute s) start q → (∃ used, start = used ++ q) →
          CancelMemberPost (quotExit out) start rest) (quotFinish x idx len sp s) := by
  intro calls ih q out rest run legal start post before
  unfold quotFinish at run
  rcases s with ⟨en, yes⟩ | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := before
  refine cancel_compose_after_false cut (post.false_of_success cut rfl)
    (member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ run) ?_
  have ready : en.aborted = false := post.1 rfl
  by_cases accept : yes = true
  case neg =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg accept).symm.trans run)
    obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact .noReads (fun h => by cases h) stop.symm
  replace run := (evalWith_dite_pos accept).symm.trans run
  iterate 17 obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_map_step

private theorem quot_resume_cancel (own : Option InputId) (x : QuotInput) (idx len : Usize)
    (en : nbe.Engine) (v : nbe.V) (sp : U32) (s : nbe.Store ⊕ QuotAnswer ⊕ (nbe.Engine × Bool)) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q →
        ∀ start, CancelMemberPost (quotChoice en s) start q → (∃ used, start = used ++ q) →
          CancelMemberPost (quotExit out) start rest) (quotResume x idx len (.Ok v, en) v sp s) := by
  intro calls ih q out rest run legal start post before
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold quotResume at run
  obtain ⟨choice, mid, step, done⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, cut⟩ := before
  obtain ⟨_, after⟩ := member_prefix consumed _ _ step
  refine quot_finish_cancel own x idx len sp choice calls ih _ _ _ done
    (allReplies_suffix (after ▸ legal)) start ?_ ⟨_, by rw [cut, after, List.append_assoc]⟩
  rcases s with store | _ | _
  case inl =>
    refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ step) ?_
    have ready : ({ en with s := store } : nbe.Engine).aborted = false := post.1 rfl
    have run := step
    iterate 5 obtain ⟨_, _, run⟩ := bind_lift_ok run
    iterate 2 checked_child
    obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
  all_goals
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective ret
    exact post

set_option hygiene false in
local macro "cancel_quiet_read " value:ident : tactic => `(tactic| (
  obtain ⟨$value, _, read, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ read (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)))

private theorem quot_test_cancel (own : Option InputId) (x : QuotInput) (idx : Usize)
    (en : nbe.Engine) (v : nbe.V) (sp mk : U32) (levels : nbe.List) (level : Option U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (quotChoice en out) q rest) (quotTest x idx (.Ok v, en) sp mk levels level) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold quotTest at run
  cases level
  case none => family_stop
  cancel_quiet_read pos
  by_cases positive : pos = true
  case neg =>
    replace run := (evalWith_dite_neg positive).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos positive).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_quiet_read family
  obtain ⟨same, start, packageRun, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, beginCut⟩ := member_prefix consumed _ _ packageRun
  refine cancel_compose_after_false beginCut ?_ (member_prefix consumed _ _ run) ?_
  · by_cases present : core.option.Option.is_some family = true
    · obtain ⟨_, _, branch⟩ := bind_lift_ok ((evalWith_dite_pos present).symm.trans packageRun)
      obtain ⟨_, _, read, branch⟩ := bind_body_ok branch
      obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok branch
      exact (CancelMemberPost.quiet (exit := cancelExit false en) (by reads_within) read
        (fun _ => ready)).false_of_success beginCut rfl
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg present).symm.trans packageRun)
    exact (CancelMemberPost.noReads (exit := cancelExit false en) (fun _ => ready) rfl).false_of_success beginCut rfl
  have legal := allReplies_suffix (beginCut ▸ legal)
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨mkLevel, _, run⟩ := bind_lift_ok run
  iterate 8 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨first, agrees⟩, mid, compare, run⟩ := MBody.evalWith_bind_ok run
  have front : CancelMemberPost (cancelExit false first) start mid := by
    cases mkLevel
    case none =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok compare
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    obtain ⟨⟨_, _⟩, _, eq, compare⟩ := bind_body_ok compare
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok compare
    cases Result.ok_injective ret
    exact .quiet (by reads_within) eq (fun _ => (level_eq_abort eq).trans ready)
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ compare
  refine cancel_compose_after_false cut (front.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := front.1 rfl
  obtain ⟨route, _, branch, done⟩ := MBody.evalWith_bind_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok done
  suffices post : CancelMemberPost (route.elim (cancelExit false)
      (fun s => s.elim quotExit (fun p => cancelExit false p.1))) mid rest by
    rcases route with _ | _ | _ <;> obtain ⟨_, pair, ret⟩ := bind_eq_ok ret <;>
      cases Result.ok_injective pair <;> cases Result.ok_injective ret <;> exact post
  have run := branch
  by_cases package : same = true
  case neg =>
    replace run := (evalWith_dite_neg package).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos package).symm.trans run
  by_cases equal : agrees = true
  case neg =>
    replace run := (evalWith_dite_neg equal).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos equal).symm.trans run
  checked_child
  rename_i yes _
  by_cases compatible : yes = true
  case neg =>
    replace run := (evalWith_dite_neg compatible).symm.trans run
    family_stop
  obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_pos compatible).symm.trans run)
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready

private theorem l014_cancel_quot_step (own : Option InputId) (x : QuotInput) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.quot.index x)
      (members Engine.quot.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.1.aborted = false at ready
  change CancelMemberPost (quotExit out) q rest
  rw [show members Engine.quot.index = Engine.quot.member from member_eq% Engine.quot.index] at run
  unfold Engine.quot.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_quiet_read cls
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  by_cases short : len ≤ idx
  · replace run := (evalWith_dite_pos short).symm.trans run
    family_stop
  replace run := (evalWith_dite_neg short).symm.trans run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  checked_child
  rename_i v _
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨value, _, run⟩ := bind_lift_ok run
  cases value with
  | Neutral head sp =>
    cases head with
    | Const mk levels cls =>
      cases cls
      case QuotMk =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨arity, _, run⟩ := bind_lift_ok run
        by_cases wrong : (arity != 3#u32) = true
        · replace run := (evalWith_dite_pos wrong).symm.trans run
          family_stop
        replace run := (evalWith_dite_neg wrong).symm.trans run
        iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨level, _, run⟩ := bind_lift_ok run
        obtain ⟨s, _, test, run⟩ := MBody.evalWith_bind_ok run
        have post := quot_test_cancel own x idx next v sp mk levels level calls ih _ _ _ test legal ready
        obtain ⟨_, cut⟩ := member_prefix consumed _ _ test
        exact quot_resume_cancel own x idx len next v sp s calls ih _ _ _ run
          (allReplies_suffix (cut ▸ legal)) _ post ⟨_, cut⟩
      all_goals family_stop
    | _ => family_stop
  | _ => family_stop

open Lean Meta Elab Term in
local elab "conv_step_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.conv_step.member).value? | throwError "missing conversion step"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let left := (``Sum.casesOn, 1)
  let front := List.replicate 4 step
  let pi := front ++ [step, left]
  let neutral := pi ++ List.flatten (List.replicate 3 ([step, step, step, left])) ++ List.replicate 4 step
  let proj := neutral ++ [start, (``dite, 1), step, step, (``dite, 0), step, step, step, (``dite, 0), step, step]
  match phase.getId with
  | `head => cancelContinuation e (front ++ [start])
  | `pi => cancelContinuation e pi
  | `neutral => cancelContinuation e (neutral ++ [start])
  | `proj => cancelContinuation e proj
  | `finish => cancelContinuation e (neutral ++ [step])
  | _ => throwError "unknown conversion phase"

private noncomputable def convStepHead := conv_step_part head
private noncomputable def convStepPi := conv_step_part pi
private noncomputable def convStepNeutral := conv_step_part neutral
private noncomputable def convStepProj := conv_step_part proj
private noncomputable def convStepFinish := conv_step_part finish
private theorem same_head_abort {en next : nbe.Engine} {x y : nbe.V}
    {q rest : Cursor pureSignature} {answer : Bool}
    (run : (Engine.same_head en x y).eval (Engine.same_head en x y).entry q =
      .ok ((answer, next), rest)) : next.aborted = en.aborted := by
  rw [Engine.same_head.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨a, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨b, _, run⟩ := body_bind_lift_ok run
  cases a with
  | Neutral hx _ =>
    cases b with
    | Neutral hy _ =>
      cases hx with
      | Const nx _ _ =>
        cases hy with
        | Const ny _ _ =>
          by_cases eq : nx = ny
          · exact levels_eq_abort ((body_dite_pos eq).symm.trans run)
          cases Result.ok_injective (body_lift_ok ((body_dite_neg eq).symm.trans run)).1
          rfl
        | _ =>
          cases Result.ok_injective (body_lift_ok run).1
          rfl
      | Var a ta =>
        cases hy with
        | Var b0 tb =>
          have ret := (body_lift_ok run).1
          by_cases h1 : a = b0
          · simp only [h1, ↓reduceIte, nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok] at ret
            cases Result.ok_injective ret; rfl
          · simp only [h1, ↓reduceIte] at ret
            cases Result.ok_injective ret; rfl
        | _ => cases Result.ok_injective (body_lift_ok run).1; rfl
      | Local a =>
        cases hy with
        | Local b0 => cases Result.ok_injective (body_lift_ok run).1; rfl
        | _ => cases Result.ok_injective (body_lift_ok run).1; rfl
      | Let va ta =>
        cases hy with
        | Let vb tb =>
          have ret := (body_lift_ok run).1
          simp only [nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok] at ret
          by_cases h1 : va = vb
          · simp only [h1, decide_true, ↓reduceIte] at ret
            cases Result.ok_injective ret; rfl
          · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at ret
            cases Result.ok_injective ret; rfl
        | _ => cases Result.ok_injective (body_lift_ok run).1; rfl
      | Proj na ia sa =>
        cases hy with
        | Proj nb ib sb =>
          have ret := (body_lift_ok run).1
          by_cases h1 : na = nb
          · simp only [h1, ↓reduceIte] at ret
            by_cases h2 : ia = ib
            · simp only [h2, ↓reduceIte, nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok] at ret
              cases Result.ok_injective ret; rfl
            · simp only [h2, ↓reduceIte] at ret
              cases Result.ok_injective ret; rfl
          · simp only [h1, ↓reduceIte] at ret
            cases Result.ok_injective ret; rfl
        | _ => cases Result.ok_injective (body_lift_ok run).1; rfl
      | Stuck a =>
        cases hy with
        | Stuck b0 =>
          have ret := (body_lift_ok run).1
          simp only [nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok] at ret
          cases Result.ok_injective ret; rfl
        | _ => cases Result.ok_injective (body_lift_ok run).1; rfl
    | _ => cases Result.ok_injective (body_lift_ok run).1; rfl
  | _ => cases Result.ok_injective (body_lift_ok run).1; rfl

private abbrev ConvStepInput := In Engine.conv_step.index
private abbrev ConvStepAnswer := Out Engine.conv_step.index
private abbrev ConvContext := env.Environment × synthetic.Context

private def stepExit (p : ConvStepAnswer) := cancelExit (resultFailed p.1) p.2
private def stepRoute (s : nbe.Engine ⊕ ConvStepAnswer) := s.elim (cancelExit false) stepExit
private def stepGuard {α : Type} (en : nbe.Engine) (s : α ⊕ ConvStepAnswer) :=
  s.elim (fun _ => cancelExit false en) stepExit

set_option hygiene false in
local macro "cancel_sort_pair" : tactic => `(tactic| (
    cases b
    case «Sort» =>
      obtain ⟨⟨_, _⟩, _, eq, run⟩ := bind_body_ok run
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .quiet (by reads_within) eq (fun _ => (level_eq_abort eq).trans ready)
    all_goals family_stop))

set_option hygiene false in
local macro "cancel_nat_pair" : tactic => `(tactic| (
    cases b
    case Nat =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    all_goals family_stop))

private theorem conv_step_head_cancel (own : Option InputId) (x : ConvStepInput) (a b : nbe.Val) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (stepGuard x.1 out) q rest) (convStepHead x a b) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold convStepHead at run
  cases a
  case Lam =>
    cases b
    case Lam => cancel_map_step
    all_goals family_stop
  case «Sort» => cancel_sort_pair
  case Nat => cancel_nat_pair
  case Str =>
    cases b
    case Str =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      cancel_quiet_read left
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      cancel_quiet_read right
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    all_goals family_stop
  all_goals family_stop

set_option hygiene false in
local macro "step_compare" : tactic => `(tactic| (
  obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact (ih _ _ _ _ _ call).2 legal ready
  rename_i b
  cases b <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready))

set_option hygiene false in
local macro "step_require " test:term : tactic => `(tactic| (
  by_cases pass : $test
  case neg =>
    replace run := (evalWith_dite_neg pass).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos pass).symm.trans run))

private theorem conv_step_proj_cancel (own : Option InputId) (x : ConvStepInput) (en : nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (stepRoute out) q rest) (convStepProj x (.inl en)) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold convStepProj at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨a, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  cases a with
  | Neutral hx _ =>
    cases b with
    | Neutral hy _ =>
      cases hx with
      | Proj nx ix _ =>
        cases hy with
        | Proj ny iy _ =>
          step_require (nx = ny)
          step_require (ix = iy)
          obtain ⟨diff, _, run⟩ := bind_lift_ok run
          step_require (diff = true)
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨i, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨j, _, run⟩ := bind_lift_ok run
          step_require (i = j)
          checked_child
          rename_i equal _
          step_require (equal = true)
          step_compare
        | _ => family_stop
      | _ => family_stop
    | _ => family_stop
  | _ => family_stop

private theorem conv_step_neutral_cancel (own : Option InputId) (x : ConvStepInput) (p : ConvContext)
    (neutral : Bool) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (stepRoute out) q rest) (convStepNeutral x p neutral) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold convStepNeutral at run
  step_require (neutral = true)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_stop_if_true
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_stop_if_true
  obtain ⟨⟨same, first⟩, mid, eq, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ eq (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ eq
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := (same_head_abort eq).trans ready
  obtain ⟨s, pos, branch, finish⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (stepRoute s) mid pos := by
    have run := branch
    step_require (same = true)
    step_compare
  cases s
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ finish)
    (conv_step_proj_cancel own x _ calls ih _ _ _ finish (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem conv_step_finish_cancel (own : Option InputId) (x : ConvStepInput) (en : nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (stepExit out) q rest) (convStepFinish x (.inl en)) := by
  intro calls ih q out rest run legal ready
  unfold convStepFinish at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, _, run⟩ := bind_lift_ok run
  by_cases yes : left = true
  · exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos yes).symm.trans run))).2 legal ready
  obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_neg yes).symm.trans run)
  obtain ⟨right, _, run⟩ := bind_lift_ok run
  by_cases yes : right = true
  · exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos yes).symm.trans run))).2 legal ready
  exact (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_neg yes).symm.trans run))).2 legal ready

private theorem predecessor_abort {en next : nbe.Engine} {x y : nbe.V}
    (run : en.nat_predecessor x = .ok (y, next)) : next.aborted = en.aborted :=
  (Rec.nbe.Engine.nat_predecessor.rec_mode en.native en.wanted en.aborted en.probe
    en x (y, next) ⟨rfl, rfl, rfl, rfl⟩ run).2.2.2.1

private theorem conv_step_pi_cancel (own : Option InputId) (x : ConvStepInput) (p : ConvContext) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (stepExit out) q rest) (convStepPi x p) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold convStepPi at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, _, run⟩ := bind_lift_ok run
  obtain ⟨s, mid, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (stepGuard x.1 s) q mid := by
    have run := branch
    step_require (left = true)
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨right, _, run⟩ := bind_lift_ok run
    step_require (right = true)
    cancel_map_step
  cases s
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨s, pred, run⟩ := bind_lift_ok run
  cases s
  case inr =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    split at pred
    case isFalse => cases Result.ok_injective pred
    iterate 2 obtain ⟨_, _, pred⟩ := bind_eq_ok pred
    split at pred
    case isFalse => cases Result.ok_injective pred
    obtain ⟨⟨_, _⟩, first, pred⟩ := bind_eq_ok pred
    obtain ⟨⟨_, _⟩, second, pred⟩ := bind_eq_ok pred
    cases Result.ok_injective pred
    exact .noReads (fun _ => (predecessor_abort second).trans ((predecessor_abort first).trans ready)) stop.symm
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨s, zero, run⟩ := bind_lift_ok run
  cases s
  case inr =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    split at zero
    case isFalse => cases Result.ok_injective zero
    iterate 2 obtain ⟨_, _, zero⟩ := bind_eq_ok zero
    split at zero <;> cases Result.ok_injective zero
    exact .noReads (fun _ => ready) stop.symm
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨neutral, _, run⟩ := bind_lift_ok run
  obtain ⟨route, _, test, finish⟩ := MBody.evalWith_bind_ok run
  have post := conv_step_neutral_cancel own x p neutral calls ih _ _ _ test legal ready
  cases route
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ test
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ finish)
    (conv_step_finish_cancel own x _ calls ih _ _ _ finish (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem l014_cancel_conv_member_step (own : Option InputId) (x : ConvStepInput) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_step.index x)
      (members Engine.conv_step.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.1.aborted = false at ready
  change CancelMemberPost (stepExit out) q rest
  rw [show members Engine.conv_step.index = Engine.conv_step.member from member_eq% Engine.conv_step.index] at run
  unfold Engine.conv_step.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨a, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  obtain ⟨route, _, test, finish⟩ := MBody.evalWith_bind_ok run
  have post := conv_step_head_cancel own x a b calls ih _ _ _ test legal ready
  cases route
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ test
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ finish)
    (conv_step_pi_cancel own x _ calls ih _ _ _ finish (allReplies_suffix (cut ▸ legal)) ready)

open Lean Meta Elab Term in
local elab "congruent_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.congruent_step.member).value? | throwError "missing congruence step"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let view := List.replicate 4 step
  let neutral := view ++ [start, (``nbe.Val.casesOn, 7), (``nbe.Val.casesOn, 7)] ++
    List.replicate 4 step ++ [(``dite, 0)]
  match phase.getId with
  | `head => cancelContinuation e (view ++ [start])
  | `project => cancelContinuation e (neutral ++ [start])
  | `spines => cancelContinuation e (neutral ++ [step])
  | `binder => cancelContinuation e (view ++ [step, (``Sum.casesOn, 1)])
  | _ => throwError "unknown congruence phase"

private noncomputable def congruentHead := congruent_part head
private noncomputable def congruentProject := congruent_part project
private noncomputable def congruentSpines := congruent_part spines
private noncomputable def congruentBinder := congruent_part binder
private abbrev CongruentInput := In Engine.congruent_step.index
private abbrev CongruentAnswer := Out Engine.congruent_step.index
private abbrev CongruentChoice := Unit ⊕ CongruentAnswer ⊕ (nbe.Engine × U32)

private def congruentExit (p : CongruentAnswer) := cancelExit (resultFailed p.1) p.2.1
private def congruentRoute (en : nbe.Engine) (s : Unit ⊕ CongruentAnswer) :=
  s.elim (fun _ => cancelExit false en) congruentExit
private def congruentChoiceExit (en : nbe.Engine) (s : CongruentChoice) :=
  s.elim (fun _ => cancelExit false en) (fun r => r.elim congruentExit (fun p => cancelExit false p.1))

private theorem congruent_project_cancel (own : Option InputId) (x : CongruentInput) (hx hy : nbe.Head) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (congruentChoiceExit x.1 out) q rest) (congruentProject x hx hy) := by
  intro calls ih q out rest run legal ready
  unfold congruentProject at run
  cases hx with
  | Proj nx ix _ =>
    obtain ⟨s, _, project, done⟩ := MBody.evalWith_bind_ok run
    clear run
    have run := project
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok done
    have same : s = out := by cases s <;> exact Result.ok_injective ret
    subst out
    cases hy with
    | Proj ny iy _ =>
      by_cases different : (nx != ny) = true
      · replace run := (evalWith_dite_pos different).symm.trans run
        family_stop
      replace run := (evalWith_dite_neg different).symm.trans run
      by_cases idx : (ix != iy) = true
      · replace run := (evalWith_dite_pos idx).symm.trans run
        family_stop
      obtain ⟨⟨r, _, _⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_neg idx).symm.trans run)
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases r
      case Err =>
        cases Result.ok_injective ret
        exact (ih _ _ _ _ _ call).2 legal ready
      rename_i b
      cases b <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
    | _ => family_stop
  | _ => family_stop

private theorem congruent_spines_cancel (own : Option InputId) (x : CongruentInput)
    (hx : nbe.Head) (sx : U32) (hy : nbe.Head) (sy : U32) (s : CongruentChoice) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q →
        ∀ start, CancelMemberPost (congruentChoiceExit x.1 s) start q → (∃ used, start = used ++ q) →
          CancelMemberPost (congruentRoute x.1 out) start rest) (congruentSpines x hx sx hy sy s) := by
  intro calls ih q out rest run legal start post before
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold congruentSpines at run
  obtain ⟨route, mid, step, done⟩ := MBody.evalWith_bind_ok run
  have front : CancelMemberPost (route.elim (fun p => cancelExit false p.1) congruentExit) start mid := by
    rcases s with _ | _ | _
    case inl =>
      obtain ⟨⟨b, _⟩, _, eq, step⟩ := bind_body_ok step
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
      obtain ⟨_, cut⟩ := before
      refine cancel_compose_after_false cut (post.false_of_success cut rfl) (body_prefix _ _ eq) ?_
      cases b <;> cases Result.ok_injective ret <;>
        exact .quiet (by reads_within) eq (fun _ => (same_head_abort eq).trans (post.1 rfl))
    all_goals
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective ret
      exact post
  rcases route with ⟨en, budget⟩ | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok done
    cases Result.ok_injective ret
    exact front
  obtain ⟨_, cut⟩ := before
  obtain ⟨_, after⟩ := member_prefix consumed _ _ step
  rw [after, ← List.append_assoc] at cut
  refine cancel_compose_after_false cut (front.false_of_success cut rfl) (member_prefix consumed _ _ done) ?_
  have ready : en.aborted = false := front.1 rfl
  have legal := allReplies_suffix (after ▸ legal)
  have run := done
  step_require ((sx != sy) = true)
  iterate 9 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨res, _, call, run⟩ := bind_call_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases res <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready

private theorem congruent_head_cancel (own : Option InputId) (x : CongruentInput) (a b : nbe.Val) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (congruentRoute x.1 out) q rest) (congruentHead x a b) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold congruentHead at run
  cases a
  case Neutral hx sx =>
    cases b
    case Neutral hy sy =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨i, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨j, _, run⟩ := bind_lift_ok run
      by_cases mismatch : (i != j) = true
      · replace run := (evalWith_dite_pos mismatch).symm.trans run
        family_stop
      obtain ⟨s, _, project, finish⟩ := MBody.evalWith_bind_ok ((evalWith_dite_neg mismatch).symm.trans run)
      have post := congruent_project_cancel own x hx hy calls ih _ _ _ project legal ready
      obtain ⟨_, cut⟩ := member_prefix consumed _ _ project
      exact congruent_spines_cancel own x hx sx hy sy s calls ih _ _ _ finish
        (allReplies_suffix (cut ▸ legal)) _ post ⟨_, cut⟩
    all_goals family_stop
  case «Sort» => cancel_sort_pair
  case Nat => cancel_nat_pair
  case Lam | Pi => cases b <;> family_stop
  all_goals family_stop

private theorem congruent_binder_cancel (own : Option InputId) (x : CongruentInput) (u : Unit) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (congruentExit out) q rest) (congruentBinder x u) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold congruentBinder at run
  iterate 2 checked_child
  obtain ⟨⟨r, first, _⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed r) first) _ mid :=
    (ih _ _ _ _ _ step).2 legal ready
  cases r
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  rename_i b
  obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := post.1 rfl
  step_require (b = true)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨val, _, run⟩ := bind_lift_ok run
  cases val
  all_goals
    obtain ⟨⟨r, _, _⟩, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact (ih _ _ _ _ _ call).2 legal ready

private theorem l014_cancel_congruent_member_step (own : Option InputId) (x : CongruentInput) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.congruent_step.index x)
      (members Engine.congruent_step.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.1.aborted = false at ready
  change CancelMemberPost (congruentExit out) q rest
  rw [show members Engine.congruent_step.index = Engine.congruent_step.member from member_eq% Engine.congruent_step.index] at run
  unfold Engine.congruent_step.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨a, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  obtain ⟨route, _, test, finish⟩ := MBody.evalWith_bind_ok run
  have post := congruent_head_cancel own x a b calls ih _ _ _ test legal ready
  cases route
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ test
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ finish)
    (congruent_binder_cancel own x () calls ih _ _ _ finish (allReplies_suffix (cut ▸ legal)) ready)

open Lean Meta Elab Term in
local elab "delta_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.conv_delta.member).value? | throwError "missing delta body"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let left := (``Sum.casesOn, 1)
  let yes := (``dite, 1)
  let reduce := [step, step, step, left]
  let probe := reduce ++ reduce
  let elim := probe ++ [step, step, step, step, left, step, (``core.result.Result.casesOn, 1), (``Option.casesOn, 1)]
  let defs := elim ++ reduce ++ reduce ++ List.replicate 4 step
  let both := defs ++ [start, yes, yes] ++ List.replicate 5 step
  match phase.getId with
  | `probe => cancelContinuation e probe
  | `elim => cancelContinuation e elim
  | `defs => cancelContinuation e (defs ++ [start])
  | `rank => cancelContinuation e (both ++ [start])
  | `pair => cancelContinuation e (both ++ [step])
  | `finish => cancelContinuation e (defs ++ [step, left])
  | `proj => cancelContinuation e (defs ++ [step, left, step, left])
  | _ => throwError "unknown delta phase"

private noncomputable def deltaProbe := delta_part probe
private noncomputable def deltaElim := delta_part elim
private noncomputable def deltaDefs := delta_part defs
private noncomputable def deltaRank := delta_part rank
private noncomputable def deltaPair := delta_part pair
private noncomputable def deltaFinish := delta_part finish
private noncomputable def deltaProj := delta_part proj
set_option hygiene false in
local macro "delta_cold" : tactic => `(tactic| (
  exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready))

set_option hygiene false in
local macro "delta_require " test:term : tactic => `(tactic| (
  by_cases pass : $test
  case neg =>
    replace run := (evalWith_dite_neg pass).symm.trans run
    delta_cold
  replace run := (evalWith_dite_pos pass).symm.trans run))

set_option hygiene false in
local macro "delta_reduce" : tactic => `(tactic| (
  obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact post
  rename_i opt
  cases opt <;> cases Result.ok_injective ret <;> exact post))

set_option hygiene false in
local macro "delta_continue " proof:tactic : tactic => `(tactic| (
  obtain ⟨s, mid, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (stepRoute s) q mid := by
    have run := branch
    $proof:tactic
  cases s
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := post.1 rfl
  let q := mid))

private theorem delta_proj_cancel (own : Option InputId) (x : ConvStepInput) (en : nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (stepExit out) q rest) (deltaProj x en) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  have cold (call : calls Engine.conv_cold.index (en, x.2.1, x.2.2.1, x.2.2.2) q = .ok (out, rest)) :
      CancelMemberPost (stepExit out) q rest := (ih _ _ _ _ _ call).2 legal ready
  unfold deltaProj at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨a, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  cases a with
  | Neutral hx _ =>
    cases b with
    | Neutral hy _ =>
      cases hx with
      | Proj nx ix _ =>
        cases hy with
        | Proj ny iy _ =>
          delta_require (nx = ny)
          delta_require (ix = iy)
          obtain ⟨diff, _, run⟩ := bind_lift_ok run
          delta_require (diff = true)
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨i, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨j, _, run⟩ := bind_lift_ok run
          delta_require (i = j)
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨b7, _, run⟩ := bind_lift_ok run
          obtain ⟨s7, pos7, recvBranch, run⟩ := MBody.evalWith_bind_ok run
          have hRecv : CancelMemberPost (s7.elim (fun p => cancelExit false p.1) stepExit) q pos7 := by
            by_cases h7 : b7 = true
            · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos h7).symm.trans recvBranch)
              cases Result.ok_injective ret
              exact .noReads (fun _ => ready) stop.symm
            have run := (evalWith_dite_neg h7).symm.trans recvBranch
            obtain ⟨⟨b8, first⟩, midEq, eq, run⟩ := bind_body_ok run
            refine quiet_read_then_member ?_ eq (member_prefix consumed _ _ run) ?_
            · reads_within
            obtain ⟨_, cut⟩ := body_prefix _ _ eq
            have legal := allReplies_suffix (cut ▸ legal)
            have ready := (same_head_abort eq).trans ready
            obtain ⟨s8, pos8, convBranch, run⟩ := MBody.evalWith_bind_ok run
            have h8 : CancelMemberPost (s8.elim (fun p => cancelExit false p.1) stepExit) midEq pos8 := by
              by_cases h8b : b8 = true
              · have run := (evalWith_dite_pos h8b).symm.trans convBranch
                obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
                obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
                cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
              · have run := (evalWith_dite_neg h8b).symm.trans convBranch
                obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
                obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
                cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
            obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
            cases s8 <;> cases Result.ok_injective ret <;> exact h8
          rcases s7 with ⟨e9, recvEq⟩ | _
          case inr =>
            obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
            cases Result.ok_injective ret
            exact hRecv
          obtain ⟨_, cut⟩ := member_prefix consumed _ _ recvBranch
          refine cancel_compose_after_false cut (hRecv.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
          have legal := allReplies_suffix (cut ▸ legal)
          have ready : e9.aborted = false := hRecv.1 rfl
          delta_require (recvEq = true)
          checked_child
          rename_i yes _
          delta_require (yes = true)
          family_stop
        | _ => exact cold (MBody.evalWith_call_ok run)
      | _ => exact cold (MBody.evalWith_call_ok run)
    | _ => exact cold (MBody.evalWith_call_ok run)
  | _ => exact cold (MBody.evalWith_call_ok run)

private theorem delta_finish_cancel (own : Option InputId) (x : ConvStepInput) (a : Bool × nbe.Engine)
    (en : nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (stepExit out) q rest) (deltaFinish x a en) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold deltaFinish at run
  delta_continue (step_require (a.1 = true); step_compare)
  exact delta_proj_cancel own x _ calls ih _ _ _ run legal ready

private abbrev DeltaValues := nbe.Engine × Option nbe.V × Option nbe.V
private abbrev DeltaChoice := nbe.Engine ⊕ ConvStepAnswer ⊕ DeltaValues
private def deltaChoiceExit (s : DeltaChoice) :=
  s.elim (cancelExit false) (fun r => r.elim stepExit (fun p => cancelExit false p.1))

private theorem delta_rank_cancel (own : Option InputId) (x : ConvStepInput) (rx ry : U8 × U32)
    (a : Bool × nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → a.2.aborted = false →
        CancelMemberPost (deltaChoiceExit out) q rest) (deltaRank x rx ry a) := by
  intro calls ih q out rest run legal ready
  unfold deltaRank at run
  by_cases same : a.1 = true
  · replace run := (evalWith_dite_pos same).symm.trans run
    family_stop
  replace run := (evalWith_dite_neg same).symm.trans run
  cancel_stop_if_true
  obtain ⟨more, _, run⟩ := bind_lift_ok run
  by_cases higher : more = true
  case' pos => replace run := (evalWith_dite_pos higher).symm.trans run
  case' neg => replace run := (evalWith_dite_neg higher).symm.trans run
  all_goals
    obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready

set_option hygiene false in
local macro "delta_next" : tactic => `(tactic| (
  iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact .noReads (fun _ => ready) stop.symm))

private theorem delta_pair_cancel (own : Option InputId) (x : ConvStepInput) (s : DeltaChoice) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q →
        ∀ start, CancelMemberPost (deltaChoiceExit s) start q → (∃ used, start = used ++ q) →
          CancelMemberPost (stepRoute out) start rest) (deltaPair x s) := by
  intro calls ih q out rest run legal start post before
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold deltaPair at run
  obtain ⟨route, mid, step, done⟩ := MBody.evalWith_bind_ok run
  have front : CancelMemberPost (route.elim (fun p => cancelExit false p.1) stepExit) start mid := by
    rcases s with en | _ | _
    case inl =>
      obtain ⟨_, cut⟩ := before
      refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ step) ?_
      have ready : en.aborted = false := post.1 rfl
      have run := step
      checked_child
      obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
    all_goals
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
      cases Result.ok_injective ret
      exact post
  rcases route with ⟨en, sx, sy⟩ | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok done
    cases Result.ok_injective ret
    exact front
  obtain ⟨_, cut⟩ := before
  obtain ⟨_, after⟩ := member_prefix consumed _ _ step
  rw [after, ← List.append_assoc] at cut
  refine cancel_compose_after_false cut (front.false_of_success cut rfl) (member_prefix consumed _ _ done) ?_
  have ready : en.aborted = false := front.1 rfl
  have legal := allReplies_suffix (after ▸ legal)
  have run := done
  cases sx
  case none =>
    cases sy
    case none =>
      checked_child
      rename_i left _
      checked_child
      rename_i right _
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      cases left <;> cases right
      case none.none =>
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
      all_goals delta_next
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    delta_next
  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
  delta_next

private theorem delta_defs_cancel (own : Option InputId) (x : ConvStepInput) (en : nbe.Engine)
    (left right : Bool) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (stepRoute out) q rest) (deltaDefs x en left right) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold deltaDefs at run
  by_cases first : left = true
  case neg =>
    replace run := (evalWith_dite_neg first).symm.trans run
    step_require (right = true)
    delta_reduce
  replace run := (evalWith_dite_pos first).symm.trans run
  by_cases second : right = true
  case neg =>
    replace run := (evalWith_dite_neg second).symm.trans run
    delta_reduce
  replace run := (evalWith_dite_pos second).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_quiet_read rx
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_quiet_read ry
  obtain ⟨a, _, eq, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ eq (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ eq
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := (same_head_abort eq).trans ready
  obtain ⟨s, _, branch, done⟩ := MBody.evalWith_bind_ok run
  have post := delta_rank_cancel own x rx ry a calls ih _ _ _ branch legal ready
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  exact delta_pair_cancel own x s calls ih _ _ _ done (allReplies_suffix (cut ▸ legal)) _ post ⟨_, cut⟩

set_option hygiene false in
local macro "delta_side" : tactic => `(tactic| (
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨yes, _, run⟩ := bind_lift_ok run
  delta_continue (step_require (yes = true); delta_reduce)))

private theorem delta_elim_cancel (own : Option InputId) (x : ConvStepInput) (a : Bool × nbe.Engine)
    (en : nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (stepExit out) q rest) (deltaElim x a (.Ok none, en)) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold deltaElim at run
  iterate 2 delta_side
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨right, _, run⟩ := bind_lift_ok run
  delta_continue (exact delta_defs_cancel own x _ left right calls ih _ _ _ run legal ready)
  exact delta_finish_cancel own x a _ calls ih _ _ _ run legal ready

private theorem absent_loop_frame {en : nbe.Engine} {sx sy : U32} {mask : U64} {i : Usize}
    {out : Sum nbe.Engine nbe.Engine}
    (run : nbe.Engine.absent_pair_loop en sx sy mask i = .ok out) :
    out = .inl en ∨ out = .inr en := by
  rw [nbe.Engine.absent_pair_loop.eq_1] at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨sl, _, run⟩ := bind_eq_ok run
  by_cases hi : i < sl.len
  · simp only [hi, ↓reduceIte] at run
    obtain ⟨u, _, run⟩ := bind_eq_ok run
    obtain ⟨v, hv, tail⟩ := bind_eq_ok run
    cases v with
    | inr e =>
      cases u
      · iterate 6 obtain ⟨_, _, hv⟩ := bind_eq_ok hv
        obtain ⟨b, _, hv⟩ := bind_eq_ok hv
        cases b <;> cases Result.ok_injective hv
        exact .inl (Result.ok_injective tail).symm
      · cases Result.ok_injective hv
    | inl _ =>
      obtain ⟨j, hj, tail⟩ := bind_eq_ok tail
      have hlt : i.val < sl.val.length := hi
      have hinc : j.val = i.val + 1 := by
        rw [← Result.ok_injective hj]
        exact Leap.Refinement.Models.usize_wrapping_add_val i (1#usize) (hlt.trans_le sl.property)
      exact absent_loop_frame tail
  · simp only [hi, ↓reduceIte] at run
    exact .inr (Result.ok_injective run).symm
termination_by Usize.max - i.val
decreasing_by have := sl.property; omega

private theorem absent_pair_abort {en next : nbe.Engine} {x y : nbe.V}
    {q rest : Cursor pureSignature} {answer : Bool}
    (run : (Engine.absent_pair en x y).eval (Engine.absent_pair en x y).entry q =
      .ok ((answer, next), rest)) : next.aborted = en.aborted := by
  rw [Engine.absent_pair.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨a, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨b, _, run⟩ := body_bind_lift_ok run
  cases a with
  | Neutral head sx =>
    cases b with
    | Neutral _ sy =>
      cases head with
      | Const n lv cls =>
        cases cls <;> try (cases Result.ok_injective (body_lift_ok run).1; rfl)
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨len, _, run⟩ := body_bind_lift_ok run
        by_cases wide : len > 64#u32
        · cases Result.ok_injective (body_lift_ok ((body_dite_pos wide).symm.trans run)).1; rfl
        replace run := (body_dite_neg wide).symm.trans run
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨l, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨r, _, run⟩ := body_bind_lift_ok run
        by_cases diff : (l != r) = true
        · cases Result.ok_injective (body_lift_ok ((body_dite_pos diff).symm.trans run)).1; rfl
        replace run := (body_dite_neg diff).symm.trans run
        obtain ⟨⟨same, e⟩, _, sh, run⟩ := body_bind_ok run
        have frame := same_head_abort sh
        cases same
        · have ret := (body_lift_ok ((body_dite_neg (show false ≠ true by decide)).symm.trans run)).1
          cases Result.ok_injective ret; exact frame
        obtain ⟨⟨_, e'⟩, _, hmask, run⟩ := body_bind_ok run
        have he : e' = e := absent_arguments_abort_frame hmask
        subst e'
        obtain ⟨_, hloop, ret⟩ := bind_eq_ok (body_lift_ok run).1
        rcases absent_loop_frame hloop with rfl | rfl <;> cases Result.ok_injective ret <;> exact frame
      | _ => cases Result.ok_injective (body_lift_ok run).1; rfl
    | _ => cases Result.ok_injective (body_lift_ok run).1; rfl
  | _ => cases Result.ok_injective (body_lift_ok run).1; rfl

private def scanAborted (out : Sum (Bool × nbe.Engine) (nbe.Engine × nbe.V × nbe.V)) : Bool :=
  match out with
  | .inl (_, e) => e.aborted
  | .inr (e, _) => e.aborted

private theorem scan_abort {en : nbe.Engine} {x y : nbe.V} {fuel i : Usize}
    {sx sy : U32} {next : Option (nbe.V × nbe.V)}
    {e1 e2 e3 : env.Environment} {c c1 c2 : synthetic.Context}
    {s s3 : Slice scope_backend.PackedNode} {s1 s4 : Slice (Array U32 2#usize)}
    {s2 s5 : Slice env.DeclMeta}
    {q rest : Cursor pureSignature} {r : Sum (Bool × nbe.Engine) (nbe.Engine × nbe.V × nbe.V)}
    (h : let body := Engine.congruent_chain_loop0_loop0 en x y fuel sx sy next i
           e1 c s s1 s2 e2 c1 s3 s4 s5 e3 c2
         body.eval body.entry q = Result.ok (r, rest)) :
    scanAborted r = en.aborted := by
  dsimp only at h
  rw [Engine.congruent_chain_loop0_loop0.eq_body] at h
  refine Body.mutual_spec (spec := fun _ (p : nbe.Engine × _ × _ × _ × _ × _ × _ × _ ×
      _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _) _ out _ => scanAborted out = p.1.aborted)
    _ ?_ () (en, x, y, fuel, sx, sy, next, i, e1, c, s, s1, s2, e2, c1, s3, s4, s5, e3, c2) q r rest h
  intro _ ⟨e, x, y, fuel, sx, sy, next, i, e1, c, s, s1, s2, e2, c1, s3, s4, s5, e3, c2⟩ cc ih start out finish run
  dsimp only at run ⊢
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨sl, _, run⟩ := bind_lift_ok run
  obtain ⟨step, mid, stepRun, tail⟩ := MBody.evalWith_bind_ok run
  by_cases hi : i < sl.len
  case neg =>
    replace stepRun := (evalWith_dite_neg hi).symm.trans stepRun
    obtain ⟨st, _⟩ := MBody.evalWith_lift_ok stepRun
    cases next <;> cases Result.ok_injective st <;>
      cases Result.ok_injective (MBody.evalWith_lift_ok tail).1 <;> rfl
  replace stepRun := (evalWith_dite_pos hi).symm.trans stepRun
  iterate 6 obtain ⟨_, _, stepRun⟩ := bind_lift_ok stepRun
  obtain ⟨ne, _, stepRun⟩ := bind_lift_ok stepRun
  obtain ⟨choice, cut, choose, follow⟩ := MBody.evalWith_bind_ok stepRun
  have kept : (match choice with
    | .inl (z, _) => z.aborted
    | .inr (_, z) => z.aborted) = e.aborted := by
    cases ne
    · have eq := (MBody.evalWith_lift_ok choose).1
      cases Result.ok_injective eq
      rfl
    obtain ⟨⟨hit, e'⟩, _, hr, last⟩ := MBody.evalWith_bind_ok choose
    have post := absent_pair_abort (MBody.evalWith_ofBody_ok hr)
    obtain ⟨d, hd, heq⟩ := bind_eq_ok (MBody.evalWith_lift_ok last).1
    cases hit <;> cases next <;> cases Result.ok_injective hd <;>
      cases Result.ok_injective heq <;> exact post
  have final := (MBody.evalWith_lift_ok follow).1
  rcases choice with ⟨e', o⟩ | ⟨v, e'⟩
  · obtain ⟨_, _, final⟩ := bind_eq_ok final
    cases Result.ok_injective final
    exact (ih () _ _ _ _ (MBody.evalWith_call_ok tail)).trans kept
  · cases Result.ok_injective final
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    exact kept

private theorem congruent_chain_abort {en next : nbe.Engine} {x y : nbe.V}
    {q rest : Cursor pureSignature} {answer : Bool}
    (h : (Engine.congruent_chain en x y).eval (Engine.congruent_chain en x y).entry q =
      .ok ((answer, next), rest)) : next.aborted = en.aborted := by
  rw [Engine.congruent_chain.eq_body, Engine.congruent_chain_loop0.eq_body] at h
  refine Body.mutual_spec (spec := fun _ (p : nbe.Engine × nbe.V × nbe.V × Usize × env.Environment × synthetic.Context)
      _ (out : Bool × nbe.Engine) _ => out.2.aborted = p.1.aborted)
    _ ?_ () (en, x, y, alloc.vec.Vec.len en.s.vals, en.env, en.context) q (answer, next) rest h
  intro _ ⟨e, x, y, fuel, ev, ctx⟩ cc ih start out finish run
  dsimp only at run ⊢
  obtain ⟨ne, _, run⟩ := bind_lift_ok run
  cases ne
  · cases Result.ok_injective (MBody.evalWith_lift_ok run).1; rfl
  by_cases hz : fuel = 0#usize
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos hz).symm.trans run)).1
    rfl
  replace run := (evalWith_dite_neg hz).symm.trans run
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨vx, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨vy, _, run⟩ := bind_lift_ok run
  cases vx with
  | Neutral _ sx =>
    cases vy with
    | Neutral _ sy =>
      obtain ⟨⟨same, e'⟩, mid, sh, run⟩ := MBody.evalWith_bind_ok run
      have frame := same_head_abort (MBody.evalWith_ofBody_ok sh)
      cases same
      · cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact frame
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨len, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨len2, _, run⟩ := bind_lift_ok run
      by_cases diff : (len != len2) = true
      · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos diff).symm.trans run)).1
        exact frame
      replace run := (evalWith_dite_neg diff).symm.trans run
      obtain ⟨result, cut, scan, tail⟩ := MBody.evalWith_bind_ok run
      have post := scan_abort (MBody.evalWith_ofBody_ok scan)
      rcases result with p | ⟨z, a, b⟩
      · cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
        exact post.trans frame
      exact (ih () _ _ _ _ (MBody.evalWith_call_ok tail)).trans (post.trans frame)
    | _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; rfl
  | _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; rfl

set_option hygiene false in
local macro "delta_chain" : tactic => `(tactic| (
  by_cases empty : budget = 0#u32
  case neg =>
    replace run := (evalWith_dite_neg empty).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos empty).symm.trans run
  by_cases unfolded : x.2.2.2 = true
  · replace run := (evalWith_dite_pos unfolded).symm.trans run
    family_stop
  replace run := (evalWith_dite_neg unfolded).symm.trans run
  by_cases inactive : core.option.Option.is_none first.probe = true
  case neg =>
    replace run := (evalWith_dite_neg inactive).symm.trans run
    family_stop
  replace run := (evalWith_dite_pos inactive).symm.trans run
  obtain ⟨⟨hit, e⟩, _, scan, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ scan (member_prefix consumed _ _ run) ?_
  · reads_within
  have ready := (congruent_chain_abort scan).trans ready
  cases hit <;> family_stop))

set_option hygiene false in
local macro "delta_probe" : tactic => `(tactic| (
  step_require (same = true)
  step_require (rank.1 > 0#u8)
  obtain ⟨⟨r, first, budget⟩, mid, step, run⟩ := bind_call_ok run
  have post : CancelMemberPost (cancelExit (resultFailed r) first) _ mid :=
    (ih _ _ _ _ _ step).2 legal ready
  cases r
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  rename_i b
  obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := post.1 rfl
  by_cases yes : b = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    family_stop
  replace run := (evalWith_dite_neg yes).symm.trans run
  let q := mid
  delta_continue delta_chain
  step_compare))

private theorem delta_probe_cancel (own : Option InputId) (x : ConvStepInput) (en : nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (stepExit out) q rest) (deltaProbe x en) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold deltaProbe at run
  obtain ⟨⟨same, next⟩, _, eq, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ eq (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ eq
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := (same_head_abort eq).trans ready
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨rank, q, read, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ read (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  delta_continue delta_probe
  checked_child
  rename_i opt _
  cases opt
  case some => family_stop
  exact delta_elim_cancel own x (same, next) _ calls ih _ _ _ run legal ready

private theorem l014_cancel_conv_delta_step (own : Option InputId) (x : In Engine.conv_delta.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.conv_delta.index x)
      (members Engine.conv_delta.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.1.aborted = false at ready
  change CancelMemberPost (stepExit out) q rest
  rw [show members Engine.conv_delta.index = Engine.conv_delta.member from member_eq% Engine.conv_delta.index] at run
  unfold Engine.conv_delta.member at run
  iterate 2 delta_side
  exact delta_probe_cancel own x _ calls ih _ _ _ run legal ready

open Lean Meta Elab Term in
local elab "eta_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.structure_eta.member).value? | throwError "missing eta body"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let left := (``Sum.casesOn, 1)
  let success := (``core.result.Result.casesOn, 1)
  let neutral := (``nbe.Val.casesOn, 7)
  let no := (``dite, 0)
  let typed := [step, step, neutral, step, step, (``dite, 1), step, step, left]
  let induct := typed ++ [step, success, step, step, neutral, (``nbe.Head.casesOn, 0), no, step,
    success, step, success, (``env.Kind.casesOn, 3)]
  let ctor := induct ++ [step, left, step, left, step, step, success, (``env.Kind.casesOn, 2)]
  match phase.getId with
  | `typed => cancelContinuation e typed
  | `induct => cancelContinuation e induct
  | `ctor => cancelContinuation e ctor
  | `test => cancelContinuation e (ctor ++ [step, step, step, no, start])
  | `finish => cancelContinuation e (ctor ++ [step, step, step, no, step, left])
  | _ => throwError "unknown eta phase"

private noncomputable def etaTyped := eta_part typed
private noncomputable def etaInduct := eta_part induct
private noncomputable def etaCtor := eta_part ctor
private noncomputable def etaTest := eta_part test
private noncomputable def etaFinish := eta_part finish
private abbrev EtaInput := In Engine.structure_eta.index
private abbrev EtaAnswer := Out Engine.structure_eta.index
private def etaExit (p : EtaAnswer) := cancelExit (resultFailed p.1) p.2
private def etaRoute (s : nbe.Engine ⊕ EtaAnswer) := s.elim (cancelExit false) etaExit

private theorem eta_finish_cancel (own : Option InputId) (x : EtaInput) (sp : U32) (ls : nbe.List)
    (params : Usize) (ctor : U32) (fields : Usize) (en : nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (etaExit out) q rest) (etaFinish x sp ls params ctor fields en) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold etaFinish at run
  obtain ⟨⟨_, _⟩, _, mk, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ mk (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ mk
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := (constant_abort_frame mk).trans ready
  iterate 6 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨s, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ready
  cases s
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := child.1
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  have tail := ih _ _ _ _ _ (MBody.evalWith_call_ok run)
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
    (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

set_option hygiene false in
local macro "cancel_reject " test:term : tactic => `(tactic| (
  by_cases reject : $test
  · replace run := (evalWith_dite_pos reject).symm.trans run
    family_stop
  replace run := (evalWith_dite_neg reject).symm.trans run))

private theorem eta_test_cancel (own : Option InputId) (x : EtaInput) (sp : U32) (ls : nbe.List)
    (prop : Bool) (params : Usize) (result : U32) (en : nbe.Engine) (d : env.Decl)
    (parent : U32) (arity fields len : Usize) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (etaRoute out) q rest)
      (etaTest x sp ls prop params result (.Ok d, en) d parent arity fields len) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold etaTest at run
  step_require (prop = true)
  step_require (x.2.2.2 = true)
  cancel_stop_if_true
  cancel_quiet_read zero
  step_require (zero = true)
  cancel_reject ((parent != x.2.1) = true)
  cancel_reject ((fields != 2#usize) = true)
  cancel_reject ((arity != params) = true)
  cancel_reject ((len != params) = true)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨levels, _, run⟩ := bind_lift_ok run
  cancel_reject ((levels.len != d.params.len) = true)
  step_compare

private theorem eta_ctor_cancel (own : Option InputId) (x : EtaInput) (sp : U32) (ls : nbe.List)
    (prop : Bool) (params : Usize) (result ctor : U32) (en : nbe.Engine) (d : env.Decl)
    (parent : U32) (arity fields : Usize) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (etaExit out) q rest)
      (etaCtor x sp ls prop params result ctor (.Ok d, en) d parent arity fields) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold etaCtor at run
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  cancel_reject (len < params)
  obtain ⟨s, _, test, finish⟩ := MBody.evalWith_bind_ok run
  have post := eta_test_cancel own x sp ls prop params result en d parent arity fields len calls ih _ _ _ test legal ready
  cases s
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ test
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ finish)
    (eta_finish_cancel own x sp ls params ctor fields _ calls ih _ _ _ finish
      (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem eta_induct_cancel (own : Option InputId) (x : EtaInput) (sp : U32) (ls : nbe.List)
    (prop : Bool) (en : nbe.Engine) (info : env.Decl) (params indices : Usize)
    (ctors : alloc.vec.Vec U32) (a b : Bool) (n : Usize) (aux : alloc.vec.Vec U32) (result last : U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (etaExit out) q rest)
      (etaInduct x sp ls prop (.Ok info, en) info params indices ctors a b n aux result last) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold etaInduct at run
  obtain ⟨s, mid, test, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (etaRoute s) q mid := by
    have run := test
    by_cases isProp : prop = true
    · replace run := (evalWith_dite_pos isProp).symm.trans run
      family_stop
    obtain ⟨zero, _, eq, run⟩ := bind_body_ok ((evalWith_dite_neg isProp).symm.trans run)
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases zero <;> cases Result.ok_injective ret <;> exact .quiet (by reads_within) eq (fun _ => ready)
  cases s
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  rename_i first
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ test
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : first.aborted = false := post.1 rfl
  obtain ⟨choice, pos, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (choice.elim (fun _ => cancelExit false first) etaExit) mid pos := by
    have run := branch
    by_cases isProp : prop = true
    · replace run := (evalWith_dite_pos isProp).symm.trans run
      family_stop
    replace run := (evalWith_dite_neg isProp).symm.trans run
    cancel_quiet_read positive
    obtain ⟨s, _, testPositive, done⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok done
    have same : s = choice := by cases s <;> exact Result.ok_injective ret
    subst choice
    by_cases yes : positive = true
    · replace run := (evalWith_dite_pos yes).symm.trans testPositive
      family_stop
    obtain ⟨instanceOk, _, check, run⟩ := bind_body_ok ((evalWith_dite_neg yes).symm.trans testPositive)
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases instanceOk <;> cases Result.ok_injective ret <;> exact .quiet (by reads_within) check (fun _ => ready)
  cases choice
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨ctor, _, run⟩ := bind_lift_ok run
  cancel_decl_read
  dsimp only at run
  cases kind : d.kind <;> rw [kind] at run
  case Constructor parent arity fields =>
    exact eta_ctor_cancel own x sp ls prop params result ctor first d parent arity fields calls ih _ _ _ run legal ready
  all_goals family_stop

private theorem eta_typed_cancel (own : Option InputId) (x : EtaInput) (p : nbe.Engine × nbe.V) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → p.1.aborted = false →
        CancelMemberPost (etaExit out) q rest) (etaTyped x p) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold etaTyped at run
  checked_child
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨val, _, run⟩ := bind_lift_ok run
  cases val with
  | Neutral head sp =>
    cases head with
    | Const i ls _ =>
      cancel_reject ((i != x.2.1) = true)
      checked_child
      rename_i prop _
      cancel_decl_read
      dsimp only at run
      cases kind : d.kind <;> rw [kind] at run
      case Inductive params indices ctors a b n aux result last =>
        exact eta_induct_cancel own x sp ls prop next d params indices ctors a b n aux result last
          calls ih _ _ _ run legal ready
      all_goals family_stop
    | _ => family_stop
  | _ => family_stop

private theorem l014_cancel_structure_eta_step (own : Option InputId) (x : EtaInput) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.structure_eta.index x)
      (members Engine.structure_eta.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.1.aborted = false at ready
  change CancelMemberPost (etaExit out) q rest
  rw [show members Engine.structure_eta.index = Engine.structure_eta.member from
    member_eq% Engine.structure_eta.index] at run
  unfold Engine.structure_eta.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, _, run⟩ := bind_lift_ok run
  cases v
  case Neutral =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨structureOk, start, read, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ read (member_prefix consumed _ _ run) ?_
    · reads_within
    obtain ⟨_, cut⟩ := body_prefix _ _ read
    have legal := allReplies_suffix (cut ▸ legal)
    step_require (structureOk = true)
    obtain ⟨proj, _, run⟩ := bind_lift_ok run
    obtain ⟨s, mid, step, done⟩ := MBody.evalWith_bind_ok run
    have post : CancelMemberPost (memberRouteExit s) start mid := by
      by_cases yes : proj = true
      case' pos => replace step := (evalWith_dite_pos yes).symm.trans step
      case' neg => replace step := (evalWith_dite_neg yes).symm.trans step
      all_goals
        obtain ⟨⟨r, _⟩, _, call, step⟩ := bind_call_ok step
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
        cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
    cases s
    case inr =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok done
      cases Result.ok_injective ret
      exact post
    obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ done)
      (eta_typed_cancel own x _ calls ih _ _ _ done (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
  all_goals family_stop

open Lean Meta Elab Term in
local elab "arithmetic_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.native_arithmetic.member).value? | throwError "missing arithmetic body"
  let step := (``MBody.bind, 0)
  let no := (``dite, 0)
  let someVal := (``Option.casesOn, 0)
  let op := [step, no, step, step, no, step, step, step, someVal, step]
  let args := op ++ [someVal, (``dite, 1)]
  let resume := args ++ List.replicate 8 step
  match phase.getId with
  | `args => cancelContinuation e args
  | `resume => cancelContinuation e resume
  | `compute => cancelContinuation e (resume ++ [step, (``Sum.casesOn, 1), (``core.result.Result.casesOn, 1), someVal])
  | _ => throwError "unknown arithmetic phase"

private noncomputable def arithmeticArgs := arithmetic_part args
private noncomputable def arithmeticResume := arithmetic_part resume
private noncomputable def arithmeticCompute := arithmetic_part compute
private abbrev ArithmeticInput := In Engine.native_arithmetic.index
private abbrev ArithmeticAnswer := Out Engine.native_arithmetic.index
private def arithmeticExit (p : ArithmeticAnswer) := cancelExit (resultFailed p.1) p.2

set_option hygiene false in
local macro "arithmetic_bool" : tactic => `(tactic| (
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨yes, _, run⟩ := bind_lift_ok run
  by_cases positive : yes = true
  case' pos => replace run := (evalWith_dite_pos positive).symm.trans run
  case' neg => replace run := (evalWith_dite_neg positive).symm.trans run
  all_goals
    obtain ⟨⟨r, first⟩, _, known, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ known (member_prefix consumed _ _ run) ?_
    · reads_within
    cases r
    case Err =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .noReads (fun h => by cases h) stop.symm
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, named, run⟩ := bind_body_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .quiet (by reads_within) named (fun _ =>
      (named_abort_frame named).trans ((congrArg nbe.Engine.aborted (known_success_frame known)).trans ready))))

/-- A run whose prefix succeeded without true polls takes any exit that keeps a success live. -/
private theorem CancelMemberPost.retarget {q rest : Cursor pureSignature} {en : nbe.Engine}
    {exit : CancelMemberExit} (post : CancelMemberPost (cancelExit false en) q rest)
    (live : exit.refused = false → exit.aborted = false) : CancelMemberPost exit q rest := by
  refine ⟨live, fun used cut truePoll => ?_⟩
  exact Bool.noConfusion (post.2 used cut truePoll).2.1

private theorem arithmetic_compute_cancel (own : Option InputId) (op : native.Op) (en : nbe.Engine)
    (pair : NativeBigUInt × NativeBigUInt) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => en.aborted = false → CancelMemberPost (arithmeticExit out) q rest)
      (arithmeticCompute op en pair) := by
  intro calls ih q out rest run ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold arithmeticCompute at run
  obtain ⟨s2, mid, run, fin⟩ := MBody.evalWith_bind_ok run
  have armPost : CancelMemberPost (s2.elim (fun t => cancelExit false t.1) arithmeticExit) q mid := by
    cases op
    case Beq | Ble => arithmetic_bool
    all_goals obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    case Add | Mul | Gcd | Land | Lor | Xor | ShiftRight =>
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    case Sub | Div =>
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      split at ret <;>
        (obtain ⟨_, _, ret⟩ := bind_eq_ok ret
         cases Result.ok_injective ret
         exact .noReads (fun _ => ready) stop.symm)
    case Mod =>
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      split at ret
      · cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
      · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
    case Pow =>
      obtain ⟨⟨r, first⟩, count, ret⟩ := bind_eq_ok ret
      have counted : first.aborted = false := (Rec.nbe.Engine.native_count.rec_mode en.native en.wanted
        en.aborted en.probe en _ _ _ ⟨rfl, rfl, rfl, rfl⟩ count).2.2.2.1.trans ready
      cases r
      case Err =>
        cases Result.ok_injective ret
        exact .noReads (fun h => by cases h) stop.symm
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨s3, h3, ret⟩ := bind_eq_ok ret
      have hs3 : s3 = .inl first ∨ ∃ f e, s3 = .inr (.Err f, e) := by
        split at h3
        · split at h3
          · iterate 3 obtain ⟨_, _, h3⟩ := bind_eq_ok h3
            split at h3
            · iterate 2 obtain ⟨_, _, h3⟩ := bind_eq_ok h3
              cases Result.ok_injective h3
              exact .inr ⟨_, _, rfl⟩
            · cases Result.ok_injective h3
              exact .inl rfl
          · cases Result.ok_injective h3
            exact .inl rfl
        · cases Result.ok_injective h3
          exact .inl rfl
      rcases hs3 with rfl | ⟨f, e, rfl⟩
      · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        exact .noReads (fun _ => counted) stop.symm
      · cases Result.ok_injective ret
        exact .noReads (fun h => by cases h) stop.symm
    case ShiftLeft =>
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨s3, h3, ret⟩ := bind_eq_ok ret
      have hs3 : (∃ e r, s3 = .inl (e, r) ∧ e.aborted = false) ∨ ∃ f e, s3 = .inr (.Err f, e) := by
        split at h3
        · cases Result.ok_injective h3
          exact .inl ⟨_, _, rfl, ready⟩
        · obtain ⟨⟨r, first⟩, count, h3⟩ := bind_eq_ok h3
          have counted : first.aborted = false := (Rec.nbe.Engine.native_count.rec_mode en.native en.wanted
            en.aborted en.probe en _ _ _ ⟨rfl, rfl, rfl, rfl⟩ count).2.2.2.1.trans ready
          cases r
          case Err =>
            cases Result.ok_injective h3
            exact .inr ⟨_, _, rfl⟩
          iterate 5 obtain ⟨_, _, h3⟩ := bind_eq_ok h3
          split at h3
          · obtain ⟨⟨_, _⟩, _, h3⟩ := bind_eq_ok h3
            cases Result.ok_injective h3
            exact .inr ⟨_, _, rfl⟩
          · obtain ⟨_, _, h3⟩ := bind_eq_ok h3
            cases Result.ok_injective h3
            exact .inl ⟨_, _, rfl, counted⟩
      rcases hs3 with ⟨e, r, rfl, live⟩ | ⟨f, e, rfl⟩
      · cases Result.ok_injective ret
        exact .noReads (fun _ => live) stop.symm
      · cases Result.ok_injective ret
        exact .noReads (fun h => by cases h) stop.symm
  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok fin
  rw [stop]
  rcases s2 with ⟨e1, op1, result⟩ | p
  · have e1ready : e1.aborted = false := armPost.1 rfl
    refine armPost.retarget (fun h => ?_)
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret
    · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      split at ret
      · obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        cases h
      · obtain ⟨⟨_, _⟩, natRun, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        exact (arithmetic_nat_abort natRun).trans e1ready
    · obtain ⟨⟨_, _⟩, natRun, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact (arithmetic_nat_abort natRun).trans e1ready
  · cases Result.ok_injective ret
    exact armPost

private theorem arithmetic_resume_cancel (own : Option InputId) (op : native.Op) (probed : Bool)
    (r : NativeOperandsResult) (en : nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => ∀ start, CancelMemberPost (cancelExit (resultFailed r) en) start q →
        (∃ used, start = used ++ q) → CancelMemberPost (arithmeticExit out) start rest)
      (arithmeticResume op probed (r, en)) := by
  intro calls ih q out rest run start post before
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold arithmeticResume at run
  obtain ⟨s, reset, run⟩ := bind_lift_ok run
  obtain ⟨used, cut⟩ := before
  have front : CancelMemberPost (s.elim (fun p => cancelExit (resultFailed r) p) arithmeticExit) start q := by
    cases probed
    case false =>
      cases Result.ok_injective reset
      exact post
    simp only [ite_true, core.mem.take, core.default.DefaultBool.default, bind_ok, Aeneas.Std.uncurry_apply_pair] at reset
    by_cases exhausted : en.aborted = true
    · erw [ite_eq_left exhausted] at reset
      cases Result.ok_injective reset
      refine ⟨fun _ => rfl, ?_⟩
      intro pre same polled
      exact Bool.noConfusion (exhausted.symm.trans (post.2 pre same polled).2.2.1)
    erw [ite_eq_right exhausted] at reset
    cases Result.ok_injective reset
    refine ⟨fun _ => rfl, ?_⟩
    intro pre same polled
    obtain ⟨term, refused, _, reached, failure⟩ := post.2 pre same polled
    exact ⟨term, refused, rfl, reached, failure⟩
  cases s
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact front
  rename_i next
  rcases r with opt | err
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact front
  refine cancel_compose_after_false cut (front.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have ready : next.aborted = false := front.1 rfl
  cases opt
  case none => family_stop
  exact arithmetic_compute_cancel own op next _ calls ih _ _ _ run ready

private theorem arithmetic_args_cancel (own : Option InputId) (x : ArithmeticInput) (op : native.Op)
    (enabled : Bool) (yes : enabled = true) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (arithmeticExit out) q rest) (arithmeticArgs x op enabled yes) := by
  intro calls ih q out rest run legal ready
  unfold arithmeticArgs at run
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨en, _⟩, check, run⟩ := bind_lift_ok run
  have fixed : en.aborted = false := by
    split at check
    case isTrue =>
      cases Result.ok_injective check
      exact ready
    obtain ⟨⟨_, _⟩, left, check⟩ := bind_eq_ok check
    obtain ⟨⟨_, _⟩, right, check⟩ := bind_eq_ok check
    cases Result.ok_injective check
    split at right
    case isFalse =>
      cases Result.ok_injective right
      exact (closed_abort left).trans ready
    obtain ⟨⟨_, _⟩, second, right⟩ := bind_eq_ok right
    cases Result.ok_injective right
    exact (closed_abort second).trans ((closed_abort left).trans ready)
  obtain ⟨probed, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  exact arithmetic_resume_cancel own op probed r first calls ih _ _ _ run q (child.2 legal fixed) child.1

private theorem l014_cancel_native_arithmetic_step (own : Option InputId) (x : ArithmeticInput) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.native_arithmetic.index x)
      (members Engine.native_arithmetic.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.1.aborted = false at ready
  change CancelMemberPost (arithmeticExit out) q rest
  rw [show members Engine.native_arithmetic.index = Engine.native_arithmetic.member from
    member_eq% Engine.native_arithmetic.index] at run
  unfold Engine.native_arithmetic.member at run
  cancel_stop_if_true
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  cancel_reject ((len != 2#u32) = true)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_quiet_read sym
  obtain ⟨opt, _, run⟩ := bind_lift_ok run
  cases opt
  case none => family_stop
  rename_i op _
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached
  case some enabled _ =>
    by_cases yes : enabled = true
    · exact arithmetic_args_cancel own x op enabled yes calls ih _ _ _
        ((evalWith_dite_pos yes).symm.trans run) legal ready
    replace run := (evalWith_dite_neg yes).symm.trans run
    family_stop
  obtain ⟨demand, _, run⟩ := bind_lift_ok run
  step_require (demand = true)
  obtain ⟨budget, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, _⟩, _, beat, run⟩ := bind_body_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r <;> cases Result.ok_injective ret <;> exact heartbeat_cancel_post (en := { x.1 with wanted := some x.2.1, budget }) ready beat

open Lean Meta Elab Term in
local elab "iota_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.iota.member).value? | throwError "missing iota body"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let no := (``dite, 0)
  let left := (``Sum.casesOn, 1)
  let success := (``core.result.Result.casesOn, 1)
  let recursor := [step, success, (``env.Kind.casesOn, 1)]
  let initial := recursor ++ [step, step, no] ++ List.replicate 6 step ++ [no, step, step, step]
  let major := initial ++ [step, left, step, step, step, left, step, step, step, step, left, step, step]
  let ctor := major ++ [step, left, step, step, (``nbe.Val.casesOn, 7), (``nbe.Head.casesOn, 0),
    (``nbe.Class.casesOn, 2), step, step, (``Option.casesOn, 0), step, success, (``env.Kind.casesOn, 2)]
  let check := ctor ++ [step, left, no, step, step, step, step, no]
  match phase.getId with
  | `recursor => cancelContinuation e recursor
  | `major => cancelContinuation e (initial ++ [step, left])
  | `literal => cancelContinuation e (major ++ [start])
  | `rule => cancelContinuation e (major ++ [step, left])
  | `ctor => cancelContinuation e ctor
  | `check => cancelContinuation e (check ++ [start])
  | `apply => cancelContinuation e (check ++ [step, left])
  | _ => throwError "unknown iota phase"

private noncomputable def iotaRecursor := iota_part recursor
private noncomputable def iotaMajor := iota_part major
private noncomputable def iotaLiteral := iota_part literal
private noncomputable def iotaRule := iota_part rule
private noncomputable def iotaCtor := iota_part ctor
private noncomputable def iotaCheck := iota_part check
private noncomputable def iotaApply := iota_part apply
private abbrev IotaInput := In Engine.iota.index
private def iotaExit (s : nbe.Engine ⊕ QuotAnswer) :=
  s.elim (cancelExit false) quotExit

private theorem iota_apply_cancel (own : Option InputId) (x : IotaInput)
    (params motives minors idx : Usize) (sp : U32) (rule : env.Rule) (en : nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (quotExit out) q rest) (iotaApply x params motives minors idx sp rule en) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold iotaApply at run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached
  case none =>
    obtain ⟨⟨r, first⟩, _, sub, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ sub (member_prefix consumed _ _ run) ?_
    · reads_within
    cases r
    case Err =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .noReads (fun h => by cases h) stop.symm
    obtain ⟨_, cut⟩ := body_prefix _ _ sub
    have legal := allReplies_suffix (cut ▸ legal)
    have ready := (subst_root_success_abort sub).trans ready
    checked_child
    obtain ⟨inside, _, run⟩ := bind_lift_ok run
    by_cases active : inside = true
    · replace run := (evalWith_dite_pos active).symm.trans run
      iterate 16 obtain ⟨_, _, run⟩ := bind_lift_ok run
      cancel_map_step
    obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_neg active).symm.trans run)
    iterate 16 obtain ⟨_, _, run⟩ := bind_lift_ok run
    cancel_map_step
  iterate 16 obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_map_step

private theorem iota_check_cancel (own : Option InputId) (x : IotaInput) (k : Bool)
    (idx : Usize) (t : nbe.Engine × Bool × nbe.V) (c : U32) (ls : nbe.List)
    (ind : U32) (params : Usize) (en : nbe.Engine) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (iotaExit out) q rest) (iotaCheck x k idx t c ls ind params en) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold iotaCheck at run
  cancel_reject (k = true)
  iterate 5 obtain ⟨_, _, run⟩ := bind_lift_ok run
  iterate 3 checked_child
  obtain ⟨positive, start, read, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ read (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨choice, test, run⟩ := bind_lift_ok run
  cases choice
  case inr =>
    split at test <;> try split at test
    all_goals cases Result.ok_injective test
    family_stop
  obtain ⟨answer, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (quotRoute answer) start mid := by
    have run := step
    by_cases pos : positive = true
    case' pos => replace run := (evalWith_dite_pos pos).symm.trans run
    case' neg =>
      replace run := (evalWith_dite_neg pos).symm.trans run
      checked_child
    all_goals
      obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  rcases answer with ⟨last, yes⟩ | _
  case inr =>
    cases Result.ok_injective ret
    exact post
  cases yes
  case true =>
    cases Result.ok_injective ret
    exact post
  obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) ⟨[], rfl⟩
    (.noReads (fun h => by cases h) rfl)

private theorem iota_ctor_cancel (own : Option InputId) (x : IotaInput)
    (params motives minors : Usize) (k : Bool) (idx : Usize) (t : nbe.Engine × Bool × nbe.V)
    (sp : U32) (ls : nbe.List) (rule : env.Rule) (d : env.Decl) (ind : U32)
    (arity fields : Usize) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → t.1.aborted = false →
        CancelMemberPost (quotExit out) q rest)
      (iotaCtor x params motives minors k idx t sp ls rule (.Ok d, t.1) ind arity fields) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold iotaCtor at run
  obtain ⟨choice, test, run⟩ := bind_lift_ok run
  have shape : choice = .inl t.1 ∨ choice = .inr (.Ok none, t.1) := by
    split at test <;> try split at test
    all_goals cases Result.ok_injective test; simp
  rcases shape with rfl | rfl
  case inr => family_stop
  cancel_reject ((fields != rule.nfields) = true)
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  obtain ⟨total, _, run⟩ := bind_lift_ok run
  cancel_reject ((len != total) = true)
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post := iota_check_cancel own x k idx t _ ls ind arity t.1 calls ih _ _ _ step legal ready
  rcases route with en | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run)
    (iota_apply_cancel own x params motives minors idx sp rule en calls ih _ _ _ run
      (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

private theorem iota_rule_cancel (own : Option InputId) (x : IotaInput)
    (params motives minors : Usize) (rules : alloc.vec.Vec env.Rule) (k : Bool)
    (idx : Usize) (t : nbe.Engine × Bool × nbe.V) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → t.1.aborted = false →
        CancelMemberPost (quotExit out) q rest) (iotaRule x params motives minors rules k idx t) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold iotaRule at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    cases h
    case Const n ls cls =>
      cases cls
      case Constructor =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨⟨opt, _⟩, _, run⟩ := bind_lift_ok run
        cases opt
        case none => family_stop
        rename_i rule _
        cancel_decl_read
        dsimp only at run
        cases kind : d.kind <;> rw [kind] at run
        case Constructor ind arity fields =>
          exact iota_ctor_cancel own x params motives minors k idx t sp ls rule d ind arity fields
            calls ih _ _ _ run legal ready
        all_goals family_stop
      all_goals family_stop
    all_goals family_stop
  all_goals family_stop

private def iotaLiteralExit (s : (nbe.Engine × Bool × nbe.V) ⊕ QuotAnswer) :=
  s.elim (fun p => cancelExit false p.1) quotExit

private theorem iota_literal_cancel (own : Option InputId) (k : Bool) (en : nbe.Engine)
    (v : nbe.V) (node : nbe.Val) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (iotaLiteralExit out) q rest) (iotaLiteral k (en, v) node) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold iotaLiteral at run
  cases node
  case Nat => cancel_cold_nat
  case Str =>
    cancel_reject (k = true)
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ready
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ call
    cases r
    case Ok val =>
      cases val
      case some =>
        refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
        obtain ⟨⟨r, _⟩, _, tail, run⟩ := bind_call_ok run
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
        cases r <;> cases Result.ok_injective ret <;>
          exact (ih _ _ _ _ _ tail).2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl)
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact post
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  all_goals family_stop

private def iotaMajorExit (s : (nbe.Engine × nbe.V) ⊕ QuotAnswer) :=
  s.elim (fun p => cancelExit false p.1) quotExit

set_option hygiene false in
local macro "iota_continue" : tactic => `(tactic| (
  rcases route with p | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : p.1.aborted = false := post.1 rfl))

private theorem iota_major_cancel (own : Option InputId) (x : IotaInput)
    (params motives minors : Usize) (rules : alloc.vec.Vec env.Rule) (k : Bool) (ind : U32)
    (idx : Usize) (pair : nbe.Engine × nbe.V) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → pair.1.aborted = false →
        CancelMemberPost (quotExit out) q rest) (iotaMajor x params motives minors rules k ind idx pair) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold iotaMajor at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨ctor, _, run⟩ := bind_lift_ok run
  obtain ⟨route, mid, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (iotaMajorExit route) q mid := by
    have run := branch
    cancel_reject (ctor = true)
    obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
  iota_continue
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v5, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨k1, cfg1, alreadySucc⟩, _, run⟩ := bind_lift_ok run
  obtain ⟨route, mid2, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (iotaMajorExit route) mid mid2 := by
    by_cases ha : alreadySucc = true
    · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos ha).symm.trans branch)
      cases Result.ok_injective ret
      exact .noReads (fun _ => ready) stop.symm
    have run := (evalWith_dite_neg ha).symm.trans branch
    obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
  iota_continue
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, _, run⟩ := bind_lift_ok run
  obtain ⟨route, _, branch, run⟩ := MBody.evalWith_bind_ok run
  have post := iota_literal_cancel own k p.1 p.2 node calls ih _ _ _ branch legal ready
  iota_continue
  exact iota_rule_cancel own x params motives minors rules k idx p calls ih _ _ _ run legal ready

private theorem iota_recursor_cancel (own : Option InputId) (x : IotaInput) (d : env.Decl)
    (params indices motives minors : Usize) (rules : alloc.vec.Vec env.Rule) (k : Bool) (ind : U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (quotExit out) q rest)
      (iotaRecursor x (.Ok d, x.1) d params indices motives minors rules k ind) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold iotaRecursor at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨ls, _, run⟩ := bind_lift_ok run
  cancel_reject ((d.params.len != ls.len) = true)
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  cancel_reject (len ≤ idx)
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨route, mid, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (iotaMajorExit route) q mid := by
    have run := branch
    step_require (k = true)
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨str, _, run⟩ := bind_lift_ok run
    cancel_reject (str = true)
    obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r
    case Ok opt => cases opt <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
    cases Result.ok_injective ret
    exact (ih _ _ _ _ _ call).2 legal ready
  iota_continue
  exact iota_major_cancel own x params motives minors rules k ind idx p calls ih _ _ _ run legal ready

private theorem l014_cancel_iota_step (own : Option InputId) (x : IotaInput) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.iota.index x)
      (members Engine.iota.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.1.aborted = false at ready
  change CancelMemberPost (quotExit out) q rest
  rw [show members Engine.iota.index = Engine.iota.member from member_eq% Engine.iota.index] at run
  unfold Engine.iota.member at run
  cancel_decl_read
  dsimp only at run
  cases kind : d.kind <;> rw [kind] at run
  case Recursor params indices motives minors rules k ind =>
    exact iota_recursor_cancel own x d params indices motives minors rules k ind calls ih _ _ _ run legal ready
  all_goals family_stop

open Lean Meta Elab Term in
private def spinePart (fn phase : Name) : MetaM Expr := do
  let some e := (← getConstInfo fn).value? | throwError "missing spine body"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let yes := (``dite, 1)
  let left := (``Sum.casesOn, 1)
  let arg := [step, step, start]
  let body := [step, step, step, start, left]
  if phase == `arg then return ← cancelContinuation e arg
  if phase == `check then return ← cancelContinuation e (arg ++ [yes, step, start, left])
  if phase == `body then return ← cancelContinuation e body
  if phase == `push then return ← cancelContinuation e (body ++ [step, step, step, step, start])
  if phase == `finish then return ← cancelContinuation e (body ++ [step, step, step, step, step, start, left])
  throwError "unknown spine phase"

open Lean Meta Elab Term in
local elab "first_spine " phase:ident : term =>
  spinePart ``Engine.infer_compound_loop1_loop1.member phase.getId
open Lean Meta Elab Term in
local elab "second_spine " phase:ident : term =>
  spinePart ``Engine.infer_compound_loop1_loop2.member phase.getId

private noncomputable def first_arg := first_spine arg
private noncomputable def first_check := first_spine check
private noncomputable def first_body := first_spine body
private noncomputable def first_push := first_spine push
private noncomputable def first_finish := first_spine finish
private noncomputable def second_arg := second_spine arg
private noncomputable def second_check := second_spine check
private noncomputable def second_body := second_spine body
private noncomputable def second_push := second_spine push
private noncomputable def second_finish := second_spine finish

private abbrev SpineArg := nbe.Engine × Usize × nbe.EnvId × Usize × U32 × U32
private abbrev SpineBuffer := nbe.Engine × nbe.EnvId × Std.Array nbe.V 16#usize × Usize
private abbrev SpineError := core.result.Result nbe.V nbe.Fail × nbe.Engine
private def spineErrorExit (r : SpineError) := cancelExit (resultFailed r.1) r.2
private def spinePushExit (s : SpineBuffer ⊕ SpineError) :=
  s.elim (fun p => cancelExit false p.1) spineErrorExit
private def spineValueExit (s : (nbe.Engine × nbe.V) ⊕ SpineError) :=
  s.elim (fun p => cancelExit false p.1) spineErrorExit

-- The packed-spine iterators carry many read-only arguments. Recover them from the run.
open Lean Meta Elab Term in
local elab "spine_frame% " h:ident : term => do
  let run ← elabTerm h none
  let some (_, lhs, rhs) := (← inferType run).eq? | throwError "expected iterator equation"
  let lhs := lhs.consumeMData.headBeta
  let args := lhs.getAppArgs
  let en := args[1]!
  let fields ← #[`native, `wanted, `aborted, `probe].mapM fun field => mkProjection en field
  let frame := mkAppN (mkConst (Rec.recThmName lhs.getAppFn.constName!)) (fields ++ args ++ #[rhs.appArg!])
  let initial ← fields.mapM fun e => mkEqRefl e
  let input ← mkAppM ``And.intro #[initial[2]!, initial[3]!]
  let input ← mkAppM ``And.intro #[initial[1]!, input]
  let input ← mkAppM ``And.intro #[initial[0]!, input]
  return mkApp2 frame input run

set_option hygiene false in
local macro "spine_push_cancel " fn:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold $fn at run
  by_cases zero : bound = 0#u16
  · obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans run)
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  replace run := (evalWith_dite_neg zero).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨mask, start, read, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ read (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨bit, _, run⟩ := bind_lift_ok run
  obtain ⟨s, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (spineValueExit s) start mid := by
    have run := step
    step_require ((bit != 0#u64) = true)
    obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  rcases s with ⟨en, v⟩ | _
  case inr =>
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) ⟨[], rfl⟩ ?_
  obtain ⟨⟨next, _, _⟩, flush, ret⟩ := bind_eq_ok ret
  iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  refine .noReads (fun _ => ?_) rfl
  change next.aborted = false
  split at flush
  · obtain ⟨_, _, flush⟩ := bind_eq_ok flush
    obtain ⟨⟨_, _⟩, loop, flush⟩ := bind_eq_ok flush
    cases Result.ok_injective flush
    exact (spine_frame% loop).1.2.2.1.trans (post.1 rfl)
  cases Result.ok_injective flush
  exact post.1 rfl))

private theorem first_push_cancel (own : Option InputId) (x : In Engine.infer_compound_loop1_loop1.index)
    (arg : SpineArg) (bp : scope_backend.PackedNode) (bound : U16) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → arg.1.aborted = false →
        CancelMemberPost (spinePushExit out) q rest) (first_push x arg bp bound) := by
  spine_push_cancel first_push

private theorem second_push_cancel (own : Option InputId) (x : In Engine.infer_compound_loop1_loop2.index)
    (arg : SpineArg) (bp : scope_backend.PackedNode) (bound : U16) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → arg.1.aborted = false →
        CancelMemberPost (spinePushExit out) q rest) (second_push x arg bp bound) := by
  spine_push_cancel second_push

private abbrev SpineDone := nbe.Engine × nbe.Ty × Usize
private def spineStepExit {α : Type} (engine : α → nbe.Engine) (s : SpineError ⊕ α ⊕ SpineDone) :=
  s.elim spineErrorExit (fun t => t.elim (fun p => cancelExit false (engine p)) (fun p => cancelExit false p.1))

set_option hygiene false in
local macro "spine_finish_cancel " fn:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready
  unfold $fn at run
  obtain ⟨choice, test, run⟩ := bind_lift_ok run
  cases choice
  case inr =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    split at test
    case isFalse => cases Result.ok_injective test
    iterate 2 obtain ⟨_, _, test⟩ := bind_eq_ok test
    split at test
    case isFalse => cases Result.ok_injective test
    obtain ⟨⟨_, _⟩, _, test⟩ := bind_eq_ok test
    cases Result.ok_injective test
    exact .noReads (fun _ => ready) stop.symm
  cancel_reject (buf.2.2.2 = 0#usize)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready))

private theorem first_finish_cancel (own : Option InputId) (x : In Engine.infer_compound_loop1_loop1.index)
    (arg : SpineArg) (bp : scope_backend.PackedNode) (buf : SpineBuffer) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → buf.1.aborted = false →
        CancelMemberPost (spineStepExit (fun p => p.1) out) q rest) (first_finish x arg bp buf) := by
  spine_finish_cancel first_finish

private theorem second_finish_cancel (own : Option InputId) (x : In Engine.infer_compound_loop1_loop2.index)
    (arg : SpineArg) (bp : scope_backend.PackedNode) (buf : SpineBuffer) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → buf.1.aborted = false →
        CancelMemberPost (spineStepExit (fun p => p.1) out) q rest) (second_finish x arg bp buf) := by
  spine_finish_cancel second_finish

set_option hygiene false in
local macro "spine_body_cancel " fn:ident push:ident finish:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold $fn at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_quiet_read bp
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨bound, _, run⟩ := bind_lift_ok run
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post := $push own x arg bp bound calls ih _ _ _ step legal ready
  obtain ⟨s, _, branch, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  have same : s = out := by cases s <;> exact Result.ok_injective ret
  subst out
  rcases route with buf | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ branch)
    ($finish own x arg bp buf calls ih _ _ _ branch (allReplies_suffix (cut ▸ legal)) (post.1 rfl))))

private theorem first_body_cancel (own : Option InputId) (x : In Engine.infer_compound_loop1_loop1.index)
    (arg : SpineArg) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → arg.1.aborted = false →
        CancelMemberPost (spineStepExit (fun p => p.1) out) q rest) (first_body x arg) := by
  spine_body_cancel first_body first_push_cancel first_finish_cancel

private theorem second_body_cancel (own : Option InputId) (x : In Engine.infer_compound_loop1_loop2.index)
    (arg : SpineArg) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → arg.1.aborted = false →
        CancelMemberPost (spineStepExit (fun p => p.1) out) q rest) (second_body x arg) := by
  spine_body_cancel second_body second_push_cancel second_finish_cancel

private abbrev SpineDomain := nbe.Engine × nbe.EnvId × Usize × nbe.V
private def spineCheckExit (s : SpineError ⊕ SpineError ⊕ SpineArg) :=
  s.elim spineErrorExit (fun t => t.elim spineErrorExit (fun p => cancelExit false p.1))

set_option hygiene false in
local macro "spine_check_cancel " fn:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold $fn at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_quiet_read eager
  obtain ⟨⟨r, first⟩, mid, step, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ step).2 legal ready
  cases r
  case Err =>
    obtain ⟨_, liftRun, run⟩ := bind_lift_ok run
    cases Result.ok_injective liftRun
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := consumed _ _ _ _ _ step
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨pair, _, compare, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨r, next⟩, _, call, compare⟩ := bind_call_ok compare
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok compare
  cases Result.ok_injective ret
  have post := (ih _ _ _ _ _ call).2 legal (post.1 rfl)
  cases r
  case Err =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  rename_i yes _
  obtain ⟨_, cut⟩ := consumed _ _ _ _ _ call
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ run) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : next.aborted = false := post.1 rfl
  cancel_reject (yes = true)
  obtain ⟨⟨en, _⟩, restore, run⟩ := bind_lift_ok run
  have fixed : en.aborted = false := by
    split at restore
    case h_1 =>
      cases Result.ok_injective restore
      exact ready
    iterate 2 obtain ⟨_, _, restore⟩ := bind_eq_ok restore
    obtain ⟨⟨_, _⟩, loop, restore⟩ := bind_eq_ok restore
    cases Result.ok_injective restore
    exact (spine_frame% loop).1.2.2.1.trans ready
  obtain ⟨⟨r, _⟩, _, tail, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ tail).2 legal fixed
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact post
  obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  obtain ⟨_, cut⟩ := consumed _ _ _ _ _ tail
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) ⟨[], rfl⟩
    (.noReads (fun h => by cases h) rfl)))

private theorem first_check_cancel (own : Option InputId) (x : In Engine.infer_compound_loop1_loop1.index)
    (idx : Usize) (a : U32) (dom : SpineDomain) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → dom.1.aborted = false →
        CancelMemberPost (spineCheckExit out) q rest) (first_check x idx a dom) := by
  spine_check_cancel first_check

private theorem second_check_cancel (own : Option InputId) (x : In Engine.infer_compound_loop1_loop2.index)
    (idx : Usize) (a : U32) (dom : SpineDomain) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → dom.1.aborted = false →
        CancelMemberPost (spineCheckExit out) q rest) (second_check x idx a dom) := by
  spine_check_cancel second_check

private def spineDomainExit (s : SpineDomain ⊕ SpineError) :=
  s.elim (fun p => cancelExit false p.1) spineErrorExit
private def spineArgExit (s : SpineArg ⊕ SpineError) :=
  s.elim (fun p => cancelExit false p.1) spineErrorExit

set_option hygiene false in
local macro "spine_domain_call" : tactic => `(tactic| (
  obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready))

set_option hygiene false in
local macro "spine_arg_cancel " fn:ident checkArg:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold $fn at run
  step_require (x.2.1 = true)
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (spineDomainExit route) q mid := by
    have run := step
    by_cases empty : x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#usize
    · replace run := (evalWith_dite_pos empty).symm.trans run
      first
      | spine_domain_call
      | by_cases missing : core.option.Option.is_none x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = true
        · replace run := (evalWith_dite_pos missing).symm.trans run
          spine_domain_call
        replace run := (evalWith_dite_neg missing).symm.trans run
        spine_domain_call
    replace run := (evalWith_dite_neg empty).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, _, _, _⟩, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨s, _, branch, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  have checked : CancelMemberPost (spineCheckExit s) q rest := by
    rcases route with dom | _
    case inr =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
      cases Result.ok_injective ret
      exact post
    obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
    exact cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ branch)
      ($checkArg own x idx a dom calls ih _ _ _ branch (allReplies_suffix (cut ▸ legal)) (post.1 rfl))
  obtain ⟨_, mapRun, ret⟩ := bind_eq_ok ret
  rcases s with _ | _ | _ <;> cases Result.ok_injective mapRun <;> cases Result.ok_injective ret <;> exact checked))

private theorem first_arg_cancel (own : Option InputId) (x : In Engine.infer_compound_loop1_loop1.index)
    (idx : Usize) (a : U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (spineArgExit out) q rest) (first_arg x idx a) := by
  spine_arg_cancel first_arg first_check_cancel

private theorem second_arg_cancel (own : Option InputId) (x : In Engine.infer_compound_loop1_loop2.index)
    (idx : Usize) (a : U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → x.1.aborted = false →
        CancelMemberPost (spineArgExit out) q rest) (second_arg x idx a) := by
  spine_arg_cancel second_arg second_check_cancel

private def spineDoneExit (s : SpineError ⊕ SpineDone) :=
  s.elim spineErrorExit (fun p => cancelExit false p.1)

set_option hygiene false in
local macro "spine_loop_cancel " fn:ident argStep:ident bodyStep:ident : tactic => `(tactic| (
  unfold $fn at run
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  obtain ⟨a, _, run⟩ := bind_lift_ok run
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post := $argStep own x idx a calls ih _ _ _ step legal ready
  obtain ⟨s, _, branch, resume⟩ := MBody.evalWith_bind_ok run
  rcases route with arg | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases Result.ok_injective ret
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok resume
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have bodyPost := $bodyStep own x arg calls ih _ _ _ branch legal (post.1 rfl)
  obtain ⟨_, after⟩ := member_prefix consumed _ _ branch
  obtain ⟨_, last⟩ := member_prefix consumed _ _ resume
  refine cancel_compose_after_false cut (post.false_of_success cut rfl)
    ⟨_, by rw [after, last, List.append_assoc]⟩ ?_
  rcases s with _ | next | _
  case inr.inl =>
    have tail := ih _ _ _ _ _ (MBody.evalWith_call_ok resume)
    exact cancel_compose_after_false after (bodyPost.false_of_success after rfl) tail.1
      (tail.2 (allReplies_suffix (after ▸ legal)) (bodyPost.1 rfl))
  all_goals
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok resume
    cases Result.ok_injective ret
    exact bodyPost))

private theorem l014_cancel_first_spine_step (own : Option InputId) (x : In Engine.infer_compound_loop1_loop1.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound_loop1_loop1.index x)
      (members Engine.infer_compound_loop1_loop1.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.1.aborted = false at ready
  change CancelMemberPost (spineDoneExit out) q rest
  rw [show members Engine.infer_compound_loop1_loop1.index = Engine.infer_compound_loop1_loop1.member from
    member_eq% Engine.infer_compound_loop1_loop1.index] at run
  spine_loop_cancel Engine.infer_compound_loop1_loop1.member first_arg_cancel first_body_cancel

private theorem l014_cancel_second_spine_step (own : Option InputId) (x : In Engine.infer_compound_loop1_loop2.index) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound_loop1_loop2.index x)
      (members Engine.infer_compound_loop1_loop2.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.1.aborted = false at ready
  change CancelMemberPost (spineDoneExit out) q rest
  rw [show members Engine.infer_compound_loop1_loop2.index = Engine.infer_compound_loop1_loop2.member from
    member_eq% Engine.infer_compound_loop1_loop2.index] at run
  spine_loop_cancel Engine.infer_compound_loop1_loop2.member second_arg_cancel second_body_cancel

open Lean Meta Elab Term in
local elab "infer_pi_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.infer_compound_loop1.member).value? | throwError "missing infer loop"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let yes := (``dite, 1)
  let left := (``Sum.casesOn, 1)
  let pi := [yes, step, start, (``core.result.Result.casesOn, 1), (``Option.casesOn, 0), start]
  let term := pi ++ [(``nbe.Pi.casesOn, 2)]
  match phase.getId with
  | `pi => cancelContinuation e pi
  | `term => cancelContinuation e term
  | `closure => cancelContinuation e (pi ++ [(``nbe.Pi.casesOn, 1)])
  | `value => cancelContinuation e (pi ++ [(``nbe.Pi.casesOn, 0)])
  | `single => cancelContinuation e (term ++ [step, yes, step, step, start, left])
  | _ => throwError "unknown pi phase"

private noncomputable def inferPi_pi := infer_pi_part pi
private noncomputable def inferPi_term := infer_pi_part term
private noncomputable def inferPi_closure := infer_pi_part closure
private noncomputable def inferPi_value := infer_pi_part value
private noncomputable def inferPi_single := infer_pi_part single

private abbrev InferPiInput := In Engine.infer_compound_loop1.index
private def inferPiExit (s : SpineDone ⊕ SpineError) :=
  s.elim (fun p => cancelExit false p.1) spineErrorExit
private def inferArgumentExit {α : Type} (s : (nbe.Engine × α) ⊕ SpineError) :=
  s.elim (fun p => cancelExit false p.1) spineErrorExit

private theorem infer_single_cancel (own : Option InputId) (x : InferPiInput)
    (env₁ : nbe.EnvId) (b : U32) (arg : nbe.Engine × U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → arg.1.aborted = false →
        CancelMemberPost (spineErrorExit out) q rest) (inferPi_single x env₁ b arg) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold inferPi_single at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  cancel_quiet_read bp
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨bound, _, run⟩ := bind_lift_ok run
  by_cases zero : bound = 0#u16
  · replace run := (evalWith_dite_pos zero).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    exact (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
  replace run := (evalWith_dite_neg zero).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨mask, start, read, run⟩ := bind_body_ok run
  refine quiet_read_then_member ?_ read (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨bit, _, run⟩ := bind_lift_ok run
  obtain ⟨s, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (spineValueExit s) start mid := by
    have run := step
    step_require ((bit != 0#u64) = true)
    spine_domain_call
  rcases s with pair | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  have tail := ih _ _ _ _ _ (MBody.evalWith_call_ok run)
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) tail.1
    (tail.2 (allReplies_suffix (cut ▸ legal)) (post.1 rfl))

set_option hygiene false in
local macro "infer_pi_argument" : tactic => `(tactic| (
  have run := step
  step_require (x.2.1 = true)
  checked_child
  spine_domain_call))

set_option hygiene false in
local macro "infer_pi_packed " fn:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold $fn at run
  try obtain ⟨_, _, run⟩ := bind_lift_ok run
  by_cases single : x.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#usize
  case neg =>
    replace run := (evalWith_dite_neg single).symm.trans run
    obtain ⟨r, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases r <;> cases Result.ok_injective ret <;> exact (ih _ _ _ _ _ call).2 legal ready
  replace run := (evalWith_dite_pos single).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨s, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (inferArgumentExit s) q mid := by infer_pi_argument
  obtain ⟨⟨r, last⟩, _, branch, resume⟩ := MBody.evalWith_bind_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok resume
  cases Result.ok_injective ret
  rcases s with pair | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  exact cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ branch)
    (infer_single_cancel own x env₁ b pair calls ih _ _ _ branch (allReplies_suffix (cut ▸ legal)) (post.1 rfl))))

private theorem infer_pi_term_cancel (own : Option InputId) (x : InferPiInput)
    (en : nbe.Engine) (env₁ : nbe.EnvId) (d b : U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (inferPiExit out) q rest)
      (inferPi_term x (.Ok (some (.Term env₁ d b)), en) env₁ d b) := by
  infer_pi_packed inferPi_term

private theorem infer_pi_closure_cancel (own : Option InputId) (x : InferPiInput)
    (en : nbe.Engine) (v : nbe.V) (env₁ : nbe.EnvId) (b : U32) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (inferPiExit out) q rest)
      (inferPi_closure x (.Ok (some (.Closure v env₁ b)), en) v env₁ b) := by
  infer_pi_packed inferPi_closure

private theorem infer_pi_value_cancel (own : Option InputId) (x : InferPiInput)
    (en : nbe.Engine) (v : nbe.V) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (inferPiExit out) q rest) (inferPi_value x (.Ok (some (.Value v)), en) v) := by
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold inferPi_value at run
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨s, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (inferArgumentExit s) q mid := by infer_pi_argument
  obtain ⟨result, _, branch, resume⟩ := MBody.evalWith_bind_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok resume
  suffices CancelMemberPost (spineDoneExit result) q rest by
    cases result <;> cases Result.ok_injective ret <;> exact this
  rcases s with pair | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ branch) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : pair.1.aborted = false := post.1 rfl
  obtain ⟨⟨unused, next⟩, start, read, run⟩ := bind_body_ok branch
  have same := unused_binder_frame read
  subst next
  refine quiet_read_then_member ?_ read (member_prefix consumed _ _ run) ?_
  · reads_within
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨s, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (spineValueExit s) start mid := by
    have run := step
    cancel_reject (unused = true)
    spine_domain_call
  obtain ⟨answer, _, branch, resume⟩ := MBody.evalWith_bind_ok run
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok resume
  have same : answer = result := by cases answer <;> exact Result.ok_injective ret
  subst result
  rcases s with _ | _
  case inr =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  refine cancel_compose_after_false cut (post.false_of_success cut rfl) (member_prefix consumed _ _ branch) ?_
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := post.1 rfl
  have run := branch
  spine_domain_call

private theorem infer_pi_cancel (own : Option InputId) (x : InferPiInput) (en : nbe.Engine) (pi : nbe.Pi) :
    MBodySpec (L014CancelSpec own)
      (fun q out rest => AllReplies (LegalReply pureClosures own) q → en.aborted = false →
        CancelMemberPost (inferPiExit out) q rest) (inferPi_pi x (.Ok (some pi), en) pi) := by
  cases pi
  case Term env₁ d b => exact infer_pi_term_cancel own x en env₁ d b
  case Closure v env₁ b => exact infer_pi_closure_cancel own x en v env₁ b
  case Value v => exact infer_pi_value_cancel own x en v

private def inferLoopExit (s : SpineError ⊕ SpineError) := s.elim spineErrorExit spineErrorExit
private def inferLoopRoute (s : SpineError ⊕ InferPiInput) :=
  s.elim spineErrorExit (fun p => cancelExit false p.1)

private theorem l014_cancel_infer_pi_step (own : Option InputId) (x : InferPiInput) :
    MBodySpec (L014CancelSpec own) (L014CancelSpec own Engine.infer_compound_loop1.index x)
      (members Engine.infer_compound_loop1.index x) := by
  intro calls ih q out rest run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  change x.1.aborted = false at ready
  change CancelMemberPost (inferLoopExit out) q rest
  rw [show members Engine.infer_compound_loop1.index = Engine.infer_compound_loop1.member from
    member_eq% Engine.infer_compound_loop1.index] at run
  unfold Engine.infer_compound_loop1.member at run
  by_cases more : x.2.2.2.2.2.2.2.2.2.2.2.2.2.1 > 0#usize
  case neg =>
    replace run := (evalWith_dite_neg more).symm.trans run
    obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact (ih _ _ _ _ _ call).2 legal ready
  replace run := (evalWith_dite_pos more).symm.trans run
  obtain ⟨⟨r, first⟩, mid, call, run⟩ := bind_call_ok run
  have front := (ih _ _ _ _ _ call).2 legal ready
  obtain ⟨route, stop, branch, resume⟩ := MBody.evalWith_bind_ok run
  have post : CancelMemberPost (inferLoopRoute route) q stop := by
    rcases r with opt | err
    case Err =>
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
      cases Result.ok_injective ret
      exact front
    obtain ⟨_, cut⟩ := consumed _ _ _ _ _ call
    refine cancel_compose_after_false cut (front.false_of_success cut rfl) (member_prefix consumed _ _ branch) ?_
    rcases opt with _ | pi
    case none =>
      obtain ⟨_, _, branch⟩ := bind_lift_ok branch
      obtain ⟨⟨_, _⟩, _, read, branch⟩ := bind_body_ok branch
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact .quiet (by reads_within) read (fun h => by cases h)
    obtain ⟨s, _, step, branch⟩ := MBody.evalWith_bind_ok branch
    have post := infer_pi_cancel own x first pi calls ih _ _ _ step (allReplies_suffix (cut ▸ legal)) (front.1 rfl)
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    obtain ⟨_, mapRun, ret⟩ := bind_eq_ok ret
    cases s <;> cases Result.ok_injective mapRun <;> cases Result.ok_injective ret <;> exact post
  cases route
  case inl =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok resume
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := consumed _ _ _ _ _ call
  obtain ⟨_, after⟩ := member_prefix consumed _ _ branch
  have tail := ih _ _ _ _ _ (MBody.evalWith_call_ok resume)
  have before : ∃ used, q = used ++ stop := ⟨_, by rw [cut, after, List.append_assoc]⟩
  obtain ⟨_, before⟩ := before
  exact cancel_compose_after_false before (post.false_of_success before rfl) tail.1
    (tail.2 (allReplies_suffix (before ▸ legal)) (post.1 rfl))

-- Assemble the member proofs using the same balanced Fin eliminator as the exit table.
open Lean Meta Elab Tactic in
local elab "cancel_dispatch " own:ident " with " entries:(ident " => " ident),+ : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let arg ← getFVarId own
    let mut arms : NameMap Expr := {}
    for entry in entries.getElems do
      let owner ← l014MemberOwner ⟨entry.raw[0]⟩
      let lemmaName ← resolveGlobalConstNoOverload entry.raw[2]
      arms := arms.insert owner (mkApp (mkConst lemmaName) (mkFVar arg))
    let target ← goal.getType
    let motive := mkLambda `i .default target.bindingDomain! target.bindingBody!
    let table ← buildMemberTable motive fun owner => do
      let some arm := arms.find? owner | throwError "missing cancellation proof for {owner}"
      return arm
    goal.assign table
    replaceMainGoal []

private theorem l014_cancel_member_steps (own : Option InputId) :
    ∀ (i : _) (x : In i), MBodySpec (L014CancelSpec own) (L014CancelSpec own i x) (members i x) := by
  cancel_dispatch own with
    Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once => l014_cancel_step_closure_step,
    Engine.step => l014_cancel_reduction_step,
    reduction.Engine.scoped_whnf => l014_cancel_scoped_whnf_step,
    reduction.Engine.scoped_eval => l014_cancel_scoped_eval_step,
    Engine.whnf => l014_cancel_whnf_step,
    Engine.observe_whnf => l014_cancel_observe_whnf_step,
    Engine.whnf_walk_inner_loop0 => l014_cancel_whnf_walk_loop_step,
    Engine.check_argument => l014_cancel_check_argument_step,
    Engine.infer_compound_loop0 => l014_cancel_infer_loop_step,
    Engine.infer_compound_loop1_loop1 => l014_cancel_first_spine_step,
    Engine.infer_compound_loop1_loop2 => l014_cancel_second_spine_step,
    Engine.infer => l014_cancel_infer_step,
    Engine.sort_level => l014_cancel_sort_step,
    Engine.source_sort_level => l014_cancel_source_sort_level_step,
    Engine.value_sort_level => l014_cancel_value_sort_level_step,
    Engine.signature => l014_cancel_signature_step,
    Engine.ty_value => l014_cancel_ty_value_step,
    Engine.lam_domain => l014_cancel_lam_domain_step,
    Engine.probe_spines_loop => l014_cancel_probe_spines_loop_step,
    Engine.probe_spines => l014_cancel_probe_spines_step,
    Engine.conv_inner => l014_cancel_conv_inner_step,
    Engine.conv => l014_cancel_conv_step,
    Engine.conv_lambdas => l014_cancel_conv_lambdas_step,
    Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut => l014_cancel_conv_lambdas_writeback_step,
    Engine.conv_pis => l014_cancel_conv_pis_step,
    Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut => l014_cancel_conv_pis_writeback_step,
    Engine.apply_many => l014_cancel_apply_many_step,
    Engine.eval => l014_cancel_eval_step,
    Engine.eval_compound => l014_cancel_eval_compound_step,
    Engine.major_premise => l014_cancel_major_premise_step,
    Engine.structure_eta_loop => l014_cancel_structure_eta_loop_step,
    Engine.apply_spine => l014_cancel_apply_spine_step,
    Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once => l014_cancel_infer_compound_check_closure_step,
    Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once => l014_cancel_fields_are_proofs_closure_step,
    Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once => l014_cancel_checked_type_sort_domain_closure_step,
    Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once => l014_cancel_infer_compound_domain_closure_step,
    Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once => l014_cancel_infer_compound_sort_closure_step,
    Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once => l014_cancel_telescope_signature_closure_step,
    Engine.eval_under_args_mut => l014_cancel_eval_under_args_mut_step,
    Engine.checked_type => l014_cancel_checked_type_step,
    Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once => l014_cancel_congruent_closure_step,
    Engine.eval_memo => l014_cancel_eval_memo_step,
    Engine.eval_memo_keyed => l014_cancel_eval_memo_keyed_step,
    Engine.congruent_body => l014_cancel_congruent_body_step,
    Engine.congruent => l014_cancel_congruent_step,
    Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once => l014_cancel_checked_closure_step,
    Engine.eval_leaf => l014_cancel_eval_leaf_step,
    Engine.local => l014_cancel_local_step,
    Engine.make_local => l014_cancel_make_local_step,
    Engine.congruent_step => l014_cancel_congruent_member_step,
    Engine.congruent_step_loop => l014_cancel_congruent_step_loop_step,
    Engine.string_list_loop => l014_cancel_string_list_loop_step,
    Engine.string_list => l014_cancel_string_list_step,
    Engine.string_constructor => l014_cancel_string_constructor_step,
    Engine.eval_app_loop3_loop0 => l014_cancel_eval_app_loop3_loop0_step,
    Engine.eval_app_loop3_loop1 => l014_cancel_eval_app_loop3_loop1_step,
    Engine.eval_app_loop3_loop2 => l014_cancel_eval_app_loop3_loop2_step,
    Engine.eval_app => l014_cancel_eval_app_step,
    Engine.try_project => l014_cancel_try_project_step,
    Engine.project => l014_cancel_project_step,
    Engine.step_proj => l014_cancel_step_proj_step,
    Engine.infer_for_conv => l014_cancel_infer_for_conv_step,
    Engine.infer_compound => l014_cancel_infer_compound_step,
    Engine.projection_type => l014_cancel_projection_type_step,
    Engine.const_type => l014_cancel_const_type_step,
    Engine.value_type => l014_cancel_value_type_step,
    Engine.spine_type => l014_cancel_spine_type_step,
    Engine.spine_type_loop => l014_cancel_spine_type_loop_step,
    Engine.is_prop_type => l014_cancel_is_prop_type_step,
    Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once => l014_cancel_is_prop_closure_step,
    Engine.projection_type_loop0 => l014_cancel_projection_type_loop0_step,
    Engine.projection_type_loop0_loop0 => l014_cancel_projection_type_loop0_loop0_step,
    Engine.apply_many_loop0 => l014_cancel_apply_many_loop0_step,
    Engine.conv_inner_loop0 => l014_cancel_conv_loop0_step,
    Engine.definition => l014_cancel_definition_step,
    Engine.pi_apply => l014_cancel_pi_apply_step,
    Engine.eval_lam_args_loop0 => l014_cancel_eval_lam_args_loop0_step,
    Engine.nat_from_whnf_loop0 => l014_cancel_nat_from_whnf_loop_step,
    Engine.constructor_of_family_loop => l014_cancel_constructor_of_family_loop_step,
    Engine.same_family_instance_loop => l014_cancel_same_family_instance_loop_step,
    Engine.same_family_instance => l014_cancel_same_family_instance_step,
    Engine.constructor_of_family => l014_cancel_constructor_of_family_step,
    Engine.declared_signature => l014_cancel_declared_signature_step,
    Engine.conv_spines_loop => l014_cancel_conv_spines_loop_step,
    Engine.conv_spines => l014_cancel_conv_spines_step,
    Engine.static_proof => l014_cancel_static_proof_step,
    Engine.proof_irrelevant => l014_cancel_proof_irrelevant_step,
    Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop => l014_cancel_conv_structure_eta_loop_step,
    Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut => l014_cancel_conv_structure_eta_writeback_step,
    Engine.conv_structure_fields_loop => l014_cancel_conv_structure_fields_loop_step,
    Engine.conv_structure_fields => l014_cancel_conv_structure_fields_step,
    Engine.conv_unit => l014_cancel_conv_unit_step,
    Engine.conv_structure_eta => l014_cancel_conv_structure_eta_step,
    Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once => l014_cancel_conv_eta_closure_step,
    Engine.conv_eta => l014_cancel_conv_eta_step,
    Engine.major_premise_loop => l014_cancel_major_premise_loop_step,
    Engine.fields_are_proofs => l014_cancel_fields_are_proofs_step,
    Engine.proof_only_structure_loop => l014_cancel_proof_only_structure_loop_step,
    Engine.proof_only_structure => l014_cancel_proof_only_structure_step,
    Engine.telescope_signature => l014_cancel_telescope_signature_step,
    Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once => l014_cancel_type_level_closure_step,
    Engine.k_constructor => l014_cancel_k_constructor_step,
    Engine.conv_delta => l014_cancel_conv_delta_step,
    Engine.conv_step => l014_cancel_conv_member_step,
    Engine.conv_cold => l014_cancel_conv_cold_step,
    Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop => l014_cancel_lambda_loop_step,
    Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop => l014_cancel_pi_loop_step,
    Engine.eval_app_loop3 => l014_cancel_eval_app_loop3_step,
    Engine.eval_under_args => l014_cancel_eval_under_args_step,
    Engine.conv_types => l014_cancel_conv_types_step,
    Engine.eval_let_loop => l014_cancel_eval_let_loop_step,
    Engine.eval_let => l014_cancel_eval_let_step,
    Engine.eval_lam_args => l014_cancel_eval_lam_args_step,
    Engine.structure_eta => l014_cancel_structure_eta_step,
    Engine.quot => l014_cancel_quot_step,
    Engine.increment_operand_loop => l014_cancel_increment_loop_step,
    Engine.increment_operand => l014_cancel_increment_operand_step,
    Engine.unfold => l014_cancel_unfold_step,
    Engine.native_arithmetic => l014_cancel_native_arithmetic_step,
    Engine.iota => l014_cancel_iota_step,
    Engine.native_operands => l014_cancel_native_operands_step,
    Engine.as_nat => l014_cancel_as_nat_step,
    Engine.pi_domain => l014_cancel_pi_domain_step,
    Engine.nat_from_whnf => l014_cancel_nat_from_whnf_step,
    Engine.ty_pi => l014_cancel_ty_pi_step,
    Engine.type_level => l014_cancel_type_level_step,
    reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once => l014_cancel_scoped_eval_closure_step,
    Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once => l014_cancel_eval_memo_keyed_closure_step,
    Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once => l014_cancel_eval_memo_keyed_closure_1_step,
    Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once => l014_cancel_eval_memo_closure_step,
    Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once => l014_cancel_eval_memo_closure_1_step,
    Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once => l014_cancel_value_type_closure_step,
    Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once => l014_cancel_infer_closure_step,
    Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once => l014_cancel_infer_closure_1_step,
    Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once => l014_cancel_infer_closure_2_step,
    Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once => l014_cancel_conv_closure_step,
    Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once => l014_cancel_type_level_body_step,
    Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once => l014_cancel_is_prop_type_body_step,
    Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once => l014_cancel_checked_type_body_step,
    Engine.whnf_walk_inner => l014_cancel_whnf_walk_inner_step,
    Engine.whnf_walk => l014_cancel_whnf_walk_step,
    Engine.eval_app_loop0 => l014_cancel_eval_app_loop0_step,
    Engine.eval_app_loop1 => l014_cancel_eval_app_loop1_step,
    Engine.eval_app_loop2 => l014_cancel_eval_app_loop2_step,
    Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once => l014_cancel_checked_type_sort_body_step,
    Engine.head_type => l014_cancel_head_type_step,
    Engine.unfold_body => l014_cancel_unfold_body_step,
    Engine.checked_head_type => l014_cancel_checked_head_type_step,
    Engine.under01Boolcongruent_stepclosure => l014_cancel_under_step,
    Engine.instantiate => l014_cancel_instantiate_step,
    Engine.apply => l014_cancel_apply_step,
    Engine.infer_compound_loop1 => l014_cancel_infer_pi_step

private theorem l014_cancel_run {own : Option InputId} (i : _) (x : In i)
    {q rest : Cursor pureSignature} {out : Out i}
    (legal : AllReplies (LegalReply pureClosures own) q) (ready : cancelInputAborted i x = false)
    (run : (Body.mutual members i x).eval (Body.mutual members i x).entry q = .ok (out, rest)) :
    CancelMemberPost (cancelMemberExit i out) q rest :=
  (Body.mutual_spec (spec := L014CancelSpec own) members (l014_cancel_member_steps own)
    i x q out rest run).2 legal ready

private theorem infer_cancel_post {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {check₁ : Bool} {env₁ : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail} (ready : en.aborted = false)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en check₁ env₁ e).entry q = .ok ((res, en'), rest)) :
    CancelMemberPost (cancelExit (resultFailed res) en') q rest := by
  rw [Twin.Body.Kernel.nbe.Engine.infer.eq_body] at run
  exact l014_cancel_run Engine.infer.index (en, check₁, env₁, e) legal ready run

private theorem sort_cancel_post {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result U32 nbe.Fail} (ready : en.aborted = false)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.sort_level en v).eval
      (Twin.Body.Kernel.nbe.Engine.sort_level en v).entry q = .ok ((res, en'), rest)) :
    CancelMemberPost (cancelExit (resultFailed res) en') q rest := by
  rw [Twin.Body.Kernel.nbe.Engine.sort_level.eq_body] at run
  exact l014_cancel_run Engine.sort_level.index (en, v) legal ready run

private theorem export_level_abort {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {l out : U32}
    (run : (Engine.export_level en l).eval
      (Engine.export_level en l).entry q = .ok ((out, en'), rest)) :
    en'.aborted = en.aborted := by
  rw [Engine.export_level.eq_body] at run
  let spec (_ : Unit) (p : nbe.Engine × U32) (_ : Cursor pureSignature)
      (res : U32 × nbe.Engine) (_ : Cursor pureSignature) := res.2.aborted = p.1.aborted
  apply Body.mutual_spec (spec := spec) _ ?_ () (en, l) q (out, en') rest run
  intro _ ⟨en, l⟩ calls ih start value finish run
  dsimp only at run ⊢
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨u, _, _, run⟩ := bind_body_ok run
  cases u <;> dsimp only at run
  all_goals
    try
      obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
      have firstEq := ih _ _ _ _ _ call
      try
        obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
        have secondEq := ih _ _ _ _ _ call
    obtain ⟨⟨_, _⟩, _, _, done⟩ := bind_body_ok run
    cases Result.ok_injective (MBody.evalWith_lift_ok done).1
    first | rfl | exact firstEq | exact Eq.trans secondEq firstEq

/-- A successful sort check consumes only false polls. A failed evaluator
verdict returns an error regardless of the diagnostic's own reads. -/
theorem checker_infer_sort_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {e level : U32} {checked : Bool}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.infer_sort ck e checked).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e checked).entry q =
        .ok ((.Ok level, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  rw [Twin.Body.Kernel.check.Checker.infer_sort.eq_body] at run
  obtain ⟨⟨result, inferred⟩, middle, term, run⟩ := body_bind_ok run
  cases result with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok v =>
    have infer := infer_term_success_infer term
    obtain ⟨front, frontCut⟩ := body_prefix _ _ infer
    have post := infer_cancel_post ready legal infer
    have frontFalse := post.false_of_success frontCut rfl
    obtain ⟨⟨status, sorted⟩, afterSort, sort, run⟩ := body_bind_ok run
    obtain ⟨mapped, mapAt, run⟩ := body_bind_lift_ok run
    unfold core.result.Result.map_err at mapAt
    cases status with
    | Err _ =>
      obtain ⟨_, _, mapAt⟩ := bind_eq_ok mapAt
      cases Result.ok_injective mapAt
      cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | Ok lv =>
      cases Result.ok_injective mapAt
      obtain ⟨⟨idx, exported⟩, mid, exportRun, run⟩ := body_bind_ok run
      obtain ⟨finish, same⟩ := body_lift_ok run
      rw [← same] at exportRun
      cases Result.ok_injective finish
      obtain ⟨extra, extraCut, noPoll⟩ := (export_level_reads_no_poll sorted lv).eval_consumed exportRun
      rw [Twin.Body.Kernel.nbe.Engine.level_of_sort.eq_body] at sort
      obtain ⟨⟨reduced, stopped⟩, cursor, reduction, verdict⟩ := body_bind_ok sort
      rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body]
        at verdict
      cases reduced with
      | Err _ =>
        obtain ⟨_, absurd⟩ := verdict_failure_returns_error verdict
        cases absurd
      | Ok _ =>
        obtain ⟨ret, rfl⟩ := body_lift_ok verdict
        obtain ⟨_, states⟩ := Prod.mk.inj (Result.ok_injective ret)
        change stopped = sorted at states
        subst stopped
        obtain ⟨segment, segmentCut⟩ := body_prefix _ _ reduction
        have sortPost := sort_cancel_post (post.1 rfl) (allReplies_suffix (frontCut ▸ legal)) reduction
        have full : q = (front ++ (segment ++ extra)) ++ rest := by
          rw [frontCut, segmentCut, extraCut, List.append_assoc, List.append_assoc]
        rw [List.append_cancel_right (cut.symm.trans full)]
        refine ⟨?_, (export_level_abort exportRun).trans (sortPost.1 rfl)⟩
        refine allFalsePolls_append.mpr ⟨frontFalse, allFalsePolls_append.mpr
          ⟨sortPost.false_of_success segmentCut rfl, ?_⟩⟩
        apply (allFalsePolls_iff_not_hasTruePoll _).mpr
        rintro ⟨_, _, _, mem⟩
        exact noPoll _ mem rfl

theorem checker_infer_sort_success_false_polls
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {e level : U32} {checked : Bool}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.infer_sort ck e checked).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e checked).entry q =
        .ok ((.Ok level, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used :=
  (checker_infer_sort_success_control ready legal run cut).1

private theorem local_abort {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {ty i : U32} {binder : Option U32}
    (run : (Twin.Body.Kernel.check.Checker.local ck ty none binder).eval
      (Twin.Body.Kernel.check.Checker.local ck ty none binder).entry q = .ok ((i, ck'), rest)) :
    ck'.en.aborted = ck.en.aborted := by
  rw [Twin.Body.Kernel.check.Checker.local.eq_body] at run
  obtain ⟨⟨_, en⟩, push, run⟩ := body_bind_lift_ok run
  unfold nbe.Engine.push_local at push
  iterate 3 obtain ⟨_, _, push⟩ := bind_eq_ok push
  cases Result.ok_injective push
  cases binder with
  | none =>
    obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
    cases Result.ok_injective (body_lift_ok run).1
    rfl
  | some _ =>
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
    cases Result.ok_injective (body_lift_ok run).1
    rfl


private theorem local_reads_no_poll (ck : check.Checker) (ty : U32) (binder : Option U32) :
    (Twin.Body.Kernel.check.Checker.local ck ty none binder).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

/-- A local declaration without a value reads no cancellation poll and keeps the checker's abort flag. -/
theorem checker_local_success_control {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {ty i : U32} {binder : Option U32}
    (run : (Twin.Body.Kernel.check.Checker.local ck ty none binder).eval
      (Twin.Body.Kernel.check.Checker.local ck ty none binder).entry q = .ok ((i, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = ck.en.aborted := by
  obtain ⟨pre, split, noPoll⟩ := (local_reads_no_poll ck ty binder).eval_consumed run
  have same : used = pre := List.append_cancel_right (cut.symm.trans split)
  subst same
  exact ⟨(allFalsePolls_iff_not_hasTruePoll _).mpr (no_true_poll_of_no_poll noPoll), local_abort run⟩

/-- `inductive.unannotated` keeps the checker's engine. -/
theorem inductive_unannotated_en {ck : check.Checker} {ty : U32} {r : U32 × check.Checker}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.inductive.unannotated ck ty).eval
      (Twin.Body.Kernel.inductive.unannotated ck ty).entry q = .ok (r, rest)) :
    r.2.en = ck.en := by
  rw [Twin.Body.Kernel.inductive.unannotated.eq_body] at run
  obtain ⟨⟨g, gadgets⟩, _, _, run⟩ := body_bind_ok run
  obtain ⟨eOut, _, _, run⟩ := body_bind_ok run
  cases Result.ok_injective (body_lift_ok run).1
  rfl

/-- Only the inference prefix of a successful local declaration can poll. -/
theorem checker_checked_local_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {ty i : U32} {binder : Option U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.checked_local ck ty binder).eval
      (Twin.Body.Kernel.check.Checker.checked_local ck ty binder).entry q =
        .ok ((.Ok i, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  rw [Twin.Body.Kernel.check.Checker.checked_local.eq_body] at run
  obtain ⟨⟨r, checked⟩, mid, step, run⟩ := body_bind_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok _ =>
    have infer := infer_term_success_infer step
    obtain ⟨front, pre⟩ := body_prefix _ _ infer
    obtain ⟨⟨_, lastCk⟩, _, localRun, run⟩ := body_bind_ok run
    obtain ⟨finish, same⟩ := body_lift_ok run
    rw [← same] at localRun
    cases Result.ok_injective finish
    obtain ⟨tail, last, noPoll⟩ := (local_reads_no_poll { ck with en := checked } ty binder).eval_consumed localRun
    have full : q = (front ++ tail) ++ rest := by rw [pre, last, List.append_assoc]
    rw [List.append_cancel_right (cut.symm.trans full)]
    have post := infer_cancel_post ready legal infer
    refine ⟨allFalsePolls_append.mpr ⟨post.false_of_success pre rfl, ?_⟩,
      (local_abort localRun).trans (post.1 rfl)⟩
    apply (allFalsePolls_iff_not_hasTruePoll _).mpr
    rintro ⟨_, _, _, mem⟩
    exact noPoll _ mem rfl

local macro "successful_verdict " wrapper:ident verdict:ident child:ident idx:ident args:term:max run:ident
    legal:ident ready:ident : tactic =>
  `(tactic| (
    rw [($wrapper)] at $run:ident
    obtain ⟨⟨r, en⟩, mid, call, finish⟩ := body_bind_ok $run
    rw [($verdict)] at finish
    cases r with
    | Err _ =>
      obtain ⟨_, absurd⟩ := verdict_failure_returns_error finish
      cases absurd
    | Ok value =>
      obtain ⟨ret, same⟩ := body_lift_ok finish
      subst mid
      cases Result.ok_injective ret
      rw [($child)] at call
      exact l014_cancel_run $idx $args $legal $ready call))

private theorem eval_term_success_post {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {e : U32} {v : nbe.V}
    (ready : en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.eval_term en e).eval (Engine.eval_term en e).entry q = .ok ((.Ok v, en'), rest)) :
    CancelMemberPost (cancelExit false en') q rest := by
  successful_verdict Engine.eval_term.eq_body
    diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body
    Engine.eval.eq_body Engine.eval.index (en, nbe.ROOT, e) run legal ready

private theorem same_opaque_atom_abort {en next : nbe.Engine} {x y : nbe.V}
    {q rest : Cursor pureSignature} {answer : Bool}
    (run : (Engine.same_opaque_atom en x y).eval (Engine.same_opaque_atom en x y).entry q =
      .ok ((answer, next), rest)) : next.aborted = en.aborted := by
  rw [Engine.same_opaque_atom.eq_body] at run
  rw [Engine.same_opaque_atom_loop.eq_body] at run
  let spec (_ : Unit) (p : nbe.Engine × term.Terms × env.Environment × synthetic.Context × nbe.Store ×
      alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) ×
      table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool ×
      nbe.Known × limits.Config × Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 ×
      limits.Budget × nbe.reduction.Admission × Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
      Usize × Option nbe.region.RegionFrame ×
      std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global ×
      Option U32 × Bool × Option nbe.Failure × nbe.V × nbe.V)
      (_ : Cursor pureSignature) (out : Bool × nbe.Engine) (_ : Cursor pureSignature) :=
    out.2.aborted = p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply Body.mutual_spec (spec := spec) _ ?_ ()
    (en, en.t, en.env, en.context, en.s, en.params, en.locals, en.local_binders,
     en.local_infer, en.local_eval, en.local_values, en.scope, en.unsafe_, en.known,
     en.config, en.string_expansion_supported, en.eager, en.native, en.wanted, en.d,
     en.depth, en.depth_limit, en.budget, en.admission, en.in_whnf, en.first_trial_env,
     en.trial_evals, en.region_at, en.region, en.dropped_whnf_fps, en.region_subst_keys,
     en.closures, en.probe, en.aborted, en.failure, x, y) q (answer, next) rest run
  intro _ p calls ih start value finish run
  rcases p with ⟨self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, c1, o, b1, n, o1, i1, i2, i3,
    b2, a, b3, i4, v4, i5, o2, hm, hm1, hm2, o3, b4, o4, x, y⟩
  rcases value with ⟨rv, en_out⟩
  dsimp only at run ⊢
  obtain ⟨b5, _, run⟩ := bind_lift_ok run
  cases b5 with
  | true =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
    rfl
  | false =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨v6, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨v8, _, run⟩ := bind_lift_ok run
    cases v6 with
    | Neutral hx spx =>
      cases v8 with
      | Neutral hy spy =>
        cases hx with
        | Proj nx ix sx =>
          by_cases hsp : spx.bv = 0#32
          · have run := (evalWith_dite_pos hsp).symm.trans run
            cases hy with
            | Proj ny iy sy =>
              by_cases hspy : spy.bv = 0#32
              · have run := (evalWith_dite_pos hspy).symm.trans run
                by_cases hn : nx = ny
                · have run := (evalWith_dite_pos hn).symm.trans run
                  by_cases hi : ix = iy
                  · exact ih () (self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, c1, o, b1, n, o1,
                      i1, i2, i3, b2, a, b3, i4, v4, i5, o2, hm, hm1, hm2, o3, b4, o4, sx, sy)
                      start (rv, en_out) finish (MBody.evalWith_call_ok ((evalWith_dite_pos hi).symm.trans run))
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hi).symm.trans run)).1); rfl
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hn).symm.trans run)).1); rfl
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hspy).symm.trans run)).1); rfl
            | _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1); rfl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hsp).symm.trans run)).1); rfl
        | Const _ _ c2 =>
          by_cases hsp : spx.bv = 0#32
          · have run := (evalWith_dite_pos hsp).symm.trans run
            cases hy with
            | Const _ _ c3 =>
              by_cases hspy : spy.bv = 0#32
              · have run := (evalWith_dite_pos hspy).symm.trans run
                cases c2 with
                | Opaque =>
                  cases c3 with
                  | Opaque => exact same_head_abort (MBody.evalWith_ofBody_ok run)
                  | _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1); rfl
                | _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1); rfl
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hspy).symm.trans run)).1); rfl
            | _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1); rfl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hsp).symm.trans run)).1); rfl
        | _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1); rfl
      | _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1); rfl
    | _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1); rfl

private theorem conv_entry_cancel_run {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {x y : nbe.V} {res : core.result.Result Bool nbe.Fail}
    (legal : AllReplies (LegalReply pureClosures own) q) (ready : en.aborted = false)
    (run : (Engine.conv_entry en x y).eval (Engine.conv_entry en x y).entry q = .ok ((res, en'), rest)) :
    CancelMemberPost (cancelExit (resultFailed res) en') q rest := by
  rw [Engine.conv_entry.eq_body] at run
  rw [Engine.conv_entry_loop.eq_body] at run
  let spec (_ : Unit) (p : nbe.Engine × nbe.V × nbe.V × env.Environment × synthetic.Context)
      (start : Cursor pureSignature) (out : core.result.Result Bool nbe.Fail × nbe.Engine)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (AllReplies (LegalReply pureClosures own) start → p.1.aborted = false →
        CancelMemberPost (cancelExit (resultFailed out.1) out.2) start finish)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (en, x, y, en.env, en.context) q (res, en') rest run).2
    legal ready
  intro _ p calls ih start value finish run
  rcases p with ⟨self, x, y, e, c⟩
  have consumed := fun j a q w mid d => (ih j a q w mid d).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro legal ready
  dsimp only at run
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  cases b with
  | true =>
    obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    exact .noReads (fun _ => ready) stop.symm
  | false =>
    obtain ⟨⟨r0, self1⟩, mid0, scRun, run⟩ := bind_body_ok run
    refine quiet_read_then_member ?_ scRun (member_prefix consumed _ _ run) ?_
    · reads_within
    cases r0 with
    | Err _ =>
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact .noReads (fun h => by cases h) stop.symm
    | Ok val0 =>
      have hsame := same_closure_live scRun
      subst self1
      obtain ⟨_, cut0⟩ := body_prefix _ _ scRun
      have legal0 := allReplies_suffix (cut0 ▸ legal)
      cases val0 with
      | true =>
        obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective ret
        exact .noReads (fun _ => ready) stop.symm
      | false =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨b1, _, run⟩ := bind_lift_ok run
        obtain ⟨s, mid1, step1, run⟩ := MBody.evalWith_bind_ok run
        have hs1 : CancelMemberPost (s.elim (cancelExit false)
            (fun r => r.elim (fun t => cancelExit false t.1) (fun p => cancelExit (resultFailed p.1) p.2)))
            mid0 mid1 := by
          cases b1 with
          | false =>
            obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok step1
            cases Result.ok_injective ret
            exact .noReads (fun _ => ready) stop.symm
          | true =>
            obtain ⟨_, _, step1⟩ := bind_lift_ok step1
            obtain ⟨b2, _, step1⟩ := bind_lift_ok step1
            cases b2 with
            | false =>
              obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok step1
              cases Result.ok_injective ret
              exact .noReads (fun _ => ready) stop.symm
            | true =>
              obtain ⟨⟨r1, self2⟩, _, stRun, step1⟩ := bind_body_ok step1
              rw [Engine.step.eq_body] at stRun
              have hst := l014_cancel_run Engine.step.index (self, x, false) legal0 ready stRun
              obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step1
              cases r1 with
              | Err _ => cases Result.ok_injective ret; exact hst
              | Ok o1 => cases o1 <;> (cases Result.ok_injective ret; exact hst)
        obtain ⟨_, cut1⟩ := member_prefix consumed _ _ step1
        cases s with
        | inr s1 =>
          cases s1 with
          | inr p =>
            obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
            cases Result.ok_injective ret
            exact hs1
          | inl t =>
            rcases t with ⟨e2, v2, v3, e', c'⟩
            have child := ih () (e2, v2, v3, e', c') mid1 value finish (MBody.evalWith_call_ok run)
            exact cancel_compose_after_false cut1 (hs1.false_of_success cut1 rfl) child.1
              (child.2 (allReplies_suffix (cut1 ▸ legal0)) (hs1.1 rfl))
        | inl self2 =>
          refine cancel_compose_after_false cut1 (hs1.false_of_success cut1 rfl) (member_prefix consumed _ _ run) ?_
          have legal1 := allReplies_suffix (cut1 ▸ legal0)
          have ready2 : self2.aborted = false := hs1.1 rfl
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨b2, _, run⟩ := bind_lift_ok run
          obtain ⟨s1, mid2, step2, run⟩ := MBody.evalWith_bind_ok run
          have hs2 : CancelMemberPost (s1.elim (cancelExit false)
              (fun r => r.elim (fun t => cancelExit false t.1) (fun p => cancelExit (resultFailed p.1) p.2)))
              mid1 mid2 := by
            cases b2 with
            | false =>
              obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok step2
              cases Result.ok_injective ret
              exact .noReads (fun _ => ready2) stop.symm
            | true =>
              obtain ⟨_, _, step2⟩ := bind_lift_ok step2
              obtain ⟨b3, _, step2⟩ := bind_lift_ok step2
              cases b3 with
              | false =>
                obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok step2
                cases Result.ok_injective ret
                exact .noReads (fun _ => ready2) stop.symm
              | true =>
                obtain ⟨⟨r1, self3⟩, _, stRun, step2⟩ := bind_body_ok step2
                rw [Engine.step.eq_body] at stRun
                have hst := l014_cancel_run Engine.step.index (self2, y, false) legal1 ready2 stRun
                obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step2
                cases r1 with
                | Err _ => cases Result.ok_injective ret; exact hst
                | Ok o1 => cases o1 <;> (cases Result.ok_injective ret; exact hst)
          obtain ⟨_, cut2⟩ := member_prefix consumed _ _ step2
          cases s1 with
          | inr s2 =>
            cases s2 with
            | inr p =>
              obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
              cases Result.ok_injective ret
              exact hs2
            | inl t =>
              rcases t with ⟨e3, v4, v5, e', c'⟩
              have child := ih () (e3, v4, v5, e', c') mid2 value finish (MBody.evalWith_call_ok run)
              exact cancel_compose_after_false cut2 (hs2.false_of_success cut2 rfl) child.1
                (child.2 (allReplies_suffix (cut2 ▸ legal1)) (hs2.1 rfl))
          | inl self3 =>
            refine cancel_compose_after_false cut2 (hs2.false_of_success cut2 rfl) (member_prefix consumed _ _ run) ?_
            have legal2 := allReplies_suffix (cut2 ▸ legal1)
            have ready3 : self3.aborted = false := hs2.1 rfl
            have finishConv : ∀ {eCur qCur}, eCur.aborted = false →
                AllReplies (LegalReply pureClosures own) qCur →
                (MBody.ofBody (Engine.conv eCur x y)).evalWith calls
                  (MBody.ofBody (Engine.conv eCur x y)).entry qCur = Result.ok (value, finish) →
                CancelMemberPost (cancelExit (resultFailed value.1) value.2) qCur finish := by
              intro eCur qCur rCur lCur hcv
              have hcv' := MBody.evalWith_ofBody_ok hcv
              rw [Engine.conv.eq_body] at hcv'
              exact l014_cancel_run Engine.conv.index (eCur, x, y) lCur rCur hcv'
            obtain ⟨⟨b3, self4⟩, mid3, soaRun, run⟩ := bind_body_ok run
            refine quiet_read_then_member ?_ soaRun (member_prefix consumed _ _ run) ?_
            · reads_within
            have ready4 : self4.aborted = false := (same_opaque_atom_abort soaRun).trans ready3
            obtain ⟨_, cut3⟩ := body_prefix _ _ soaRun
            have legal3 := allReplies_suffix (cut3 ▸ legal2)
            cases b3 with
            | true => exact finishConv ready4 legal3 run
            | false =>
              obtain ⟨⟨r1, self5⟩, mid4, c1Run, run⟩ := bind_body_ok run
              refine quiet_read_then_member ?_ c1Run (member_prefix consumed _ _ run) ?_
              · reads_within
              cases r1 with
              | Err _ =>
                obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
                cases Result.ok_injective ret
                exact .noReads (fun h => by cases h) stop.symm
              | Ok u =>
                cases u
                have h5 := check_proj_opaque_live c1Run
                subst self5
                obtain ⟨_, cut4⟩ := body_prefix _ _ c1Run
                have legal4 := allReplies_suffix (cut4 ▸ legal3)
                obtain ⟨⟨r2, self6⟩, mid5, c2Run, run⟩ := bind_body_ok run
                refine quiet_read_then_member ?_ c2Run (member_prefix consumed _ _ run) ?_
                · reads_within
                cases r2 with
                | Err _ =>
                  obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok run
                  cases Result.ok_injective ret
                  exact .noReads (fun h => by cases h) stop.symm
                | Ok u =>
                  cases u
                  have h6 := check_proj_opaque_live c2Run
                  subst self6
                  obtain ⟨_, cut5⟩ := body_prefix _ _ c2Run
                  have legal5 := allReplies_suffix (cut5 ▸ legal4)
                  iterate 7 obtain ⟨_, _, run⟩ := bind_lift_ok run
                  obtain ⟨cheap, _, run⟩ := bind_lift_ok run
                  cases cheap with
                  | true => exact finishConv ready4 legal5 run
                  | false =>
                    obtain ⟨_, _, run⟩ := bind_lift_ok run
                    obtain ⟨b5, _, run⟩ := bind_lift_ok run
                    cases b5 with
                    | true => exact finishConv ready4 legal5 run
                    | false =>
                      obtain ⟨⟨r3, self7⟩, mid6, spRun, run⟩ := bind_body_ok run
                      rw [Engine.static_proof.eq_body] at spRun
                      have hsp := l014_cancel_run Engine.static_proof.index (self4, x) legal5 ready4 spRun
                      cases r3 with
                      | Err _ =>
                        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
                        cases Result.ok_injective ret
                        exact hsp
                      | Ok _ =>
                        obtain ⟨_, cut6⟩ := body_prefix _ _ spRun
                        refine cancel_compose_after_false cut6 (hsp.false_of_success cut6 rfl) (member_prefix consumed _ _ run) ?_
                        have legal6 := allReplies_suffix (cut6 ▸ legal5)
                        have ready7 : self7.aborted = false := hsp.1 rfl
                        obtain ⟨b6, _, run⟩ := bind_lift_ok run
                        cases b6 with
                        | false => exact finishConv ready7 legal6 run
                        | true =>
                          obtain ⟨⟨r4, self8⟩, mid7, ifcRun, run⟩ := bind_body_ok run
                          rw [Engine.infer_for_conv.eq_body] at ifcRun
                          have hifc := l014_cancel_run Engine.infer_for_conv.index (self7, x) legal6 ready7 ifcRun
                          cases r4 with
                          | Err _ =>
                            obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
                            cases Result.ok_injective ret
                            exact hifc
                          | Ok _ =>
                            obtain ⟨_, cut7⟩ := body_prefix _ _ ifcRun
                            refine cancel_compose_after_false cut7 (hifc.false_of_success cut7 rfl) (member_prefix consumed _ _ run) ?_
                            exact finishConv (hifc.1 rfl) (allReplies_suffix (cut7 ▸ legal6)) run

private theorem types_agree_success_post {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {x y : nbe.V} {b : Bool}
    (ready : en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.types_agree en x y).eval (Engine.types_agree en x y).entry q = .ok ((.Ok b, en'), rest)) :
    CancelMemberPost (cancelExit false en') q rest := by
  rw [Engine.types_agree.eq_body] at run
  obtain ⟨⟨r, mid⟩, after, call, finish⟩ := body_bind_ok run
  rw [diagnostic.verdict.i1581052555.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at finish
  cases r with
  | Err _ =>
    obtain ⟨⟨_, _⟩, _, finish⟩ := body_bind_lift_ok finish
    obtain ⟨wn, _, finish⟩ := body_bind_lift_ok finish
    by_cases hsome : core.option.Option.is_some wn = true
    · obtain ⟨ret, _⟩ := body_lift_ok ((body_dite_pos hsome).symm.trans finish)
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases (Prod.mk.inj (Result.ok_injective ret)).1
    · replace finish := (body_dite_neg hsome).symm.trans finish
      obtain ⟨⟨_, _⟩, _, _, finish⟩ := body_bind_ok finish
      obtain ⟨⟨o2, _⟩, _, finish⟩ := body_bind_lift_ok finish
      cases o2 with
      | none =>
        obtain ⟨_, _, _, finish⟩ := body_bind_ok finish
        cases (Prod.mk.inj (Result.ok_injective (body_lift_ok finish).1)).1
      | some _ =>
        obtain ⟨_, _, finish⟩ := body_bind_lift_ok finish
        obtain ⟨_, _, _, finish⟩ := body_bind_ok finish
        cases (Prod.mk.inj (Result.ok_injective (body_lift_ok finish).1)).1
  | Ok _ =>
    obtain ⟨ret, same⟩ := body_lift_ok finish
    subst after
    cases Result.ok_injective ret
    exact conv_entry_cancel_run legal ready call

/-- Both Boolean verdicts of a successful definitional equality check exclude
a true poll in either evaluation or the final comparison. -/
theorem checker_defeq_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {a b : U32} {answer : Bool}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Twin.Body.Kernel.check.Checker.defeq ck a b).entry q =
        .ok ((.Ok answer, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  rw [Twin.Body.Kernel.check.Checker.defeq.eq_body] at run
  obtain ⟨⟨r, first⟩, mid, step, run⟩ := body_bind_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok left =>
    obtain ⟨front, pre⟩ := body_prefix _ _ step
    have p := eval_term_success_post ready legal step
    have nextLegal := allReplies_suffix (pre ▸ legal)
    obtain ⟨⟨r, second⟩, after, step, run⟩ := body_bind_ok run
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | Ok right =>
      obtain ⟨middle, segment⟩ := body_prefix _ _ step
      have s := eval_term_success_post (p.1 rfl) nextLegal step
      obtain ⟨⟨r, result⟩, _, agree, run⟩ := body_bind_ok run
      obtain ⟨finish, rfl⟩ := body_lift_ok run
      cases Result.ok_injective finish
      obtain ⟨tail, last⟩ := body_prefix _ _ agree
      have final := types_agree_success_post (s.1 rfl) (allReplies_suffix (segment ▸ nextLegal)) agree
      have full : q = (front ++ (middle ++ tail)) ++ rest := by
        rw [pre, segment, last, List.append_assoc, List.append_assoc]
      rw [List.append_cancel_right (cut.symm.trans full)]
      exact ⟨allFalsePolls_append.mpr ⟨p.false_of_success pre rfl,
        allFalsePolls_append.mpr ⟨s.false_of_success segment rfl, final.false_of_success last rfl⟩⟩, final.1 rfl⟩

private abbrev LevelLoopInput :=
  core.ops.range.Range Usize × nbe.V × nbe.Engine × nbe.Head × U32 × U32 × nbe.List × nbe.Class ×
  U32 × U32 × nbe.List × alloc.vec.Vec U32 × env.Environment × synthetic.Context

private theorem quote_levels_abort
    {q rest : Cursor pureSignature}
    {it : core.ops.range.Range Usize} {v : nbe.V} {en : nbe.Engine}
    {h : nbe.Head} {sp n : U32} {l : nbe.List} {c : nbe.Class}
    {sp1 n1 : U32} {l1 : nbe.List} {levels : alloc.vec.Vec U32}
    {ev : env.Environment} {ctx : synthetic.Context}
    {en' : nbe.Engine} {levels' : alloc.vec.Vec U32}
    (run : (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
      it v en h sp n l c sp1 n1 l1 levels ev ctx).eval
      (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        it v en h sp n l c sp1 n1 l1 levels ev ctx).entry q = Result.ok ((en', levels'), rest)) :
    en'.aborted = en.aborted := by
  rw [Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0.eq_body] at run
  let spec (_ : Unit) (p : LevelLoopInput) (_ : Cursor pureSignature)
      (res : nbe.Engine × alloc.vec.Vec U32) (_ : Cursor pureSignature) :=
    res.1.aborted = p.2.2.1.aborted
  apply Body.mutual_spec (spec := spec) _ ?_ ()
    (it, v, en, h, sp, n, l, c, sp1, n1, l1, levels, ev, ctx) q (en', levels') rest run
  intro _ ⟨it, v, en, h, sp, n, l, c, sp1, n1, l1, levels, ev, ctx⟩ calls ih start value finish run
  dsimp only at run ⊢
  obtain ⟨⟨o, it1⟩, _, run⟩ := bind_lift_ok run
  cases o with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    rfl
  | some idx =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨i2, en1⟩, mid, step, run⟩ := bind_body_ok run
    obtain ⟨⟨_, back⟩, _, run⟩ := bind_lift_ok run
    exact Eq.trans (ih () (it1, v, en1, h, sp, n, l, c, sp1, n1, l1, back i2, ev, ctx)
      mid value finish (MBody.evalWith_call_ok run)) (export_level_abort step)

private def ClearRun (q rest : Cursor pureSignature) (en : nbe.Engine) : Prop :=
  en.aborted = false ∧ ∃ used, q = used ++ rest ∧ AllFalsePolls used

private theorem ClearRun.prepend {q mid rest : Cursor pureSignature} {en : nbe.Engine}
    {pre : Cursor pureSignature} (h : ClearRun mid rest en) (eq : q = pre ++ mid)
    (quiet : AllFalsePolls pre) : ClearRun q rest en := by
  obtain ⟨ready, tail, cut, clear⟩ := h
  exact ⟨ready, pre ++ tail, by rw [eq, cut, List.append_assoc], allFalsePolls_append.mpr ⟨quiet, clear⟩⟩

private def quoteSuccess (q rest : Cursor pureSignature) (en : nbe.Engine)
    (out : core.result.Result U32 nbe.Fail × nbe.Engine) : Prop :=
  en.aborted = false → resultFailed out.1 = false → ClearRun q rest out.2

private def spineSuccess (q rest : Cursor pureSignature) (en : nbe.Engine)
    (out : _root_.Sum (nbe.Engine × U32) (core.result.Result U32 nbe.Fail × nbe.Engine)) : Prop :=
  en.aborted = false → match out with
  | .inl (next, _) => ClearRun q rest next
  | .inr (r, _) => resultFailed r = true

-- A returning quotation constrains the trace only on success. A spine
-- continuation succeeds on inl, while inr propagates a failed argument.
private def quoteControl (own : Option InputId) (i : Fin 4)
    (x : Engine.quote.In i) (q : Cursor pureSignature)
    (out : Engine.quote.Out i) (rest : Cursor pureSignature) : Prop :=
  AllReplies (LegalReply pureClosures own) q →
    (Fin.cases (motive := fun i => Engine.quote.In i → Engine.quote.Out i → Prop)
      (fun (x : nbe.Engine × nbe.V) => quoteSuccess q rest x.1)
      (Fin.cases (motive := fun j => Engine.quote.In j.succ → Engine.quote.Out j.succ → Prop)
        (fun (x : nbe.Engine.quote.closure × nbe.Engine) => quoteSuccess q rest x.2)
        (Fin.cases (motive := fun j => Engine.quote.In j.succ.succ → Engine.quote.Out j.succ.succ → Prop)
          (fun (x : nbe.Engine × nbe.V × nbe.V) => quoteSuccess q rest x.1)
          (Fin.cases (motive := fun j => Engine.quote.In j.succ.succ.succ → Engine.quote.Out j.succ.succ.succ → Prop)
            (fun (x : core.ops.range.Range Usize × nbe.Engine × U32 × U32) => spineSuccess q rest x.2.1)
            (fun j => j.elim0)))) i x out)

private theorem quote_guard_control (own : Option InputId) (x : Engine.quote.In (0 : Fin 4)) :
    MBodySpec (quoteControl own) (quoteControl own 0 x) (Engine.quote.members 0 x) := by
  intro calls ih q out rest run legal
  rcases x with ⟨en, v⟩
  change (Engine.quote.member (en, v)).evalWith calls _ q = .ok (out, rest) at run
  change quoteSuccess q rest en out
  unfold Engine.quote.member at run
  obtain ⟨d, _, run⟩ := bind_lift_ok run
  by_cases overflow : d > en.depth_limit
  · replace run := (evalWith_dite_pos overflow).symm.trans run
    have finish := (MBody.evalWith_lift_ok run).1
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    intro _ impossible
    cases impossible
  · replace run := (evalWith_dite_neg overflow).symm.trans run
    obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact ih 1 (v, { en with depth := d }) q (r, next) _ step legal

private theorem quote_body_control (own : Option InputId) (x : Engine.quote.In (2 : Fin 4)) :
    MBodySpec (quoteControl own) (quoteControl own 2 x) (Engine.quote.members 2 x) := by
  intro calls ih q out rest run legal
  rcases x with ⟨en, v, arg⟩
  change (Engine.quote_body.member (en, v, arg)).evalWith calls _ q = .ok (out, rest) at run
  change quoteSuccess q rest en out
  unfold Engine.quote_body.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  by_cases lam : b = true
  · replace run := (evalWith_dite_pos lam).symm.trans run
    obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_body_ok run
    rw [Engine.apply.eq_body] at step
    intro ready success
    have post := l014_cancel_run Engine.apply.index (en, v, arg) legal ready step
    cases r with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      cases success
    | Ok val =>
      obtain ⟨pre, cut⟩ := body_prefix _ _ step
      have tail : quoteSuccess mid rest next out :=
        ih 0 (next, val) mid out rest (MBody.evalWith_call_ok run) (allReplies_suffix (cut ▸ legal))
      exact (tail (post.1 rfl) success).prepend cut (post.false_of_success cut rfl)
  · replace run := (evalWith_dite_neg lam).symm.trans run
    obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_body_ok run
    rw [Engine.instantiate.eq_body] at step
    intro ready success
    have post := l014_cancel_run Engine.instantiate.index (en, v, arg) legal ready step
    cases r with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      cases success
    | Ok val =>
      obtain ⟨pre, cut⟩ := body_prefix _ _ step
      have tail : quoteSuccess mid rest next out :=
        ih 0 (next, val) mid out rest (MBody.evalWith_call_ok run) (allReplies_suffix (cut ▸ legal))
      exact (tail (post.1 rfl) success).prepend cut (post.false_of_success cut rfl)

private theorem quiet_terms_app (t : term.Terms) (a b : U32) :
    (Twin.Body.Kernel.term.Terms.app t a b).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem quote_spine_control (own : Option InputId) (x : Engine.quote.In (3 : Fin 4)) :
    MBodySpec (quoteControl own) (quoteControl own 3 x) (Engine.quote.members 3 x) := by
  intro calls ih q out rest run legal
  rcases x with ⟨it, en, e, start⟩
  change (Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member
    (it, en, e, start)).evalWith calls _ q = .ok (out, rest) at run
  change spineSuccess q rest en out
  intro ready
  unfold Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
  obtain ⟨⟨o, it'⟩, _, run⟩ := bind_lift_ok run
  cases o with
  | none =>
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact ⟨ready, [], rfl, fun _ mem => nomatch mem⟩
  | some _ =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨a, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
    cases r with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      rfl
    | Ok val =>
      have first : quoteSuccess q mid en (.Ok val, next) := ih 0 (en, a) q (.Ok val, next) mid step legal
      obtain ⟨clear, pre, cut, quiet⟩ := first ready rfl
      obtain ⟨⟨e', t⟩, after, app, run⟩ := bind_body_ok run
      obtain ⟨extra, suffix, reads⟩ := (quiet_terms_app next.t e val).eval_consumed app
      have more := allReplies_suffix (cut ▸ legal)
      have recPost : spineSuccess after rest { next with t } out :=
        ih 3 (it', { next with t }, e', start) after out rest (MBody.evalWith_call_ok run)
          (allReplies_suffix (suffix ▸ more))
      cases out with
      | inr p => exact recPost clear
      | inl p =>
        rcases p with ⟨last, _⟩
        have tail : ClearRun after rest last := recPost clear
        exact (tail.prepend suffix ((allFalsePolls_iff_not_hasTruePoll _).mpr
          (no_true_poll_of_no_poll reads))).prepend cut quiet

private theorem quiet_clear {α : Type} {body : Body pureSignature α} {out : α}
    {q rest : Cursor pureSignature} {en : nbe.Engine}
    (read : body.eval body.entry q = .ok (out, rest))
    (ready : en.aborted = false)
    (quiet : body.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll)) :
    ClearRun q rest en := by
  obtain ⟨pre, cut, noPoll⟩ := quiet.eval_consumed read
  exact ⟨ready, pre, cut, (allFalsePolls_iff_not_hasTruePoll _).mpr (no_true_poll_of_no_poll noPoll)⟩

private theorem ClearRun.thenRun {q mid rest : Cursor pureSignature} {en en' : nbe.Engine}
    (h : ClearRun q mid en) (tail : ClearRun mid rest en') : ClearRun q rest en' := by
  obtain ⟨_, pre, cut, quiet⟩ := h
  exact tail.prepend cut quiet

private theorem ClearRun.legal {own : Option InputId} {q rest : Cursor pureSignature} {en : nbe.Engine}
    (h : ClearRun q rest en) (legal : AllReplies (LegalReply pureClosures own) q) :
    AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨_, pre, cut, _⟩ := h
  exact allReplies_suffix (cut ▸ legal)

private def QuoteArm (own : Option InputId) (v : nbe.V) (en : nbe.Engine) (val : nbe.Val) : Prop :=
  ∀ vw : nbe.View, nbe.Engine.view en = .ok vw → nbe.View.val vw v = .ok val →
    MBodySpec (quoteControl own) (quoteControl own 1 (v, en)) (Engine.quote.members 1 (v, en))

set_option hygiene false in
local macro "open_quote_arm" : tactic => `(tactic| (
  intro vw observedView observedValue calls ih q out rest run legal
  change quoteSuccess q rest en out
  intro ready success
  change (Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok (out, rest) at run
  unfold Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at run
  obtain ⟨view, hvw, run⟩ := bind_lift_ok run
  have same := Result.ok_injective (hvw.symm.trans observedView)
  subst view
  obtain ⟨val, hval, run⟩ := bind_lift_ok run
  cases Result.ok_injective (hval.symm.trans observedValue)
))

private theorem quote_sort_control (own : Option InputId) (v : nbe.V) (en : nbe.Engine) (l : U32) :
    QuoteArm own v en (.«Sort» l) := by
  open_quote_arm
  obtain ⟨⟨_, next⟩, mid, step, run⟩ := bind_body_ok run
  have front : ClearRun q mid next := quiet_clear step ((export_level_abort step).trans ready)
    (export_level_reads_no_poll _ _)
  obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective finish
  exact front.thenRun (quiet_clear node front.1 (by reads_within))

private theorem quote_nat_control (own : Option InputId) (v : nbe.V) (en : nbe.Engine) (i : U32) :
    QuoteArm own v en (.Nat i) := by
  open_quote_arm
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective finish
  exact quiet_clear node ready (by reads_within)

private theorem quote_str_control (own : Option InputId) (v : nbe.V) (en : nbe.Engine) (e : U32) :
    QuoteArm own v en (.Str e) := by
  open_quote_arm
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective finish
  exact ⟨ready, [], rfl, fun _ mem => nomatch mem⟩

private theorem quote_unused_control (own : Option InputId) (v : nbe.V) (en : nbe.Engine) :
    QuoteArm own v en .Unused := by
  open_quote_arm
  obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective finish
  cases success

set_option hygiene false in
local macro "quote_node_control" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective finish
  exact front.thenRun (quiet_clear node front.1 (by reads_within))
))

set_option hygiene false in
local macro "quote_binder_tail" : tactic => `(tactic| (
  obtain ⟨⟨xv, en2⟩, fresh, run⟩ := bind_lift_ok run
  have kept := Rec.nbe.Engine.fresh.rec_mode en1.native en1.wanted en1.aborted en1.probe
    en1 en1.d dom (xv, en2) ⟨rfl, rfl, rfl, rfl⟩ fresh
  obtain ⟨d, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r2, en3⟩, mid2, body, run⟩ := bind_call_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  cases r2 with
  | Err _ =>
    obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective finish
    cases success
  | Ok val =>
    have post2 : quoteSuccess mid1 mid2 { en2 with d } (.Ok val, en3) :=
      ih 2 ({ en2 with d }, v, xv) mid1 (.Ok val, en3) mid2 body (front1.legal legal)
    have front := front1.thenRun (post2 (kept.2.2.2.1.trans front1.1) rfl)
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨b, _, run⟩ := bind_lift_ok run
    by_cases lam : b = true
    · replace run := (evalWith_dite_pos lam).symm.trans run
      quote_node_control
    · replace run := (evalWith_dite_neg lam).symm.trans run
      quote_node_control
))

set_option hygiene false in
local macro "quote_binder_control" : tactic => `(tactic| (
  obtain ⟨⟨r, en0⟩, mid, step, run⟩ := bind_body_ok run
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    cases success
  | Ok dom =>
    obtain ⟨pre, cut⟩ := body_prefix _ _ step
    rw [Engine.lam_domain.eq_body] at step
    have post := l014_cancel_run Engine.lam_domain.index (en, v) legal ready step
    obtain ⟨⟨r1, en1⟩, mid1, recurse, run⟩ := bind_call_ok run
    cases r1 with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      cases success
    | Ok expr =>
      have post1 : quoteSuccess mid mid1 en0 (.Ok expr, en1) :=
        ih 0 (en0, dom) mid (.Ok expr, en1) mid1 recurse (allReplies_suffix (cut ▸ legal))
      have front1 := (post1 (post.1 rfl) rfl).prepend cut (post.false_of_success cut rfl)
      quote_binder_tail
))

private theorem quote_value_lam_control (own : Option InputId)
    (v : nbe.V) (en : nbe.Engine) (domain : U32) (scope : nbe.EnvId) (body : U32) :
    QuoteArm own v en (.Lam domain scope body) := by
  open_quote_arm
  quote_binder_control

private theorem quote_value_pi_control (own : Option InputId)
    (v : nbe.V) (en : nbe.Engine) (domain : U32) (scope : nbe.EnvId) (body : U32) :
    QuoteArm own v en (.Pi domain scope body) := by
  open_quote_arm
  quote_binder_control

private theorem quote_value_lamType_control (own : Option InputId)
    (v : nbe.V) (en : nbe.Engine) (domain : nbe.V) (scope : nbe.EnvId) (body : U32) :
    QuoteArm own v en (.LamType domain scope body) := by
  open_quote_arm
  quote_binder_control

set_option hygiene false in
local macro "quote_spine_finish" : tactic => `(tactic| (
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨spine, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  obtain ⟨s2, after, loopRun, run⟩ := bind_call_ok run
  have postLoop : spineSuccess mid after live s2 :=
    ih 3 ({ start := 0#usize, «end» := len }, live, headTerm, spine.start)
      mid s2 after loopRun (headPost.legal legal)
  cases s2 with
  | inl pair =>
    rcases pair with ⟨last, _⟩
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact headPost.thenRun (postLoop headPost.1)
  | inr pair =>
    rcases pair with ⟨r, last⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact Bool.noConfusion (success.symm.trans (postLoop headPost.1))
))

set_option hygiene false in
local macro "quote_head_node" : tactic => `(tactic| (
  obtain ⟨⟨headTerm, t⟩, cursor, node, hstep⟩ := bind_body_ok hstep
  obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok hstep
  rw [← same] at node
  cases Result.ok_injective finish
  let live := { next with t }
  have headPost : ClearRun q mid live := front.thenRun (quiet_clear node front.1 (by reads_within))
  quote_spine_finish
))

private theorem ClearRun.nil (q : Cursor pureSignature) (en : nbe.Engine) (ready : en.aborted = false) :
    ClearRun q q en := ⟨ready, [], rfl, fun _ mem => nomatch mem⟩

private theorem quote_neutral_var_control (own : Option InputId)
    (v : nbe.V) (en : nbe.Engine) (level : U32) (payload : nbe.V) (sp : U32) :
    QuoteArm own v en (.Neutral (.Var level payload) sp) := by
  open_quote_arm
  obtain ⟨s, mid, hstep, run⟩ := MBody.evalWith_bind_ok run
  by_cases high : level >= en.d
  · replace hstep := (evalWith_dite_pos high).symm.trans hstep
    obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok hstep).1
    cases Result.ok_injective finish
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    cases success
  · replace hstep := (evalWith_dite_neg high).symm.trans hstep
    obtain ⟨_, _, hstep⟩ := bind_lift_ok hstep
    obtain ⟨_, _, hstep⟩ := bind_lift_ok hstep
    let next := en
    have front := ClearRun.nil q en ready
    quote_head_node

private theorem quote_neutral_local_control (own : Option InputId)
    (v : nbe.V) (en : nbe.Engine) (id : U32) (sp : U32) :
    QuoteArm own v en (.Neutral (.Local id) sp) := by
  open_quote_arm
  obtain ⟨s, mid, hstep, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, _, hstep⟩ := bind_lift_ok hstep
  obtain ⟨_, _, hstep⟩ := bind_lift_ok hstep
  let next := en
  have front := ClearRun.nil q en ready
  quote_head_node

private theorem quote_neutral_proj_control (own : Option InputId)
    (v : nbe.V) (en : nbe.Engine) (n i : U32) (s1 : nbe.V) (sp : U32) :
    QuoteArm own v en (.Neutral (.Proj n i s1) sp) := by
  open_quote_arm
  obtain ⟨s, mid, hstep, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨r, next⟩, mid1, step, hstep⟩ := bind_call_ok hstep
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok hstep).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    cases success
  | Ok val =>
    have recPost : quoteSuccess q mid1 en (.Ok val, next) := ih 0 (en, s1) q (.Ok val, next) mid1 step legal
    have front := recPost ready rfl
    quote_head_node

private theorem quote_neutral_let_control (own : Option InputId)
    (v : nbe.V) (en : nbe.Engine) (val0 ty0 : nbe.V) (sp : U32) :
    QuoteArm own v en (.Neutral (.Let val0 ty0) sp) := by
  open_quote_arm
  obtain ⟨s, mid, hstep, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨r, next⟩, mid1, step, hstep⟩ := bind_body_ok hstep
  rw [Engine.apply_spine.eq_body] at step
  have post := l014_cancel_run Engine.apply_spine.index (en, val0, sp) legal ready step
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok hstep).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    cases success
  | Ok applied =>
    obtain ⟨pre, cut⟩ := body_prefix _ _ step
    obtain ⟨out2, mid2, call, hstep⟩ := bind_call_ok hstep
    obtain ⟨finish1, same1⟩ := MBody.evalWith_lift_ok hstep
    cases Result.ok_injective finish1
    obtain ⟨finish2, same2⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish2
    subst same1; subst same2
    have tail : quoteSuccess mid1 rest next out2 :=
      ih 0 (next, applied) mid1 out2 rest call (allReplies_suffix (cut ▸ legal))
    exact (tail (post.1 rfl) success).prepend cut (post.false_of_success cut rfl)

private theorem quote_neutral_stuck_control (own : Option InputId)
    (v : nbe.V) (en : nbe.Engine) (f : nbe.V) (sp : U32) :
    QuoteArm own v en (.Neutral (.Stuck f) sp) := by
  open_quote_arm
  obtain ⟨s, mid, hstep, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨r, next⟩, mid1, step, hstep⟩ := bind_call_ok hstep
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok hstep).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    cases success
  | Ok val =>
    have recPost : quoteSuccess q mid1 en (.Ok val, next) := ih 0 (en, f) q (.Ok val, next) mid1 step legal
    have front := recPost ready rfl
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok hstep
    rw [← same] at front
    cases Result.ok_injective finish
    let headTerm := val
    let live := next
    have headPost : ClearRun q mid live := front
    quote_spine_finish

private theorem quote_neutral_const_control (own : Option InputId)
    (v : nbe.V) (en : nbe.Engine) (n : U32) (l : nbe.List) (c1 : nbe.Class) (sp : U32) :
    QuoteArm own v en (.Neutral (.Const n l c1) sp) := by
  open_quote_arm
  obtain ⟨s, mid, hstep, run⟩ := MBody.evalWith_bind_ok run
  iterate 3 obtain ⟨_, _, hstep⟩ := bind_lift_ok hstep
  obtain ⟨⟨next, _⟩, mid1, step, hstep⟩ := bind_body_ok hstep
  have front : ClearRun q mid1 next :=
    quiet_clear step ((quote_levels_abort step).trans ready) (by reads_within)
  quote_head_node

private theorem quote_value_control (own : Option InputId)
    (x : Twin.Body.Kernel.nbe.Engine.quote.In (1 : Fin 4)) :
    MBodySpec (quoteControl own) (quoteControl own (1 : Fin 4) x)
      (Twin.Body.Kernel.nbe.Engine.quote.members (1 : Fin 4) x) := by
  intro calls ih q out rest run
  rcases x with ⟨v, en⟩
  have observed := run
  change (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
    (v, en)).evalWith calls _ q = .ok (out, rest) at observed
  dsimp only [Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member]
    at observed
  obtain ⟨vw, hvw, observed⟩ := bind_lift_ok observed
  obtain ⟨val, hval, -⟩ := bind_lift_ok observed
  cases val with
  | Neutral h sp =>
    cases h with
    | Var level payload => exact quote_neutral_var_control own v en level payload sp vw hvw hval calls ih q out rest run
    | Local id => exact quote_neutral_local_control own v en id sp vw hvw hval calls ih q out rest run
    | Let val0 ty0 => exact quote_neutral_let_control own v en val0 ty0 sp vw hvw hval calls ih q out rest run
    | Proj n i s => exact quote_neutral_proj_control own v en n i s sp vw hvw hval calls ih q out rest run
    | Stuck f => exact quote_neutral_stuck_control own v en f sp vw hvw hval calls ih q out rest run
    | Const n l c => exact quote_neutral_const_control own v en n l c sp vw hvw hval calls ih q out rest run
  | Lam domain scope body => exact quote_value_lam_control own v en domain scope body vw hvw hval calls ih q out rest run
  | Pi domain scope body => exact quote_value_pi_control own v en domain scope body vw hvw hval calls ih q out rest run
  | LamType domain scope body =>
    exact quote_value_lamType_control own v en domain scope body vw hvw hval calls ih q out rest run
  | «Sort» level => exact quote_sort_control own v en level vw hvw hval calls ih q out rest run
  | Nat literal => exact quote_nat_control own v en literal vw hvw hval calls ih q out rest run
  | Str literal => exact quote_str_control own v en literal vw hvw hval calls ih q out rest run
  | Unused => exact quote_unused_control own v en vw hvw hval calls ih q out rest run

private theorem quote_control_steps (own : Option InputId) :
    ∀ i x, MBodySpec (quoteControl own) (quoteControl own i x)
      (Twin.Body.Kernel.nbe.Engine.quote.members i x) := by
  intro i x
  match i with
  | ⟨0, bound⟩ => exact quote_guard_control own x
  | ⟨1, bound⟩ => exact quote_value_control own x
  | ⟨2, bound⟩ => exact quote_body_control own x
  | ⟨3, bound⟩ => exact quote_spine_control own x
  | ⟨remaining + 4, bound⟩ => exact absurd bound (by omega)

private theorem engine_quote_success_control {own : Option InputId} {q rest used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {e : U32}
    (ready : en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.quote en v).eval (Engine.quote en v).entry q = .ok ((.Ok e, en'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ en'.aborted = false := by
  rw [Engine.quote.eq_body] at run
  have post : quoteSuccess q rest en (.Ok e, en') :=
    Body.mutual_spec (spec := quoteControl own) Engine.quote.members (quote_control_steps own)
      0 (en, v) q (.Ok e, en') rest run legal
  obtain ⟨clear, pre, eq, quiet⟩ := post ready rfl
  exact ⟨List.append_cancel_right (eq.symm.trans cut) ▸ quiet, clear⟩

private theorem weak_head_success_post {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v w : nbe.V}
    (ready : en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.weak_head en v).eval (Engine.weak_head en v).entry q = .ok ((.Ok w, en'), rest)) :
    CancelMemberPost (cancelExit false en') q rest := by
  successful_verdict Engine.weak_head.eq_body
    diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body
    Engine.whnf.eq_body Engine.whnf.index (en, v) run legal ready

private theorem read_back_clear {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {e : U32}
    (ready : en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.read_back en v).eval (Engine.read_back en v).entry q = .ok ((.Ok e, en'), rest)) :
    ClearRun q rest en' := by
  rw [Engine.read_back.eq_body] at run
  obtain ⟨⟨r, next⟩, mid, step, finish⟩ := body_bind_ok run
  rw [diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at finish
  cases r with
  | Err _ =>
    obtain ⟨_, absurd⟩ := verdict_failure_returns_error finish
    cases absurd
  | Ok val =>
    obtain ⟨ret, same⟩ := body_lift_ok finish
    subst mid
    obtain ⟨_, eq⟩ := Prod.mk.inj (Result.ok_injective ret)
    change next = en' at eq
    subst next
    obtain ⟨pre, cut⟩ := body_prefix _ _ step
    have post := engine_quote_success_control ready legal step cut
    exact ⟨post.2, pre, cut, post.1⟩

private theorem reduce_clear {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e w : U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.reduce ck e).eval
      (Twin.Body.Kernel.check.Checker.reduce ck e).entry q = .ok ((.Ok w, ck'), rest)) :
    ClearRun q rest ck'.en := by
  rw [Twin.Body.Kernel.check.Checker.reduce.eq_body] at run
  obtain ⟨b, mid, inspectRun, run⟩ := body_bind_ok run
  have front : ClearRun q mid ck.en := quiet_clear inspectRun ready (by reads_within)
  by_cases same : b = true
  · obtain ⟨finish, rfl⟩ := body_lift_ok ((body_dite_pos same).symm.trans run)
    cases Result.ok_injective finish
    exact front
  · replace run := (body_dite_neg same).symm.trans run
    obtain ⟨⟨r, en⟩, a, step, run⟩ := body_bind_ok run
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | Ok val =>
      obtain ⟨pre, cut⟩ := body_prefix _ _ step
      have p := eval_term_success_post ready (front.legal legal) step
      have evaluated : ClearRun q a en := front.thenRun ⟨p.1 rfl, pre, cut, p.false_of_success cut rfl⟩
      obtain ⟨⟨s, next⟩, after, weak, run⟩ := body_bind_ok run
      cases s with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
      | Ok v =>
        obtain ⟨seg, suffix⟩ := body_prefix _ _ weak
        have post := weak_head_success_post evaluated.1 (evaluated.legal legal) weak
        have reduced : ClearRun q after next :=
          evaluated.thenRun ⟨post.1 rfl, seg, suffix, post.false_of_success suffix rfl⟩
        obtain ⟨⟨result, last⟩, _, readBack, run⟩ := body_bind_ok run
        obtain ⟨finish, rfl⟩ := body_lift_ok run
        cases Result.ok_injective finish
        exact reduced.thenRun (read_back_clear reduced.1 (reduced.legal legal) readBack)

private theorem certify_clear {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e w : U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.certify ck e w).eval
      (Twin.Body.Kernel.check.Checker.certify ck e w).entry q = .ok ((.Ok (), ck'), rest)) :
    ClearRun q rest ck'.en := by
  rw [Twin.Body.Kernel.check.Checker.certify.eq_body] at run
  by_cases same : w = e
  · obtain ⟨finish, rfl⟩ := body_lift_ok ((body_dite_pos same).symm.trans run)
    cases Result.ok_injective finish
    exact .nil _ _ ready
  · replace run := (body_dite_neg same).symm.trans run
    obtain ⟨⟨r, first⟩, mid, step, run⟩ := body_bind_ok run
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | Ok _ =>
      obtain ⟨pre, cut⟩ := body_prefix _ _ step
      have p := checker_infer_sort_success_control ready legal step cut
      have front : ClearRun q mid first.en := ⟨p.2, pre, cut, p.1⟩
      obtain ⟨⟨r, second⟩, after, sort, run⟩ := body_bind_ok run
      cases r with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
      | Ok _ =>
        obtain ⟨seg, suffix⟩ := body_prefix _ _ sort
        have s := checker_infer_sort_success_control front.1 (front.legal legal) sort suffix
        have both : ClearRun q after second.en := front.thenRun ⟨s.2, seg, suffix, s.1⟩
        obtain ⟨⟨r, last⟩, cursor, compareRun, run⟩ := body_bind_ok run
        cases r with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
        | Ok b =>
          cases b with
          | false =>
            obtain ⟨_, _, finish⟩ := bind_eq_ok (body_lift_ok run).1
            cases (Prod.mk.inj (Result.ok_injective finish)).1
          | true =>
            obtain ⟨finish, rfl⟩ := body_lift_ok run
            cases Result.ok_injective finish
            obtain ⟨tail, lastCut⟩ := body_prefix _ _ compareRun
            have p := checker_defeq_success_control both.1 (both.legal legal) compareRun lastCut
            exact both.thenRun ⟨p.2, tail, lastCut, p.1⟩

/-- A successful reduction and its certification leave the next checker ready.
A changed reduct requires both sort checks and a successful conversion. -/
theorem checker_whnf_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {e w : U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Twin.Body.Kernel.check.Checker.whnf ck e).entry q = .ok ((.Ok w, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  rw [Twin.Body.Kernel.check.Checker.whnf.eq_body] at run
  obtain ⟨⟨r, reduced⟩, mid, step, run⟩ := body_bind_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok val =>
    have front := reduce_clear ready legal step
    obtain ⟨⟨s, last⟩, _, cert, run⟩ := body_bind_ok run
    cases s with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | Ok unitArg =>
      cases unitArg
      obtain ⟨finish, rfl⟩ := body_lift_ok run
      cases Result.ok_injective finish
      obtain ⟨clear, pre, eq, quiet⟩ := front.thenRun (certify_clear front.1 (front.legal legal) cert)
      rw [List.append_cancel_right (cut.symm.trans eq)]
      exact ⟨quiet, clear⟩

/-- The sort test after reduction only inspects the reduced node. -/
theorem checker_ensure_sort_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {e l : U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry q = .ok ((.Ok l, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  rw [Twin.Body.Kernel.check.Checker.ensure_sort.eq_body] at run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := body_bind_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok val =>
    obtain ⟨pre, eq⟩ := body_prefix _ _ step
    have post := checker_whnf_success_control ready legal step eq
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨nv, after, node, run⟩ := body_bind_ok run
    have last : ClearRun mid after next.en := quiet_clear node post.2 (by reads_within)
    have state : ck' = next ∧ rest = after := by
      cases nv with
      | «Sort» _ =>
        obtain ⟨finish, same⟩ := body_lift_ok run
        exact ⟨(Prod.mk.inj (Result.ok_injective finish)).2.symm, same⟩
      | _ =>
        have finish := (body_lift_ok run).1
        iterate 6 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases (Prod.mk.inj (Result.ok_injective finish)).1
    obtain ⟨rfl, rfl⟩ := state
    obtain ⟨clear, whole, consumed, quiet⟩ := last.prepend eq post.1
    rw [List.append_cancel_right (cut.symm.trans consumed)]
    exact ⟨quiet, clear⟩

private theorem is_sort_zero_clear {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {b : Bool}
    (ready : en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.is_sort_zero en v).eval (Engine.is_sort_zero en v).entry q =
      .ok ((.Ok b, en'), rest)) : ClearRun q rest en' := by
  rw [Engine.is_sort_zero.eq_body] at run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := body_bind_ok run
  obtain ⟨⟨status, checked⟩, after, verdict, run⟩ := body_bind_ok run
  cases status with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok val =>
    rw [diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at verdict
    cases r with
    | Err _ =>
      obtain ⟨_, absurd⟩ := verdict_failure_returns_error verdict
      cases absurd
    | Ok value =>
      obtain ⟨ret, same⟩ := body_lift_ok verdict
      subst after
      cases Result.ok_injective ret
      obtain ⟨pre, cut⟩ := body_prefix _ _ step
      rw [Engine.whnf.eq_body] at step
      have post : CancelMemberPost (cancelExit false next) q mid :=
        l014_cancel_run Engine.whnf.index (en, v) legal ready step
      have front : ClearRun q mid next := ⟨post.1 rfl, pre, cut, post.false_of_success cut rfl⟩
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨vl, _, run⟩ := body_bind_lift_ok run
      cases vl with
      | «Sort» _ =>
        obtain ⟨⟨test, last⟩, _, eq, run⟩ := body_bind_ok run
        obtain ⟨finish, same⟩ := body_lift_ok run
        subst rest
        have tail : ClearRun mid _ last :=
          quiet_clear eq ((level_eq_abort eq).trans front.1) (by reads_within)
        cases test <;> cases Result.ok_injective finish <;> exact front.thenRun tail
      | _ =>
        obtain ⟨finish, same⟩ := body_lift_ok run
        subst rest
        cases Result.ok_injective finish
        exact front

private theorem infer_term_clear {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {e : U32} {checked : Bool} {v : nbe.V}
    (ready : en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Engine.infer_term en checked e).eval (Engine.infer_term en checked e).entry q =
      .ok ((.Ok v, en'), rest)) : ClearRun q rest en' := by
  obtain ⟨pre, cut⟩ := body_prefix _ _ run
  have post := infer_cancel_post ready legal (infer_term_success_infer run)
  exact ⟨post.1 rfl, pre, cut, post.false_of_success cut rfl⟩

/-- Either Boolean answer completes inference and the sort-zero test without cancellation. -/
theorem checker_is_prop_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {v : Bool}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.is_prop ck e).eval
      (Twin.Body.Kernel.check.Checker.is_prop ck e).entry q = .ok ((.Ok v, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  rw [Twin.Body.Kernel.check.Checker.is_prop.eq_body] at run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := body_bind_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok _ =>
    have front := infer_term_clear ready legal step
    obtain ⟨⟨_, _⟩, _, test, run⟩ := body_bind_ok run
    obtain ⟨ret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective ret
    obtain ⟨clear, _, eq, quiet⟩ := front.thenRun (is_sort_zero_clear front.1 (front.legal legal) test)
    rw [List.append_cancel_right (cut.symm.trans eq)]
    exact ⟨quiet, clear⟩

/-- A successful Pi view preserves the readiness of the reduced checker. -/
theorem checker_pi_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {v : U32 × U32 × U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Twin.Body.Kernel.check.Checker.pi ck e).entry q = .ok ((.Ok v, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  rw [Twin.Body.Kernel.check.Checker.pi.eq_body] at run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := body_bind_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok val =>
    obtain ⟨pre, eq⟩ := body_prefix _ _ step
    have post := checker_whnf_success_control ready legal step eq
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨nv, after, node, run⟩ := body_bind_ok run
    have last : ClearRun mid after next.en := quiet_clear node post.2 (by reads_within)
    have state : ck' = next ∧ rest = after := by
      cases nv with
      | Pi _ _ =>
        obtain ⟨finish, same⟩ := body_lift_ok run
        exact ⟨(Prod.mk.inj (Result.ok_injective finish)).2.symm, same⟩
      | _ =>
        have finish := (body_lift_ok run).1
        iterate 6 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases (Prod.mk.inj (Result.ok_injective finish)).1
    obtain ⟨rfl, rfl⟩ := state
    obtain ⟨clear, whole, consumed, quiet⟩ := last.prepend eq post.1
    rw [List.append_cancel_right (cut.symm.trans consumed)]
    exact ⟨quiet, clear⟩

/-- Both inference modes return through quotation on the actual remaining cursor. -/
theorem checker_infer_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {checked : Bool} {v : U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.infer ck e checked).eval
      (Twin.Body.Kernel.check.Checker.infer ck e checked).entry q = .ok ((.Ok v, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  rw [Twin.Body.Kernel.check.Checker.infer.eq_body] at run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := body_bind_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok _ =>
    have front := infer_term_clear ready legal step
    obtain ⟨⟨_, _⟩, _, readBack, run⟩ := body_bind_ok run
    obtain ⟨ret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective ret
    obtain ⟨clear, _, eq, quiet⟩ := front.thenRun (read_back_clear front.1 (front.legal legal) readBack)
    rw [List.append_cancel_right (cut.symm.trans eq)]
    exact ⟨quiet, clear⟩

private theorem param_domains_clear
    {own : Option InputId} {q rest : Cursor pureSignature}
    {cl cl' : inductive.check_ctor_param_domains.closure}
    {ck ck' : check.Checker} {count : Usize} {a binder : U32} {value : Option U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, count, a, binder)).eval
      (Twin.Body.Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, count, a, binder)).entry q = .ok ((.Ok value, ck', cl'), rest)) :
    ClearRun q rest ck'.en := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  rcases cl with ⟨i, params, ctor⟩
  by_cases done : count = i
  · obtain ⟨finish, rfl⟩ := body_lift_ok ((body_dite_pos done).symm.trans run)
    cases Result.ok_injective finish
    exact .nil _ _ ready
  · replace run := (body_dite_neg done).symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨pt, mid, annotation, run⟩ := body_bind_ok run
    have front : ClearRun q mid ck.en := quiet_clear annotation ready (by reads_within)
    obtain ⟨branch, after, optional, run⟩ := body_bind_ok run
    have selected : ∃ checked, branch = .inl checked ∧ ClearRun q after checked.en := by
      by_cases differs : (a != pt) = true
      · replace optional := (body_dite_pos differs).symm.trans optional
        obtain ⟨⟨r, checked⟩, _, step, optional⟩ := body_bind_ok optional
        cases r with
        | Err _ =>
          cases Result.ok_injective (body_lift_ok optional).1
          cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
        | Ok _ =>
          obtain ⟨finish, rfl⟩ := body_lift_ok optional
          cases Result.ok_injective finish
          obtain ⟨seg, cut⟩ := body_prefix _ _ step
          have post := checker_infer_sort_success_control ready (front.legal legal) step cut
          exact ⟨checked, rfl, front.thenRun ⟨post.2, seg, cut, post.1⟩⟩
      · obtain ⟨finish, rfl⟩ := body_lift_ok ((body_dite_neg differs).symm.trans optional)
        cases Result.ok_injective finish
        exact ⟨ck, rfl, front⟩
    obtain ⟨checked, rfl, checkedRun⟩ := selected
    obtain ⟨⟨r, next⟩, _, compareRun, run⟩ := body_bind_ok run
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | Ok b =>
      by_cases agrees : b = true
      · obtain ⟨finish, rfl⟩ := body_lift_ok ((body_dite_pos agrees).symm.trans run)
        cases Result.ok_injective finish
        obtain ⟨tail, last⟩ := body_prefix _ _ compareRun
        have post := checker_defeq_success_control checkedRun.1 (checkedRun.legal legal) compareRun last
        exact checkedRun.thenRun ⟨post.2, tail, last, post.1⟩
      · replace run := (body_dite_neg agrees).symm.trans run
        iterate 3 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, _, run⟩ := body_bind_ok run
        have finish := (body_lift_ok run).1
        iterate 6 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases (Prod.mk.inj (Result.ok_injective finish)).1

/-- A successful parameter telescope can stop on the node shape or at the
parameter count. Both exits include the final substitution. -/
theorem checker_telescope_param_domains_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {e body : U32} {cl : inductive.check_ctor_param_domains.closure}
    {vals : alloc.vec.Vec U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
        .ok ((.Ok (vals, body), ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  rw [Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body,
    Twin.Body.Kernel.check.Checker.telescope_loop.i2936070241.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.check_ctor_param_domains.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    p.1.en.aborted = false → AllReplies (LegalReply pureClosures own) start →
      ∀ value, out.1 = .Ok value → ClearRun start finish out.2.en
  suffices clear : ClearRun q rest ck'.en by
    obtain ⟨clean, pre, eq, quiet⟩ := clear
    rw [List.append_cancel_right (cut.symm.trans eq)]
    exact ⟨quiet, clean⟩
  apply Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e)
    q (.Ok (vals, body), ck') rest run ready legal (vals, body) rfl
  intro _ ⟨cur, fn, values, term⟩ calls ih start result finish run clean allowed value success
  rcases result with ⟨res, last⟩
  change res = .Ok value at success
  subst res
  dsimp only at run ⊢
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨nv, mid, view, run⟩ := bind_body_ok run
  have front : ClearRun start mid cur.en := quiet_clear view clean (by reads_within)
  cases nv with
  | Pi a b =>
    obtain ⟨⟨dom, t⟩, after, substRun, run⟩ := bind_body_ok run
    have before : ClearRun start after { cur.en with t } :=
      front.thenRun (quiet_clear substRun clean (by reads_within))
    obtain ⟨⟨⟨r, next⟩, fn'⟩, cursor, wrap, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨⟨r', next', fn''⟩, _, callback, ret⟩ := bind_body_ok wrap
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok ret
    obtain ⟨pair, rfl⟩ := Prod.mk.inj (Result.ok_injective eq).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)).1
    | Ok opt =>
      have post := before.thenRun (param_domains_clear (ck := { cur with en := { cur.en with t } })
        before.1 (before.legal allowed) callback)
      cases opt with
      | none =>
        obtain ⟨⟨_, _⟩, _, tail, run⟩ := bind_body_ok run
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective eq
        exact post.thenRun (quiet_clear tail post.1 (by reads_within))
      | some _ =>
        obtain ⟨more, _, run⟩ := bind_lift_ok run
        exact post.thenRun (ih () (next, fn', more, b) _ (.Ok value, last) finish
          (MBody.evalWith_call_ok run) post.1 (post.legal allowed) value rfl)
  | _ =>
    obtain ⟨⟨_, _⟩, _, tail, run⟩ := bind_body_ok run
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective eq
    exact front.thenRun (quiet_clear tail clean (by reads_within))

theorem ctor_ind_app_same {ck ck' : check.Checker} {e : U32}
    {inds : Slice inductive.Ind} {params levels : Slice U32}
    {res : Option (Usize × alloc.vec.Vec U32)} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.inductive.ind_app ck e inds params levels).eval
      (Twin.Body.Kernel.inductive.ind_app ck e inds params levels).entry q = .ok ((res, ck'), rest)) :
    ck' = ck := by
  rw [Twin.Body.Kernel.inductive.ind_app.eq_body] at run
  obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨nv, _, _, run⟩ := body_bind_ok run
  cases nv
  case Const =>
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨pos, _⟩, _, run⟩ := body_bind_lift_ok run
    cases pos with
    | none => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
    | some _ =>
      obtain ⟨lm, _, _, run⟩ := body_bind_ok run
      by_cases good : lm = true
      case neg => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok ((body_dite_neg good).symm.trans run)).1)).2.symm
      replace run := (body_dite_pos good).symm.trans run
      obtain ⟨args, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨len, _, run⟩ := body_bind_lift_ok run
      by_cases short : (Slice.len args != len) = true
      · exact (Prod.mk.inj (Result.ok_injective (body_lift_ok ((body_dite_pos short).symm.trans run)).1)).2.symm
      replace run := (body_dite_neg short).symm.trans run
      iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨bad, _, run⟩ := body_bind_lift_ok run
      by_cases reject : bad = true
      · exact (Prod.mk.inj (Result.ok_injective (body_lift_ok ((body_dite_pos reject).symm.trans run)).1)).2.symm
      replace run := (body_dite_neg reject).symm.trans run
      iterate 6 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨⟨b, _⟩, _, _, run⟩ := body_bind_ok run
      have ret := (body_lift_ok run).1
      cases b with
      | true => exact (Prod.mk.inj (Result.ok_injective ret)).2.symm
      | false =>
        iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        exact (Prod.mk.inj (Result.ok_injective ret)).2.symm
  all_goals exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm

private theorem ctor_ind_app_quiet (ck : check.Checker) (e : U32)
    (inds : Slice inductive.Ind) (params levels : Slice U32) :
    (Twin.Body.Kernel.inductive.ind_app ck e inds params levels).ReadsWithin
      (fun site : PureSite => site ≠ .cancelPoll) := by
  reads_within

private theorem ctor_unannotated_clear {ck ck' : check.Checker} {e a : U32}
    {q rest : Cursor pureSignature} (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.unannotated ck e).eval
      (Twin.Body.Kernel.inductive.unannotated ck e).entry q = .ok ((a, ck'), rest)) :
    ClearRun q rest ck'.en := by
  have same : ck'.en = ck.en := inductive_unannotated_en run
  exact quiet_clear run (same ▸ ready) (by reads_within)

private theorem ctor_recursive_clear {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {res : Option (U32 × alloc.vec.Vec U32)}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.recursive_argument ck e inds params levels).eval
      (Twin.Body.Kernel.inductive.recursive_argument ck e inds params levels).entry q =
        .ok ((.Ok res, ck'), rest)) : ClearRun q rest ck'.en := by
  rw [Twin.Body.Kernel.inductive.recursive_argument.eq_body,
    Twin.Body.Kernel.inductive.recursive_argument_loop.eq_body] at run
  let spec (_ : Unit)
      (p : Slice inductive.Ind × Slice U32 × Slice U32 × check.Checker × U32 ×
        alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    p.2.2.2.1.en.aborted = false → AllReplies (LegalReply pureClosures own) start →
      ∀ value, out.1 = .Ok value → ClearRun start finish out.2.en
  apply Body.mutual_spec (spec := spec) _ ?_ ()
    (inds, params, levels, ck, e, alloc.vec.Vec.new U32, ck.en.env, ck.en.context)
    q (.Ok res, ck') rest run ready legal res rfl
  intro _ ⟨inds₁, ps, ls, cur, ty, xs, ev, ctx⟩ calls ih start out finish run live allowed value success
  rcases out with ⟨r, last⟩
  change r = .Ok value at success
  subst r
  dsimp only at run ⊢
  obtain ⟨⟨r, c⟩, mid, step, run⟩ := bind_body_ok run
  obtain ⟨s, after, branch, run⟩ := MBody.evalWith_bind_ok run
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
    cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)).1
  | Ok val =>
    obtain ⟨used, cut⟩ := body_prefix _ _ step
    have post := checker_whnf_success_control live allowed step cut
    have front : ClearRun start mid c.en := ⟨post.2, used, cut, post.1⟩
    obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨node, pos, view, branch⟩ := bind_body_ok branch
    have seen : ClearRun start pos c.en := front.thenRun (quiet_clear view post.2 (by reads_within))
    cases node with
    | Pi a b =>
      obtain ⟨⟨_, c₁⟩, _, un, branch⟩ := bind_body_ok branch
      have plain := seen.thenRun (ctor_unannotated_clear seen.1 un)
      obtain ⟨⟨r, c₂⟩, here, loc, branch⟩ := bind_body_ok branch
      cases r with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
        cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)).1
      | Ok _ =>
        obtain ⟨pre, split⟩ := body_prefix _ _ loc
        have ctrl := checker_checked_local_success_control plain.1 (plain.legal allowed) loc split
        have added : ClearRun start here c₂.en := plain.thenRun ⟨ctrl.2, pre, split, ctrl.1⟩
        obtain ⟨more, _, branch⟩ := bind_lift_ok branch
        obtain ⟨⟨next, t⟩, _, sub, branch⟩ := bind_body_ok branch
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
        cases Result.ok_injective ret
        have fresh : ClearRun start after { c₂.en with t } :=
          added.thenRun (quiet_clear sub added.1 (by reads_within))
        exact fresh.thenRun (ih () (inds₁, ps, ls, { c₂ with en := { c₂.en with t } }, next, more, ev, ctx)
          _ (.Ok value, last) finish (MBody.evalWith_call_ok run) fresh.1 (fresh.legal allowed) value rfl)
    | _ =>
      obtain ⟨⟨_, c₁⟩, _, app, branch⟩ := bind_body_ok branch
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective ret
      exact seen.thenRun (quiet_clear app ((ctor_ind_app_same app) ▸ seen.1) (ctor_ind_app_quiet _ _ _ _ _))

private theorem ctor_expose_clear {ck ck' : check.Checker} {e : U32}
    {o : Option U32} {q rest : Cursor pureSignature} (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.expose_head ck e).eval
      (Twin.Body.Kernel.inductive.expose_head ck e).entry q = .ok ((o, ck'), rest)) :
    ClearRun q rest ck'.en := by
  refine quiet_clear run ?_ (by reads_within)
  rw [Twin.Body.Kernel.inductive.expose_head.eq_body] at run
  obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨nv, _, _, run⟩ := body_bind_ok run
  cases nv
  case Const =>
    obtain ⟨hidden, _, run⟩ := body_bind_lift_ok run
    cases hidden
    case true =>
      replace run := (body_dite_pos (show true = true from rfl)).symm.trans run
      cases Result.ok_injective (body_lift_ok run).1
      exact ready
    replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨item, _, _, run⟩ := body_bind_ok run
    cases item
    case some =>
      obtain ⟨d, _, run⟩ := body_bind_lift_ok run
      generalize d.kind = k at run
      cases k
      case Definition =>
        obtain ⟨_, _, _, run⟩ := body_bind_ok run
        obtain ⟨d₁, _, run⟩ := body_bind_lift_ok run
        by_cases unsafeDecl : d₁.unsafe_ = true
        · cases Result.ok_injective (body_lift_ok ((body_dite_pos unsafeDecl).symm.trans run)).1
          exact ready
        replace run := (body_dite_neg unsafeDecl).symm.trans run
        obtain ⟨d₂, _, run⟩ := body_bind_lift_ok run
        by_cases partialDecl : d₂.partial = true
        · cases Result.ok_injective (body_lift_ok ((body_dite_pos partialDecl).symm.trans run)).1
          exact ready
        replace run := (body_dite_neg partialDecl).symm.trans run
        obtain ⟨d₃, _, run⟩ := body_bind_lift_ok run
        obtain ⟨len, _, run⟩ := body_bind_lift_ok run
        by_cases bad : (alloc.vec.Vec.len d₃.params != len) = true
        · cases Result.ok_injective (body_lift_ok ((body_dite_pos bad).symm.trans run)).1
          exact ready
        replace run := (body_dite_neg bad).symm.trans run
        iterate 2
          iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
          obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
        cases Result.ok_injective (body_lift_ok run).1
        exact ready
      all_goals cases Result.ok_injective (body_lift_ok run).1; exact ready
    cases Result.ok_injective (body_lift_ok run).1
    exact ready
  case Lam =>
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨args, _, run⟩ := body_bind_lift_ok run
    cases args
    case some =>
      iterate 2 obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
      cases Result.ok_injective (body_lift_ok run).1
      exact ready
    cases Result.ok_injective (body_lift_ok run).1
    exact ready
  case' «Let» =>
    obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
    iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
  all_goals cases Result.ok_injective (body_lift_ok run).1; exact ready

private theorem ctor_beat_clear {ck : check.Checker} {b : limits.Budget} {u : Unit}
    {q rest : Cursor pureSignature} (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.limits.Budget.beat ck.en.budget).eval
      (Twin.Body.Kernel.limits.Budget.beat ck.en.budget).entry q = .ok ((.Ok u, b), rest)) :
    ClearRun q rest { ck.en with budget := b } := by
  obtain ⟨flag, tok, ticket, cursor, stopped⟩ := budget_beat_poll_split run
  refine ⟨ready, [⟨.cancelPoll, ck.en.budget.cancel, (flag, tok), ticket⟩], cursor, ?_⟩
  apply (allFalsePolls_iff_not_hasTruePoll _).mpr
  rintro ⟨_, _, _, mem⟩
  have eq := List.mem_singleton.mp mem
  have yes : flag = true := by cases eq; rfl
  obtain ⟨_, _, bad, _⟩ := stopped yes
  cases bad

private theorem ctor_positive_clear {own : Option InputId} {q rest : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels earlier : Slice U32} {xs : alloc.vec.Vec U32} {arg : U32 × Usize}
    {res : Option (U32 × alloc.vec.Vec U32)}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.positive ck e inds params levels earlier xs arg).eval
      (Twin.Body.Kernel.inductive.positive ck e inds params levels earlier xs arg).entry q =
        .ok ((.Ok res, ck'), rest)) : ClearRun q rest ck'.en := by
  rw [Twin.Body.Kernel.inductive.positive.eq_body] at run
  iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨names, _, run⟩ := body_bind_lift_ok run
  rw [Twin.Body.Kernel.inductive.positive_loop.eq_body] at run
  let spec (_ : Unit)
      (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 ×
        check.Checker × U32 × alloc.vec.Vec U32 × (U32 × Usize) × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    p.2.2.2.2.1.en.aborted = false → AllReplies (LegalReply pureClosures own) start →
      ∀ value, out.1 = .Ok value → ClearRun start finish out.2.en
  apply Body.mutual_spec (spec := spec) _ ?_ ()
    (inds, params, levels, earlier, ck, e, xs, arg, names) q (.Ok res, ck') rest run ready legal res rfl
  intro _ ⟨ii, ps, ls, prev, cur, ty, vals, field, ns⟩ calls ih start out finish run live allowed value success
  rcases out with ⟨r, last⟩
  change r = .Ok value at success
  subst r
  dsimp only at run ⊢
  obtain ⟨occ, mid, occRun, run⟩ := bind_body_ok run
  have front : ClearRun start mid cur.en := quiet_clear occRun live (by reads_within)
  obtain ⟨s₁, pos, early, run⟩ := MBody.evalWith_bind_ok run
  have first : ClearRun start pos cur.en ∧ (∀ r c, s₁ = Sum.inr (r, c) → c = cur) := by
    by_cases found : occ = true
    · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos found).symm.trans early)
      cases Result.ok_injective ret
      exact ⟨front, fun _ _ h => nomatch h⟩
    replace early := (evalWith_dite_neg found).symm.trans early
    obtain ⟨_, _, ind, early⟩ := bind_body_ok early
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok early
    refine ⟨front.thenRun (quiet_clear ind live (by reads_within)), ?_⟩
    obtain ⟨b, _, ret⟩ := bind_eq_ok ret
    cases b <;> cases Result.ok_injective ret <;> intro _ _ h <;> cases h
    rfl
  cases s₁
  case inr pair =>
    rcases pair with ⟨r,c⟩
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    rw [first.2 _ _ rfl]
    exact first.1
  obtain ⟨⟨o, c⟩, beginAt, ex, run⟩ := bind_body_ok run
  have exposed := first.1.thenRun (ctor_expose_clear live ex)
  obtain ⟨s₂, after, branch, tail⟩ := MBody.evalWith_bind_ok run
  cases o
  case some term =>
    obtain ⟨⟨r, b⟩, _, beat, branch⟩ := bind_body_ok branch
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases r with
    | Err _ =>
      cases Result.ok_injective ret
      cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok tail).1)).1
    | Ok _ =>
      cases Result.ok_injective ret
      have charged := exposed.thenRun (ctor_beat_clear (ck := c) exposed.1 beat)
      exact charged.thenRun (ih () (ii, ps, ls, prev, { c with en := { c.en with budget := b } },
        term, vals, field, ns) after (.Ok value, last) finish (MBody.evalWith_call_ok tail)
        charged.1 (charged.legal allowed) value rfl)
  obtain ⟨_, _, branch⟩ := bind_lift_ok branch
  obtain ⟨node, atNode, view, nodeRun⟩ := bind_body_ok branch
  have seen : ClearRun start atNode c.en := exposed.thenRun (quiet_clear view exposed.1 (by reads_within))
  cases node
  case Pi =>
    obtain ⟨bad, _, check, nodeRun⟩ := bind_body_ok nodeRun
    by_cases reject : bad = true
    · replace nodeRun := (evalWith_dite_pos reject).symm.trans nodeRun
      iterate 3 obtain ⟨_, _, nodeRun⟩ := bind_lift_ok nodeRun
      obtain ⟨_, _, _, nodeRun⟩ := bind_body_ok nodeRun
      have ret := (MBody.evalWith_lift_ok nodeRun).1
      iterate 6 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok tail).1)).1
    replace nodeRun := (evalWith_dite_neg reject).symm.trans nodeRun
    obtain ⟨r, _, ind, nodeRun⟩ := bind_body_ok nodeRun
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok nodeRun).1
      cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok tail).1)).1
    obtain ⟨⟨_, _⟩, _, un, nodeRun⟩ := bind_body_ok nodeRun
    have plain := ((seen.thenRun (quiet_clear (en := c.en) check seen.1 (by reads_within))).thenRun
      (quiet_clear (en := c.en) ind seen.1 (by reads_within))).thenRun (ctor_unannotated_clear seen.1 un)
    obtain ⟨⟨r, c₂⟩, here, loc, nodeRun⟩ := bind_body_ok nodeRun
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok nodeRun).1
      cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok tail).1)).1
    obtain ⟨pre, split⟩ := body_prefix _ _ loc
    have ctrl := checker_checked_local_success_control plain.1 (plain.legal allowed) loc split
    have added : ClearRun start here c₂.en := plain.thenRun ⟨ctrl.2, pre, split, ctrl.1⟩
    obtain ⟨more, _, nodeRun⟩ := bind_lift_ok nodeRun
    obtain ⟨⟨next, t⟩, _, sub, nodeRun⟩ := bind_body_ok nodeRun
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok nodeRun
    cases Result.ok_injective ret
    have fresh : ClearRun start after { c₂.en with t } :=
      added.thenRun (quiet_clear sub added.1 (by reads_within))
    exact fresh.thenRun (ih () (ii, ps, ls, prev, { c₂ with en := { c₂.en with t } }, next, more, field, ns)
      _ (.Ok value, last) finish (MBody.evalWith_call_ok tail) fresh.1 (fresh.legal allowed) value rfl)
  all_goals
    dsimp only at nodeRun
    revert nodeRun
    clear * - seen tail occ
  -- All non-Pi nodes reduce to the same continuation.
  run_tac
    let goal :: others ← Lean.Elab.Tactic.getGoals | throwError "expected non-Pi branches"
    for other in others do
      unless (← other.getType) == (← goal.getType) && (← other.getDecl).lctx.getFVarIds ==
          (← goal.getDecl).lctx.getFVarIds do throwError "different non-Pi continuations"
      other.assign (Lean.mkMVar goal)
    Lean.Elab.Tactic.setGoals [goal]
  intro nodeRun
  obtain ⟨⟨app, c₂⟩, mid, inspect, branch⟩ := bind_body_ok nodeRun
  by_cases found : core.option.Option.is_some app = true
  · replace branch := (evalWith_dite_pos found).symm.trans branch
    obtain ⟨r, _, ind, branch⟩ := bind_body_ok branch
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    cases r
    case Err =>
      cases Result.ok_injective ret
      cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok tail).1)).1
    cases Result.ok_injective ret
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok tail
    cases Result.ok_injective ret
    have front := seen.thenRun (quiet_clear (en := c₂.en) inspect
      ((ctor_ind_app_same inspect) ▸ seen.1) (ctor_ind_app_quiet _ _ _ _ _))
    exact front.thenRun (quiet_clear ind front.1 (by reads_within))
  replace branch := (evalWith_dite_neg found).symm.trans branch
  obtain ⟨computed, _, _, branch⟩ := bind_body_ok branch
  by_cases headBad : computed = true
  case' pos =>
    replace branch := (evalWith_dite_pos headBad).symm.trans branch
    iterate 3 obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨_, _, _, branch⟩ := bind_body_ok branch
    have ret := (MBody.evalWith_lift_ok branch).1
    iterate 7 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok tail).1)).1
  replace branch := (evalWith_dite_neg headBad).symm.trans branch
  by_cases occurs : occ = true
  case' pos => replace branch := (evalWith_dite_pos occurs).symm.trans branch
  case' neg =>
    replace branch := (evalWith_dite_neg occurs).symm.trans branch
    obtain ⟨r, _, _, branch⟩ := bind_body_ok branch
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
      cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok tail).1)).1
  all_goals
    iterate 3 obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨_, _, _, branch⟩ := bind_body_ok branch
    have ret := (MBody.evalWith_lift_ok branch).1
    iterate 6 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok tail).1)).1

private theorem ctor_bind_clear {ck ck' : check.Checker} {xs : Slice U32} {body i : U32}
    {q rest : Cursor pureSignature} (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.check.Checker.bind ck xs body false).eval
      (Twin.Body.Kernel.check.Checker.bind ck xs body false).entry q = .ok ((i, ck'), rest)) :
    ClearRun q rest ck'.en := by
  refine quiet_clear run ?_ (by reads_within)
  rw [Twin.Body.Kernel.check.Checker.bind.eq_body] at run
  obtain ⟨first, _, run⟩ := body_bind_lift_ok run
  obtain ⟨last, _, run⟩ := body_bind_lift_ok run
  obtain ⟨choice, _, select, run⟩ := body_bind_ok run
  cases choice
  case inl =>
    iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
    cases Result.ok_injective (body_lift_ok run).1
    exact ready
  cases Result.ok_injective (body_lift_ok run).1
  cases first
  case none => cases Result.ok_injective (body_lift_ok select).1
  obtain ⟨fast, _, build, wrap⟩ := body_bind_ok select
  cases fast <;> cases Result.ok_injective (body_lift_ok wrap).1
  cases last
  case none => cases Result.ok_injective (body_lift_ok build).1
  obtain ⟨yes, _, _, build⟩ := body_bind_ok build
  by_cases consecutive : yes = true
  case neg => cases Result.ok_injective (body_lift_ok ((body_dite_neg consecutive).symm.trans build)).1
  replace build := (body_dite_pos consecutive).symm.trans build
  iterate 2 obtain ⟨_, _, _, build⟩ := body_bind_ok build
  obtain ⟨⟨_, _⟩, _, _, build⟩ := body_bind_ok build
  iterate 3 obtain ⟨_, _, build⟩ := body_bind_lift_ok build
  obtain ⟨⟨_, _⟩, _, _, build⟩ := body_bind_ok build
  cases Result.ok_injective (body_lift_ok build).1
  exact ready

private theorem ctor_callback_clear
    {own : Option InputId} {q rest : Cursor pureSignature}
    {cl cl' : inductive.check_ctor.closure}
    {b0 b1 b2 b3 : inductive.check_ctor.closure → inductive.check_ctor.closure}
    {ck ck' : check.Checker} {count : Usize} {a binder : U32}
    {value : Option U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, count, a, binder)).eval
      (Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, count, a, binder)).entry q =
        Result.ok ((.Ok value, ck', cl', b0, b1, b2, b3), rest)) :
    ClearRun q rest ck'.en := by
  rw [Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  rcases cl with ⟨i, params, ctor, v, result, fields, inds, levels, earlier, names, seen, shapes⟩
  dsimp only at run
  by_cases param : count < i
  · replace run := (body_dite_pos param).symm.trans run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨pt, mid, annotation, run⟩ := body_bind_ok run
    have front : ClearRun q mid ck.en := quiet_clear annotation ready (by reads_within)
    obtain ⟨branch, after, optional, run⟩ := body_bind_ok run
    have selected : ∃ checked, branch = .inl checked ∧ ClearRun q after checked.en := by
      by_cases differs : (a != pt) = true
      · replace optional := (body_dite_pos differs).symm.trans optional
        obtain ⟨⟨r, checked⟩, _, step, optional⟩ := body_bind_ok optional
        cases r with
        | Err _ =>
          cases Result.ok_injective (body_lift_ok optional).1
          cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
        | Ok _ =>
          obtain ⟨finish, rfl⟩ := body_lift_ok optional
          cases Result.ok_injective finish
          obtain ⟨seg, cut⟩ := body_prefix _ _ step
          have post := checker_infer_sort_success_control ready (front.legal legal) step cut
          exact ⟨checked, rfl, front.thenRun ⟨post.2, seg, cut, post.1⟩⟩
      · obtain ⟨finish, rfl⟩ := body_lift_ok ((body_dite_neg differs).symm.trans optional)
        cases Result.ok_injective finish
        exact ⟨ck, rfl, front⟩
    obtain ⟨checked, rfl, checkedRun⟩ := selected
    obtain ⟨⟨r, next⟩, _, compareRun, run⟩ := body_bind_ok run
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | Ok b =>
      by_cases agrees : b = true
      · obtain ⟨finish, rfl⟩ := body_lift_ok ((body_dite_pos agrees).symm.trans run)
        obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
        obtain ⟨tail, last⟩ := body_prefix _ _ compareRun
        have post := checker_defeq_success_control checkedRun.1 (checkedRun.legal legal) compareRun last
        exact checkedRun.thenRun ⟨post.2, tail, last, post.1⟩
      · replace run := (body_dite_neg agrees).symm.trans run
        iterate 3 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, _, run⟩ := body_bind_ok run
        have finish := (body_lift_ok run).1
        iterate 6 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases (Prod.mk.inj (Result.ok_injective finish)).1

  replace run := (body_dite_neg param).symm.trans run
  obtain ⟨⟨r, checked⟩, mid, step, run⟩ := body_bind_ok run
  cases r
  case Err => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  obtain ⟨used, cut⟩ := body_prefix _ _ step
  have post := checker_infer_sort_success_control ready legal step cut
  have checkedRun : ClearRun q mid checked.en := ⟨post.2, used, cut, post.1⟩
  obtain ⟨eq, atEq, cmp, run⟩ := body_bind_ok run
  have before : ClearRun q atEq checked.en := checkedRun.thenRun (quiet_clear cmp post.2 (by reads_within))
  obtain ⟨test, after, guardRun, run⟩ := body_bind_ok run
  have guard : test = .inl () ∧ ClearRun q after checked.en := by
    by_cases prop : eq = true
    · obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_pos prop).symm.trans guardRun)
      exact ⟨(Result.ok_injective ret).symm, before⟩
    replace guardRun := (body_dite_neg prop).symm.trans guardRun
    obtain ⟨fits, _, le, guardRun⟩ := body_bind_ok guardRun
    by_cases valid : fits = true
    · obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_pos valid).symm.trans guardRun)
      exact ⟨(Result.ok_injective ret).symm, before.thenRun (quiet_clear le post.2 (by reads_within))⟩
    replace guardRun := (body_dite_neg valid).symm.trans guardRun
    iterate 3 obtain ⟨_, _, guardRun⟩ := body_bind_lift_ok guardRun
    obtain ⟨_, _, _, guardRun⟩ := body_bind_ok guardRun
    have ret := (body_lift_ok guardRun).1
    iterate 6 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  obtain ⟨rfl, tested⟩ := guard
  obtain ⟨choice, pos, field, run⟩ := body_bind_ok run
  have selected : ∃ c f next shape, choice = .inl (c, f, next, shape) ∧ ClearRun q pos next.en := by
    cases fields with
    | Restored =>
      obtain ⟨ret, rfl⟩ := body_lift_ok field
      cases Result.ok_injective ret
      exact ⟨_, _, _, _, rfl, tested⟩
    | Positive =>
      by_cases unsafeDecl : ctor.d.unsafe_ = true
      case' pos => replace field := (body_dite_pos unsafeDecl).symm.trans field
      case' neg => replace field := (body_dite_neg unsafeDecl).symm.trans field
      all_goals
        obtain ⟨⟨r, next⟩, _, call, field⟩ := body_bind_ok field
        obtain ⟨ret, rfl⟩ := body_lift_ok field
        cases r
        case Err =>
          cases Result.ok_injective ret
          cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
        cases Result.ok_injective ret
        refine ⟨_, _, _, _, rfl, tested.thenRun ?_⟩
      · exact ctor_positive_clear tested.1 (tested.legal legal) call
      · exact ctor_recursive_clear tested.1 (tested.legal legal) call
  obtain ⟨_, _, next, shape, rfl, stepRun⟩ := selected
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, atNode, view, run⟩ := body_bind_ok run
  have viewed : ClearRun q atNode next.en := stepRun.thenRun (quiet_clear view stepRun.1 (by reads_within))
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, atFlag, flag, run⟩ := body_bind_ok run
  have flagged : ClearRun q atFlag next.en := viewed.thenRun (quiet_clear flag viewed.1 (by reads_within))
  obtain ⟨⟨_, _⟩, _, un, run⟩ := body_bind_ok run
  have plain := flagged.thenRun (ctor_unannotated_clear flagged.1 un)
  obtain ⟨⟨_, added⟩, atLocal, loc, run⟩ := body_bind_ok run
  obtain ⟨pre, split⟩ := body_prefix _ _ loc
  have localPost := checker_local_success_control loc split
  have pushed : ClearRun q atLocal added.en :=
    plain.thenRun ⟨localPost.2.trans plain.1, pre, split, localPost.1⟩
  cases shape with
  | none =>
    obtain ⟨ret, rfl⟩ := body_lift_ok run
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact pushed
  | some pair =>
    rcases pair with ⟨family, xs⟩
    dsimp only at run
    obtain ⟨bs, _, runA⟩ := body_bind_lift_ok run
    obtain ⟨it, _, runB⟩ := body_bind_lift_ok runA
    obtain ⟨copied, _, copy, runC⟩ := body_bind_ok runB
    obtain ⟨_, same⟩ := body_lift_ok copy
    subst same
    obtain ⟨⟨i₂, ck₅⟩, _, bindRun, runD⟩ := body_bind_ok runC
    obtain ⟨ret, rfl⟩ := body_lift_ok runD
    iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact pushed.thenRun (ctor_bind_clear pushed.1 bindRun)

/-- The constructor telescope keeps the checker ready and consumes only false
polls on a successful return, with all four closure writebacks retained. -/
theorem checker_telescope_check_ctor_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature}
    {ck ck' : check.Checker} {e body : U32} {vals : alloc.vec.Vec U32}
    {cl cl1 cl2 cl3 cl4 : inductive.check_ctor.closure}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).entry q =
        .ok ((.Ok (vals, body), ck', cl1, cl2, cl3, cl4), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  suffices clear : ClearRun q rest ck'.en by
    obtain ⟨clean, pre, eq, quiet⟩ := clear
    rw [List.append_cancel_right (cut.symm.trans eq)]
    exact ⟨quiet, clean⟩
  rw [Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure.eq_body] at run
  obtain ⟨⟨r, last, saved, k0, k1, k2, k3⟩, _, loop, run⟩ := body_bind_ok run
  obtain ⟨ret, rfl⟩ := body_lift_ok run
  obtain ⟨rfl, same⟩ := Prod.mk.inj (Result.ok_injective ret)
  obtain ⟨rfl, _⟩ := Prod.mk.inj same
  rw [Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure_loop.eq_body] at loop
  let spec (_ : Unit)
      (p : (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
           (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
           (inductive.check_ctor.closure → Bool) ×
           (inductive.check_ctor.closure → alloc.vec.Vec (Option (U32 × Usize))) ×
           check.Checker × inductive.check_ctor.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) ×
             check.Checker × inductive.check_ctor.closure ×
             (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
             (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
             (inductive.check_ctor.closure → Bool) ×
             (inductive.check_ctor.closure → alloc.vec.Vec (Option (U32 × Usize))))
      (finish : Cursor pureSignature) :=
    p.2.2.2.2.1.en.aborted = false → AllReplies (LegalReply pureClosures own) start →
      ∀ value, out.1 = .Ok value → ClearRun start finish out.2.1.en
  apply Body.mutual_spec (spec := spec) _ ?_ ()
    ((fun c => c.2.2.2.1), (fun c => c.2.2.2.2.2.2.2.2.1),
      (fun c => c.2.2.2.2.2.2.2.2.2.2.1), (fun c => c.2.2.2.2.2.2.2.2.2.2.2),
      ck, cl, alloc.vec.Vec.new U32, e)
    q (.Ok (vals, body), last, saved, k0, k1, k2, k3) rest loop ready legal (vals, body) rfl
  intro _ ⟨bk0, bk1, bk2, bk3, cur, fn, values, term⟩ calls ih start out finish step live allowed value success
  rcases out with ⟨r, final, saves⟩
  change r = .Ok value at success
  subst r
  dsimp only at step ⊢
  obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨nv, mid, view, step⟩ := bind_body_ok step
  have front : ClearRun start mid cur.en := quiet_clear view live (by reads_within)
  cases nv with
  | Pi a b =>
    obtain ⟨⟨dom, t⟩, after, sub, step⟩ := bind_body_ok step
    have before : ClearRun start after { cur.en with t } :=
      front.thenRun (quiet_clear sub live (by reads_within))
    obtain ⟨⟨res, next, nextFn, cb0, cb1, cb2, cb3⟩, pos, cb, step⟩ := bind_body_ok step
    cases res with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok step).1)).1
    | Ok opt =>
      have post := before.thenRun (ctor_callback_clear (ck := { cur with en := { cur.en with t } })
        before.1 (before.legal allowed) cb)
      cases opt with
      | none =>
        obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
        cases Result.ok_injective eq
        exact post.thenRun (quiet_clear tail post.1 (by reads_within))
      | some _ =>
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        exact post.thenRun (ih () _ pos (.Ok value, final, saves) finish
          (MBody.evalWith_call_ok step) post.1 (post.legal allowed) value rfl)
  | _ =>
    obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective eq
    exact front.thenRun (quiet_clear tail live (by reads_within))

/-- The binder callback of `recursor_rules_preserve_types` only binds locals. -/
private theorem recursor_rules_cb_clear {q rest : Cursor pureSignature}
    {cl cl' : inductive.recursor_rules_preserve_types.closure}
    {ck ck' : check.Checker} {idx : Usize} {a binder : U32}
    {res : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut cl (ck, idx, a, binder)).eval
      (Twin.Body.Kernel.inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut cl (ck, idx, a, binder)).entry q = .ok ((res, ck', cl'), rest)) :
    ClearRun q rest ck'.en := by
  rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  dsimp only at run
  by_cases lt : idx < cl
  · replace run := (body_dite_pos lt).symm.trans run
    obtain ⟨⟨_, _⟩, _, loc, run⟩ := body_bind_ok run
    obtain ⟨pre, split⟩ := body_prefix _ _ loc
    have post := checker_local_success_control loc split
    obtain ⟨ret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective ret
    exact ⟨post.2.trans ready, pre, split, post.1⟩
  · obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_neg lt).symm.trans run)
    cases Result.ok_injective ret
    exact .nil _ _ ready

/-- The field callback of `whnf_fields` strips the annotation and binds a local. -/
private theorem whnf_fields_cb_clear {q rest : Cursor pureSignature}
    {cl cl' : inductive.whnf_fields.closure}
    {ck ck' : check.Checker} {idx : Usize} {a binder : U32}
    {res : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut cl (ck, idx, a, binder)).eval
      (Twin.Body.Kernel.inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut cl (ck, idx, a, binder)).entry q = .ok ((res, ck', cl'), rest)) :
    ClearRun q rest ck'.en := by
  rw [Twin.Body.Kernel.inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  obtain ⟨⟨_, _⟩, _, un, run⟩ := body_bind_ok run
  have plain := ctor_unannotated_clear ready un
  obtain ⟨⟨_, _⟩, _, loc, run⟩ := body_bind_ok run
  obtain ⟨pre, split⟩ := body_prefix _ _ loc
  have post := checker_local_success_control loc split
  obtain ⟨ret, rfl⟩ := body_lift_ok run
  cases Result.ok_injective ret
  exact plain.thenRun ⟨post.2.trans plain.1, pre, split, post.1⟩

/-- A successful field callback of `ctor_fields` can poll only inside `checked_local`. -/
private theorem ctor_fields_cb_clear {own : Option InputId} {q rest : Cursor pureSignature}
    {cl cl' : inductive.ctor_fields.closure_1}
    {ck ck' : check.Checker} {idx : Usize} {a binder : U32} {opt : Option U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut cl (ck, idx, a, binder)).eval
      (Twin.Body.Kernel.inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut cl (ck, idx, a, binder)).entry q = .ok ((.Ok opt, ck', cl'), rest)) :
    ClearRun q rest ck'.en := by
  rw [Twin.Body.Kernel.inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  obtain ⟨⟨_, _⟩, _, un, run⟩ := body_bind_ok run
  have plain := ctor_unannotated_clear ready un
  obtain ⟨⟨r, _⟩, _, loc, run⟩ := body_bind_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
  | Ok _ =>
    obtain ⟨pre, split⟩ := body_prefix _ _ loc
    have ctrl := checker_checked_local_success_control plain.1 (plain.legal legal) loc split
    obtain ⟨ret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective ret
    exact plain.thenRun ⟨ctrl.2, pre, split, ctrl.1⟩

/-- The parameter telescope of `ctor_fields` never polls and keeps the checker ready. -/
theorem checker_telescope_ctor_fields_params_success_control
    {q rest used : Cursor pureSignature} {ck ck' : check.Checker} {e : U32}
    {cl : inductive.ctor_fields.closure} {v : alloc.vec.Vec U32 × U32}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i510824874.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i510824874.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
        .ok ((.Ok v, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  suffices clear : ClearRun q rest ck'.en by
    obtain ⟨clean, pre, eq, quiet⟩ := clear
    rw [List.append_cancel_right (cut.symm.trans eq)]
    exact ⟨quiet, clean⟩
  rw [Twin.Body.Kernel.check.Checker.telescope.i510824874.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i1542448158.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.ctor_fields.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    p.1.en.aborted = false → ∀ value, out.1 = .Ok value → ClearRun start finish out.2.en
  apply Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e) q (.Ok v, ck') rest run
    ready v rfl
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start out finish step live value success
  rcases out with ⟨r, final⟩
  change r = .Ok value at success
  subst r
  dsimp only at step ⊢
  obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨nv, mid, view, step⟩ := bind_body_ok step
  have front : ClearRun start mid c0.en := quiet_clear view live (by reads_within)
  cases nv with
  | Pi a b =>
    dsimp only at step
    obtain ⟨⟨_, t1⟩, after, sub, step⟩ := bind_body_ok step
    have before : ClearRun start after c0.en := front.thenRun (quiet_clear sub live (by reads_within))
    obtain ⟨cbOut, mid2, cbWrap, step⟩ := MBody.evalWith_bind_ok step
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨cbRet, rfl⟩ := MBody.evalWith_lift_ok cbWrap
    obtain ⟨x, hx, cbRet⟩ := bind_eq_ok cbRet
    unfold inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hx
    obtain ⟨_, _, hx⟩ := bind_eq_ok hx
    obtain ⟨_, _, hx⟩ := bind_eq_ok hx
    cases Result.ok_injective hx
    have keep := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective cbRet)).1).2
    subst keep
    have post := before
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok step).1)).1
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at step
        obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
        cases Result.ok_injective eq
        exact post.thenRun (quiet_clear tail post.1 (by reads_within))
      | some _ =>
        dsimp only at step
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        exact post.thenRun (ih () _ _ (.Ok value, final) finish (MBody.evalWith_call_ok step) post.1
          value rfl)
  | _ =>
    dsimp only at step
    obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective eq
    exact front.thenRun (quiet_clear tail live (by reads_within))

/-- The field telescope of `ctor_fields` polls only inside `checked_local` and keeps the checker ready on success. -/
theorem checker_telescope_ctor_fields_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature} {ck ck' : check.Checker} {e : U32}
    {cl : inductive.ctor_fields.closure_1} {v : alloc.vec.Vec U32 × U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
        .ok ((.Ok v, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  suffices clear : ClearRun q rest ck'.en by
    obtain ⟨clean, pre, eq, quiet⟩ := clear
    rw [List.append_cancel_right (cut.symm.trans eq)]
    exact ⟨quiet, clean⟩
  rw [Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i966891757.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.ctor_fields.closure_1 × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    p.1.en.aborted = false → AllReplies (LegalReply pureClosures own) start →
      ∀ value, out.1 = .Ok value → ClearRun start finish out.2.en
  apply Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e) q (.Ok v, ck') rest run
    ready legal v rfl
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start out finish step live allowed value success
  rcases out with ⟨r, final⟩
  change r = .Ok value at success
  subst r
  dsimp only at step ⊢
  obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨nv, mid, view, step⟩ := bind_body_ok step
  have front : ClearRun start mid c0.en := quiet_clear view live (by reads_within)
  cases nv with
  | Pi a b =>
    dsimp only at step
    obtain ⟨⟨_, t1⟩, after, sub, step⟩ := bind_body_ok step
    have before : ClearRun start after c0.en := front.thenRun (quiet_clear sub live (by reads_within))
    obtain ⟨cbOut, mid2, cbWrap, step⟩ := MBody.evalWith_bind_ok step
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨cbOut', mid2', cbRun, cbFin⟩ := bind_body_ok cbWrap
    rcases cbOut' with ⟨r1', c1', nxt1'⟩
    obtain ⟨cbRet, rfl⟩ := MBody.evalWith_lift_ok cbFin
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective cbRet).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok step).1)).1
    | Ok opt =>
      have post : ClearRun start mid2 c1.en :=
        before.thenRun (ctor_fields_cb_clear (run := cbRun) (by exact before.1) (before.legal allowed))
      cases opt with
      | none =>
        dsimp only at step
        obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
        cases Result.ok_injective eq
        exact post.thenRun (quiet_clear tail post.1 (by reads_within))
      | some _ =>
        dsimp only at step
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        exact post.thenRun (ih () _ _ (.Ok value, final) finish (MBody.evalWith_call_ok step) post.1 (post.legal allowed)
          value rfl)
  | _ =>
    dsimp only at step
    obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective eq
    exact front.thenRun (quiet_clear tail live (by reads_within))

/-- The leading-binder telescope of `recursor_rules_preserve_types` never polls and keeps the checker ready. -/
theorem checker_telescope_recursor_rules_success_control
    {q rest used : Cursor pureSignature} {ck ck' : check.Checker} {e : U32}
    {cl : inductive.recursor_rules_preserve_types.closure} {v : alloc.vec.Vec U32 × U32}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i1542469857.LeapRefinement.Host.Twin.Bodies.L030_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i1542469857.LeapRefinement.Host.Twin.Bodies.L030_0 ck e cl).entry q =
        .ok ((.Ok v, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  suffices clear : ClearRun q rest ck'.en by
    obtain ⟨clean, pre, eq, quiet⟩ := clear
    rw [List.append_cancel_right (cut.symm.trans eq)]
    exact ⟨quiet, clean⟩
  rw [Twin.Body.Kernel.check.Checker.telescope.i1542469857.LeapRefinement.Host.Twin.Bodies.L030_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i1964314269.LeapRefinement.Host.Twin.Bodies.L030_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.recursor_rules_preserve_types.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    p.1.en.aborted = false → ∀ value, out.1 = .Ok value → ClearRun start finish out.2.en
  apply Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e) q (.Ok v, ck') rest run
    ready v rfl
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start out finish step live value success
  rcases out with ⟨r, final⟩
  change r = .Ok value at success
  subst r
  dsimp only at step ⊢
  obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨nv, mid, view, step⟩ := bind_body_ok step
  have front : ClearRun start mid c0.en := quiet_clear view live (by reads_within)
  cases nv with
  | Pi a b =>
    dsimp only at step
    obtain ⟨⟨_, t1⟩, after, sub, step⟩ := bind_body_ok step
    have before : ClearRun start after c0.en := front.thenRun (quiet_clear sub live (by reads_within))
    obtain ⟨cbOut, mid2, cbWrap, step⟩ := MBody.evalWith_bind_ok step
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨cbOut', mid2', cbRun, cbFin⟩ := bind_body_ok cbWrap
    rcases cbOut' with ⟨r1', c1', nxt1'⟩
    obtain ⟨cbRet, rfl⟩ := MBody.evalWith_lift_ok cbFin
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective cbRet).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    have post : ClearRun start mid2 c1.en := before.thenRun (recursor_rules_cb_clear (run := cbRun) (by exact before.1))
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok step).1)).1
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at step
        obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
        cases Result.ok_injective eq
        exact post.thenRun (quiet_clear tail post.1 (by reads_within))
      | some _ =>
        dsimp only at step
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        exact post.thenRun (ih () _ _ (.Ok value, final) finish (MBody.evalWith_call_ok step) post.1
          value rfl)
  | _ =>
    dsimp only at step
    obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective eq
    exact front.thenRun (quiet_clear tail live (by reads_within))

/-- The field telescope of `whnf_fields` never polls and keeps the checker ready. -/
theorem checker_telescope_whnf_fields_success_control
    {q rest used : Cursor pureSignature} {ck ck' : check.Checker} {e : U32}
    {cl : inductive.whnf_fields.closure} {v : alloc.vec.Vec U32 × U32}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i2205706723.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i2205706723.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
        .ok ((.Ok v, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  suffices clear : ClearRun q rest ck'.en by
    obtain ⟨clean, pre, eq, quiet⟩ := clear
    rw [List.append_cancel_right (cut.symm.trans eq)]
    exact ⟨quiet, clean⟩
  rw [Twin.Body.Kernel.check.Checker.telescope.i2205706723.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i444183.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.whnf_fields.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    p.1.en.aborted = false → ∀ value, out.1 = .Ok value → ClearRun start finish out.2.en
  apply Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e) q (.Ok v, ck') rest run
    ready v rfl
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start out finish step live value success
  rcases out with ⟨r, final⟩
  change r = .Ok value at success
  subst r
  dsimp only at step ⊢
  obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨nv, mid, view, step⟩ := bind_body_ok step
  have front : ClearRun start mid c0.en := quiet_clear view live (by reads_within)
  cases nv with
  | Pi a b =>
    dsimp only at step
    obtain ⟨⟨_, t1⟩, after, sub, step⟩ := bind_body_ok step
    have before : ClearRun start after c0.en := front.thenRun (quiet_clear sub live (by reads_within))
    obtain ⟨cbOut, mid2, cbWrap, step⟩ := MBody.evalWith_bind_ok step
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨cbOut', mid2', cbRun, cbFin⟩ := bind_body_ok cbWrap
    rcases cbOut' with ⟨r1', c1', nxt1'⟩
    obtain ⟨cbRet, rfl⟩ := MBody.evalWith_lift_ok cbFin
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective cbRet).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    have post : ClearRun start mid2 c1.en := before.thenRun (whnf_fields_cb_clear (run := cbRun) (by exact before.1))
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok step).1)).1
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at step
        obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
        cases Result.ok_injective eq
        exact post.thenRun (quiet_clear tail post.1 (by reads_within))
      | some _ =>
        dsimp only at step
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        exact post.thenRun (ih () _ _ (.Ok value, final) finish (MBody.evalWith_call_ok step) post.1
          value rfl)
  | _ =>
    dsimp only at step
    obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective eq
    exact front.thenRun (quiet_clear tail live (by reads_within))

/-- A successful callback of `minor_premise` copies an opened value or polls only inside `checked_local`. -/
private theorem minor_premise_cb_clear {own : Option InputId} {q rest : Cursor pureSignature}
    {cl cl' : inductive.minor_premise.closure}
    {ck ck' : check.Checker} {idx : Usize} {a binder : U32} {opt : Option U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut cl (ck, idx, a, binder)).eval
      (Twin.Body.Kernel.inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut cl (ck, idx, a, binder)).entry q = .ok ((.Ok opt, ck', cl'), rest)) :
    ClearRun q rest ck'.en := by
  rw [Twin.Body.Kernel.inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  by_cases lt : idx < alloc.vec.Vec.len cl
  · obtain ⟨ret, rfl⟩ := body_lift_ok ((body_dite_pos lt).symm.trans run)
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact .nil _ _ ready
  · replace run := (body_dite_neg lt).symm.trans run
    obtain ⟨⟨_, _⟩, _, un, run⟩ := body_bind_ok run
    have plain := ctor_unannotated_clear ready un
    obtain ⟨⟨r, _⟩, _, loc, run⟩ := body_bind_ok run
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).1
    | Ok _ =>
      obtain ⟨pre, split⟩ := body_prefix _ _ loc
      have ctrl := checker_checked_local_success_control plain.1 (plain.legal legal) loc split
      obtain ⟨ret, rfl⟩ := body_lift_ok run
      cases Result.ok_injective ret
      exact plain.thenRun ⟨ctrl.2, pre, split, ctrl.1⟩

/-- The binder telescope of a minor premise polls only inside `checked_local` and keeps the checker ready on success. -/
theorem checker_telescope_minor_premise_success_control
    {own : Option InputId} {q rest used : Cursor pureSignature} {ck ck' : check.Checker} {e : U32}
    {opened : inductive.minor_premise.closure} {v : alloc.vec.Vec U32 × U32}
    (ready : ck.en.aborted = false) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L026_0 ck e opened).eval
      (Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L026_0 ck e opened).entry q =
        .ok ((.Ok v, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  suffices clear : ClearRun q rest ck'.en by
    obtain ⟨clean, pre, eq, quiet⟩ := clear
    rw [List.append_cancel_right (cut.symm.trans eq)]
    exact ⟨quiet, clean⟩
  rw [Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i2093396745.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.minor_premise.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    p.1.en.aborted = false → AllReplies (LegalReply pureClosures own) start →
      ∀ value, out.1 = .Ok value → ClearRun start finish out.2.en
  apply Body.mutual_spec (spec := spec) _ ?_ () (ck, opened, alloc.vec.Vec.new U32, e) q (.Ok v, ck') rest run
    ready legal v rfl
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls ih start out finish step live allowed value success
  rcases out with ⟨r, final⟩
  change r = .Ok value at success
  subst r
  dsimp only at step ⊢
  obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨nv, mid, view, step⟩ := bind_body_ok step
  have front : ClearRun start mid c0.en := quiet_clear view live (by reads_within)
  cases nv with
  | Pi a b =>
    dsimp only at step
    obtain ⟨⟨_, t1⟩, after, sub, step⟩ := bind_body_ok step
    have before : ClearRun start after c0.en := front.thenRun (quiet_clear sub live (by reads_within))
    obtain ⟨cbOut, mid2, cbWrap, step⟩ := MBody.evalWith_bind_ok step
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨cbOut', mid2', cbRun, cbFin⟩ := bind_body_ok cbWrap
    rcases cbOut' with ⟨r1', c1', nxt1'⟩
    obtain ⟨cbRet, rfl⟩ := MBody.evalWith_lift_ok cbFin
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective cbRet).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok step).1)).1
    | Ok opt =>
      have post : ClearRun start mid2 c1.en :=
        before.thenRun (minor_premise_cb_clear (run := cbRun) (by exact before.1) (before.legal allowed))
      cases opt with
      | none =>
        dsimp only at step
        obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
        cases Result.ok_injective eq
        exact post.thenRun (quiet_clear tail post.1 (by reads_within))
      | some _ =>
        dsimp only at step
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        exact post.thenRun (ih () _ _ (.Ok value, final) finish (MBody.evalWith_call_ok step) post.1 (post.legal allowed)
          value rfl)
  | _ =>
    dsimp only at step
    obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective eq
    exact front.thenRun (quiet_clear tail live (by reads_within))

/-- The argument telescope of `RecursorApp::check_rule` never polls and keeps the checker ready. -/
theorem checker_telescope_check_rule_success_control
    {q rest used : Cursor pureSignature} {ck ck' : check.Checker} {e : U32}
    {cl : inductive.RecursorApp.check_rule.closure} {v : alloc.vec.Vec U32 × U32}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i3487728966.LeapRefinement.Host.Twin.Bodies.L028_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i3487728966.LeapRefinement.Host.Twin.Bodies.L028_0 ck e cl).entry q =
        .ok ((.Ok v, ck'), rest))
    (cut : q = used ++ rest) : AllFalsePolls used ∧ ck'.en.aborted = false := by
  suffices clear : ClearRun q rest ck'.en by
    obtain ⟨clean, pre, eq, quiet⟩ := clear
    rw [List.append_cancel_right (cut.symm.trans eq)]
    exact ⟨quiet, clean⟩
  rw [Twin.Body.Kernel.check.Checker.telescope.i3487728966.LeapRefinement.Host.Twin.Bodies.L028_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i2911446506.LeapRefinement.Host.Twin.Bodies.L028_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.RecursorApp.check_rule.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) :=
    p.1.en.aborted = false → ∀ value, out.1 = .Ok value → ClearRun start finish out.2.en
  apply Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e) q (.Ok v, ck') rest run
    ready v rfl
  intro _ ⟨c0, ⟨args0, n0⟩, vals0, body0⟩ calls ih start out finish step live value success
  rcases out with ⟨r, final⟩
  change r = .Ok value at success
  subst r
  dsimp only at step ⊢
  obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨nv, mid, view, step⟩ := bind_body_ok step
  have front : ClearRun start mid c0.en := quiet_clear view live (by reads_within)
  cases nv with
  | Pi a b =>
    dsimp only at step
    obtain ⟨⟨_, t1⟩, after, sub, step⟩ := bind_body_ok step
    have before : ClearRun start after c0.en := front.thenRun (quiet_clear sub live (by reads_within))
    obtain ⟨cbOut, mid2, cbWrap, step⟩ := MBody.evalWith_bind_ok step
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨cbRet, rfl⟩ := MBody.evalWith_lift_ok cbWrap
    obtain ⟨x, hx, cbRet⟩ := bind_eq_ok cbRet
    unfold inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hx
    obtain ⟨_, _, hx⟩ := bind_eq_ok hx
    obtain ⟨_, _, hx⟩ := bind_eq_ok hx
    obtain ⟨_, _, hx⟩ := bind_eq_ok hx
    cases Result.ok_injective hx
    have keep := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective cbRet)).1).2
    subst keep
    have post := before
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok step).1)).1
    | Ok opt =>
      cases opt with
      | none =>
        dsimp only at step
        obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
        cases Result.ok_injective eq
        exact post.thenRun (quiet_clear tail post.1 (by reads_within))
      | some _ =>
        dsimp only at step
        obtain ⟨_, _, step⟩ := bind_lift_ok step
        exact post.thenRun (ih () _ _ (.Ok value, final) finish (MBody.evalWith_call_ok step) post.1
          value rfl)
  | _ =>
    dsimp only at step
    obtain ⟨⟨_, _⟩, _, tail, step⟩ := bind_body_ok step
    obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective eq
    exact front.thenRun (quiet_clear tail live (by reads_within))

end Layered.Stateful.EvalPollSim
