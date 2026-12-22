import Layered.Stateful.EvalPollSimArbitrary
import Layered.Stateful.EngineKeyFrame
import Layered.Stateful.EngineNamesCore
import Layered.Stateful.EvalPollSim
import Layered.Stateful.Flush
import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.Twin.Bodies.L015_1
import LeapRefinement.Host.Twin.Bodies.L016_2
import LeapRefinement.Host.Twin.Bodies.L017_1
import LeapRefinement.Host.Twin.Bodies.L018_1
import LeapRefinement.Transfer.Twin.NbeViewImpl

/-!
# Step 4 Worker Pre-Verdict Physical Run Theorems (`EvalPollSimWorkerSpecs`)

Public theorem heads and run-bound helper for the eight pre-verdict `nbe.Engine`
calls made by `WorkerTypedP`, `nbe.diagnostic.exception_loop0`, and `Checker.reduce` through
`weak_head`. The M4 worker and query proofs apply these theorems directly.

1. `nbe.Engine.eval` (`engine_eval_worker_phys_runP` — expression bound recovered from the run)
2. `nbe.Engine.infer` (`engine_infer_worker_phys_runP`)
3. `nbe.Engine.conv_types` (`engine_conv_types_worker_phys_runP` — not `defeq`)
4. `nbe.Engine.quote` (`engine_quote_worker_phys_runP` in `WorkerVerdictPhysP` — `TermsPrefix`,
   `scope.strs` preserved, quoted expression bound on `.Ok`)
5. `nbe.Engine.check_telescope` (`engine_check_telescope_worker_phys_runP` in `WorkerPhysWiringP`)
6. `nbe.Engine.check_value` (`engine_check_value_worker_phys_runP` in `WorkerPhysWiringP`)
7. `nbe.Engine.ty_value` (`engine_ty_value_worker_phys_runP` — split `.Value` identity vs `.Term`
   delegating directly to `engine_eval_worker_phys_runP`)
8. `nbe.Engine.whnf` (`engine_whnf_worker_phys_runP` — weak-head reduction for `Checker.reduce`)

Design invariants:
- **Interner-free worker names (`WorkerEngineNamesOK`)**: mirrors `EngineNamesOK`
  except `keys : FlushNameKeysOK en.env` (`Flush.lean:23-34`) in place of `NameKeysOK en.env`,
  because checking snapshots leave `name_intern` empty. Signed `EnginePhysRunPost` is preserved
  unchanged alongside the interner-free implication, `EvalTransferWF en'`, and `NamesKey.of en' = NamesKey.of en`.
- **No blanket `nbe.V` slot bound on `.Ok`**: `eval` of `Sort 0` returns `s.prop_val` without a
  `vals` bounds check (`nbe.rs:3152-3154`) and `lookup` returns `node.value` (`nbe.rs:1511`).
  Value/environment handle bounds come from `Inv` + `ReadsVal`/`EnvRep` on the same `WorkerTypedP` subrun.
- **No `ErrorImportP` / `ErrorPhysOK` / `TermStringsUtf8` coupling**: `quote` preserves `scope.strs`,
  and the caller composes `ErrorImportP.error_attach_phys_frameP` across `nbe.diagnostic.verdict`.
- **Unconditional on `.Ok`/`.Err` with no `AllFalsePolls`**: each theorem holds on any returning run
  over a legal cursor `used` (covering both normal and cancelled exits).
- **Direct theorem heads (no `…Spec` hypothesis passing)**: callers apply these
  eight theorems directly so the proof audit tracks the open supplier dependency.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check Layered.Nbe.Physical
open Layered.Stateful Layered.Stateful.EvalPollSim

namespace Layered.Stateful.EvalPollSim

/-! ### 1. Interner-free worker names invariant and shared postcondition -/

/-- Interner-free physical name-boundedness for a worker checking snapshot (`FlushNameKeysOK`
instead of `NameKeysOK`, since `env.Environment.snapshot_for_checking` leaves `name_intern` empty).
Covers `TermNamesIn` (all nodes and `t.u.levels`), `StoreNamesOK` (including `lvlNames` and
`valNames`), `EnvRows`, `EnvNamesIn`, `FlushNameKeysOK`, `KnownNamesIn`, `ContextNamesIn`,
`params`, and `failureNames`. -/
structure WorkerEngineNamesOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  tNames       : TermNamesIn en.t en.env.names
  storeNames   : StoreNamesOK en.s en.env.names
  envRows      : EnvRows en.env rows
  envNames     : EnvNamesIn rows (arenaLen en.env.names)
  keys         : FlushNameKeysOK en.env
  known        : KnownNamesIn en.known en.env.names
  ctxNames     : ContextNamesIn en.context en.env.names
  params       : ∀ p ∈ en.params.val, p.val < arenaLen en.env.names
  failureNames : ∀ f, en.failure = some f → FailureNamesOK f en.env.names

/-- Full `EngineNamesOK` immediately implies the interner-free `WorkerEngineNamesOK`. -/
theorem EngineNamesOK.toWorker {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (h : EngineNamesOK rows en) : WorkerEngineNamesOK rows en where
  tNames       := h.tNames
  storeNames   := h.storeNames
  envRows      := h.envRows
  envNames     := h.envNames
  keys         := Layered.Stateful.NameKeysOK.flush h.keys
  known        := h.known
  ctxNames     := h.ctxNames
  params       := h.params
  failureNames := h.failureNames

/-- Shared both-exit postcondition for the eight pre-verdict worker physical run frames:
keeps signed `EnginePhysRunPost` unchanged and adds the interner-free `WorkerEngineNamesOK`
implication, `EvalTransferWF en'`, and `NamesKey.of en' = NamesKey.of en`. -/
def WorkerEnginePhysRunPost (rows : U32 → Option env.Decl) (en en' : nbe.Engine) : Prop :=
  EnginePhysRunPost rows en en' ∧
  (WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en') ∧
  EvalTransferWF en' ∧
  NamesKey.of en' = NamesKey.of en

/-! ### 2. Proved run-form expression bound supplier for `eval` -/

/-- A returning run of `nbe.Engine.eval en env1 e` on a legal cursor reads the packed node for `e`
before polling. The node read gives the expression bound on both success and failure. -/
theorem engine_eval_bound_of_run {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry q = .ok ((res, en'), rest)) :
    e.val < termLen en.t.scope := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.eq_body] at hrun
  obtain ⟨calls, _, hstep⟩ := Body.mutual_local_run _ hrun
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.member (en, env1, e)).evalWith calls
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.member (en, env1, e)).entry q =
    .ok ((res, en'), rest) at hstep
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.member at hstep
  obtain ⟨view, hview, hstep⟩ := bind_lift_ok hstep
  obtain ⟨pn, _, hpn, _⟩ := bind_body_ok hstep
  have hv := nbe.Engine.view.phys_kept en.t en view hview hp.terms hp.keeps
  have hsrc := Leap.Host.Transfer.nbe.View.impl.packed_src
    (hv.1 ▸ hp.terms.store.terms.store.packed) hleg hpn
  exact hp.terms.store.terms.store.packed.some_lt (view_packed_cell hsrc hv hp.terms)

/-! ### 3. Pre-verdict worker physical run theorems -/

section WorkerSteps
open Layered.Stateful.EvalPollSim.WF
open Layered.Stateful.EvalPollSim.L014
open Leap.Host.Twin.Body.Kernel.nbe
open Lean Meta Elab Term

-- Use the generated source frame's input and output predicates on the Twin tuple.
-- The Twin run supplies the execution evidence. A source evaluation equation would
-- exclude arbitrary poll replies, so retain only the obligations following it.
private meta def workerPredicate (owner kind : Name) (x out : Expr) : MetaM Expr := do
  let src := owner.replacePrefix `Leap.Host.Twin.Body.Kernel `Kernel
  let getter := `Proof.Core ++ src.replacePrefix `Kernel.nbe.Engine .anonymous
  let some pred := (← getConstInfo (getter ++ kind)).value? | throwError "expected {kind} for {getter}"
  let fn := mkApp (mkConst getter) (mkConst ``Proof.Core.functions)
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  let args ← unpackTuple x arity
  let frame := pred.bindingBody!.instantiate1 (mkConst ``Proof.Core.functions)
  withLocalDeclD frame.bindingName! frame.bindingDomain! fun context => do
    let mut body := frame.bindingBody!.instantiate1 context
    for arg in args.push out do
      unless body.isForall && (← isDefEq body.bindingDomain! (← inferType arg)) do
        throwError "unexpected argument in {getter} {kind}: {arg}"
      body := body.bindingBody!.instantiate1 arg
    unless body.isForall && body.bindingDomain!.isAppOf ``Eq && !body.bindingBody!.hasLooseBVars do
      throwError "expected equation followed by frame for {getter}"
    mkForallFVars #[context] body.bindingBody!

local elab "worker_table " kind:ident : term => do
  let fin ← l014MemberIndex
  let m ← withLocalDeclD `i fin fun i => do
    mkArrow (mkApp (mkConst ``In) i) (← mkArrow (mkApp (mkConst ``Out) i) (mkSort .zero))
      >>= fun body => mkLambdaFVars #[i] body
  buildMemberTable m fun owner => do
    let idx := Lean.mkConst (owner ++ `index)
    withLocalDeclD `x (← whnf (mkApp (mkConst ``In) idx)) fun x => do
    withLocalDeclD `out (← whnf (mkApp (mkConst ``Out) idx)) fun out => do
      mkLambdaFVars #[x, out] (← workerPredicate owner kind.getId x out)

private def workerPhys : (i : _) → In i → Out i → Prop := worker_table phys_frame
private def workerNames : (i : _) → In i → Out i → Prop := worker_table names_frame
private def workerKey : (i : _) → In i → Out i → Prop := worker_table key_frame

open ArbL014 RecL014

-- Prefix consumption and the fixed fields let the next call use the actual suffix.
-- The three implications preserve term handles, name bounds and the name key.
private def workerSpec (own : Option InputId) (t : term.Terms) (e : env.Environment) (c : synthetic.Context)
    (i : _) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ pre, q = pre ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q → L014InTEUC t e c i x →
      L014OutTEUC t e c i w ∧ workerPhys i x w ∧ workerNames i x w ∧ workerKey i x w)

private theorem worker_step {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {i : _} {x : In i}
    (teuc : MBodySpec (L014TEUCSpec own t e c) (L014TEUCSpec own t e c i x) (members i x))
    (step : MBodySpec (workerSpec own t e c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → L014InTEUC t e c i x →
        workerPhys i x out ∧ workerNames i x out ∧ workerKey i x out) (members i x)) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c i x) (members i x) := by
  intro calls ih q out rest run
  have post := teuc calls
    (fun j y a w b call => ⟨(ih j y a w b call).1, fun l r => ((ih j y a w b call).2 l r).1⟩)
    q out rest run
  exact ⟨post.1, fun l r => ⟨post.2 l r, step calls ih q out rest run l r⟩⟩

open Lean Elab Tactic Meta in
/-- Replace hypothesis `h`, a member-table predicate at a literal member index, by the table's entry at that index,
read off the table rather than found by unfolding it through `isDefEq` (the kernel checks the finished proof). -/
local elab "member_entry " h:ident : tactic => withMainContext do
  let fv ← getFVarId h
  let ty ← reduceMemberTable (← instantiateMVars (← fv.getType))
  replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq fv ty]

open Lean Elab Tactic Meta in
/-- The goal, a member-table predicate at a literal member index, replaced by the table's entry at that index, read off
the table rather than found by unfolding it through `isDefEq` (the kernel checks the finished proof). -/
local elab "member_entry_goal" : tactic => withMainContext do
  let goal ← getMainGoal
  replaceMainGoal [← goal.replaceTargetDefEq (← reduceMemberTable (← instantiateMVars (← goal.getType)))]

local macro "return_worker " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    have child := ($ih _ _ _ _ _ (MBody.evalWith_call_ok $run)).2 $legal
    have post := child (by
      repeat' first | exact $ready.1 | exact $ready.1.2.1 | exact $ready.1.2.2.1 | exact trivial | constructor)
    refine ⟨?_, ?_, ?_⟩
    · first | exact fun t ht h => post.2.1 t ht h
            | exact fun t ht h _ => post.2.1 t ht h
    · first | exact fun c ht hk h => post.2.2.1 c ht hk h
            | exact fun c ht hk h => post.2.2.1 c ht hk h h.2.1
    · first | exact fun k h => post.2.2.2 k h
            | exact fun k h => post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)))

local macro "worker_member " fn:ident " (" args:ident,* ") " ih:ident legal:ident ready:ident run:ident
    " => " body:tacticSeq : command => do
  let idx := mkIdent (fn.getId ++ `index)
  let mem := mkIdent (fn.getId ++ `member)
  let step := mkIdent (`Worker ++ fn.getId)
  let frame := mkIdent (`ArbL014.Teuc ++ fn.getId)
  `(private theorem $step (own : Option InputId) (t : term.Terms) (e : env.Environment)
      (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In $idx) :
      MBodySpec (workerSpec own t e c) (workerSpec own t e c $idx x) (members $idx x) := by
    apply worker_step ($frame own t e c hst x)
    intro calls $ih q out rest $run $legal $ready
    rcases x with ⟨$[$args],*⟩
    rw [show members $idx = $mem from member_eq% $idx] at $run:ident
    unfold $mem at $run:ident
    ($body:tacticSeq))

worker_member Engine.eval_let (en, env1, value, body) ih legal ready run =>
  return_worker ih legal ready run

worker_member Engine.apply_many (en, f, args) ih legal ready run =>
  return_worker ih legal ready run

private theorem Worker.Engine.nat_from_whnf (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In Engine.nat_from_whnf.index) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c Engine.nat_from_whnf.index x)
      (members Engine.nat_from_whnf.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.nat_from_whnf own t e c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v⟩
  rw [show members Engine.nat_from_whnf.index = Engine.nat_from_whnf.member from
    member_eq% Engine.nat_from_whnf.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.nat_from_whnf.member at run
  obtain ⟨step, mid, loop, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ loop).2 legal
    ⟨ready.1, trivial, trivial, trivial, ready.1.2.1, ready.1.2.2.1⟩
  cases step with
  | inr step =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    rw [← Result.ok_injective finish]
    exact ⟨post.2.1, fun ctx ht hk h => post.2.2.1 ctx ht hk h h.2.1,
      fun k h => post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)⟩
  | inl step =>
    obtain ⟨en₁, _, _, pending, number⟩ := step
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases number with
    | some _ =>
      dsimp only [core.option.Option.is_none] at finish
      rw [← Result.ok_injective finish]
      exact ⟨fun t ht h => ⟨fun _ _ => trivial, (post.2.1 t ht h).1⟩,
        fun ctx ht hk h => ⟨fun _ _ => trivial, (post.2.2.1 ctx ht hk h h.2.1).1⟩,
        fun k h => ⟨trivial, (post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)).1⟩⟩
    | none =>
      dsimp only [core.option.Option.is_none] at finish
      obtain ⟨en₂, update, finish⟩ := bind_eq_ok finish
      rw [← Result.ok_injective finish]
      refine ⟨fun t ht h => ⟨fun _ _ => trivial, (nbe.Engine.nat_from_whnf_loop1.phys_kept t _ _ _ update ht
          (post.2.1 t ht h).1)⟩, fun ctx ht hk h => ⟨fun _ _ => trivial,
          (nbe.Engine.nat_from_whnf_loop1.names_kept ctx _ _ _ update ht hk (post.2.2.1 ctx ht hk h h.2.1).1)⟩,
        fun k h => ⟨trivial, (nbe.Engine.nat_from_whnf_loop1.key_kept k _ _ _ update
          (post.2.2.2 k h (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)).1)⟩⟩

worker_member Engine.eval_lam_args (en, env1, args, i, lenv, first, body) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  return_worker ih legal ready run

worker_member Engine.increment_operand (en, root, add, one) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  return_worker ih legal ready run

worker_member Engine.ty_value (en, ty) ih legal ready run =>
  cases ty with
  | Value _ =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  | Term _ _ => return_worker ih legal ready run

worker_member Engine.pi_domain (en, pi) ih legal ready run =>
  cases pi <;> return_worker ih legal ready run

local macro "quiet_worker " run:ident : tactic =>
  `(tactic| (
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok $run
    cases Result.ok_injective finish
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩))

worker_member Engine.conv_types (en, left, right) ih legal ready run =>
  obtain ⟨equal, _, run⟩ := bind_lift_ok run
  by_cases same : equal = true
  · replace run := (evalWith_dite_pos same).symm.trans run
    quiet_worker run
  · replace run := (evalWith_dite_neg same).symm.trans run
    return_worker ih legal ready run

worker_member Engine.infer_for_conv (en, v) ih legal ready run =>
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
  cases r <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1 <;>
    exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h).2⟩,
      fun c ht hk h => ⟨trivial, (post.2.2.1 c ht hk h).2⟩,
      fun k h => ⟨trivial, (post.2.2.2 k h).2⟩⟩

worker_member Engine.apply_spine (en, v, sp) ih legal ready run =>
  by_cases empty : sp = 0#u32
  · replace run := (evalWith_dite_pos empty).symm.trans run
    quiet_worker run
  · replace run := (evalWith_dite_neg empty).symm.trans run
    iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
    return_worker ih legal ready run

worker_member Engine.eval_under_args (en, env1, args, body) ih legal ready run =>
  obtain ⟨⟨r, next, _, _⟩, mid, step, run⟩ := bind_call_ok run
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective finish
  have p := (ih _ _ _ _ _ step).2 legal ⟨ready.1, trivial, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => ⟨(p.2.1 t ht h).1, (p.2.1 t ht h).2.1⟩,
    fun c ht hk h => ⟨(p.2.2.1 c ht hk h).1, (p.2.2.1 c ht hk h).2.1⟩,
    fun k h => ⟨(p.2.2.2 k h).1, (p.2.2.2 k h).2.1⟩⟩

worker_member Engine.as_nat (en, v) ih legal ready run =>
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have first := ih _ _ _ _ _ step
  have p := first.2 legal ready
  cases r with
  | Err _ =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact ⟨fun t ht h => ⟨trivial, (p.2.1 t ht h).2⟩,
      fun c ht hk h => ⟨trivial, (p.2.2.1 c ht hk h).2⟩,
      fun k h => ⟨trivial, (p.2.2.2 k h).2⟩⟩
  | Ok _ =>
    obtain ⟨pre, cut⟩ := first.1
    have second := ih _ _ _ _ _ (MBody.evalWith_call_ok run)
    have s := second.2 (allReplies_suffix (cut ▸ legal)) ⟨p.1.2, trivial⟩
    exact ⟨fun t ht h => s.2.1 t ht (p.2.1 t ht h).2,
      fun c ht hk h => s.2.2.1 c ht hk (p.2.2.1 c ht hk h).2,
      fun k h => s.2.2.2 k (p.2.2.2 k h).2⟩

worker_member Engine.conv_inner (en, x, y, eager, owned, visited) ih legal ready run =>
  return_worker ih legal ready run

worker_member Engine.whnf_walk_inner (en, v, scanning, owned, trail) ih legal ready run =>
  return_worker ih legal ready run

private theorem Worker.Engine.conv (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In Engine.conv.index) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c Engine.conv.index x)
      (members Engine.conv.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv own t e c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, a, b⟩
  rw [show members Engine.conv.index = Engine.conv.member from
    member_eq% Engine.conv.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.conv.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨res, current, owned, saved⟩, mid, loop, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ loop).2 legal ⟨ready.1, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
  cases owned
  case true =>
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    refine ⟨fun t ht h => ?_, fun ctx ht hk h => ?_, fun k h => ?_⟩
    · have kept := post.2.1 t ht h
      exact nbe.region.Engine.exit_conv_region.phys_kept t _ _ _ _ _ finish ht kept.2.1 kept.1
    · have kept := post.2.2.1 ctx ht hk h
      exact nbe.region.Engine.exit_conv_region.names_kept ctx _ _ _ _ _ finish ht hk kept.2.1 kept.1
    · exact nbe.region.Engine.exit_conv_region.key_kept k _ _ _ _ _ finish (post.2.2.2 k h).2.1
  cases res
  case Err =>
    rw [← Result.ok_injective finish]
    exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h).2.1⟩,
      fun ctx ht hk h => ⟨trivial, (post.2.2.1 ctx ht hk h).2.1⟩,
      fun k h => ⟨trivial, (post.2.2.2 k h).2.1⟩⟩
  obtain ⟨_, _, finish⟩ := bind_eq_ok finish
  obtain ⟨_, update, finish⟩ := bind_eq_ok finish
  rw [← Result.ok_injective finish]
  exact ⟨fun t ht h => ⟨trivial, nbe.Engine.conv_loop.phys_kept t _ _ _ _ _ update ht
      (post.2.1 t ht h).2.1⟩,
    fun ctx ht hk h => ⟨trivial, nbe.Engine.conv_loop.names_kept ctx _ _ _ _ _ update ht hk
      (post.2.2.1 ctx ht hk h).2.1⟩,
    fun k h => ⟨trivial, nbe.Engine.conv_loop.key_kept k _ _ _ _ _ update (post.2.2.2 k h).2.1⟩⟩

private theorem Worker.Engine.whnf_walk (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In Engine.whnf_walk.index) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c Engine.whnf_walk.index x)
      (members Engine.whnf_walk.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.whnf_walk own t e c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v, b⟩
  rw [show members Engine.whnf_walk.index = Engine.whnf_walk.member from
    member_eq% Engine.whnf_walk.index] at run
  unfold Twin.Body.Kernel.nbe.Engine.whnf_walk.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨res, current, owned, saved⟩, mid, loop, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ loop).2 legal ⟨ready.1, trivial, trivial, trivial, trivial⟩
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
  cases owned
  case true =>
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    refine ⟨fun t ht h => ?_, fun ctx ht hk h => ?_, fun k h => ?_⟩
    · have kept := post.2.1 t ht h
      exact nbe.region.Engine.exit_whnf_region.phys_kept t _ _ _ _ finish ht kept.2.1 kept.1
    · have kept := post.2.2.1 ctx ht hk h
      exact nbe.region.Engine.exit_whnf_region.names_kept ctx _ _ _ _ finish ht hk kept.2.1 kept.1
    · exact nbe.region.Engine.exit_whnf_region.key_kept k _ _ _ _ finish (post.2.2.2 k h).2.1
  cases res
  case Err =>
    rw [← Result.ok_injective finish]
    exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h).2.1⟩,
      fun ctx ht hk h => ⟨trivial, (post.2.2.1 ctx ht hk h).2.1⟩,
      fun k h => ⟨trivial, (post.2.2.2 k h).2.1⟩⟩
  cases b
  case true =>
    rw [← Result.ok_injective finish]
    exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h).2.1⟩,
      fun ctx ht hk h => ⟨trivial, (post.2.2.1 ctx ht hk h).2.1⟩,
      fun k h => ⟨trivial, (post.2.2.2 k h).2.1⟩⟩
  obtain ⟨_, _, finish⟩ := bind_eq_ok finish
  obtain ⟨_, stamp, finish⟩ := bind_eq_ok finish
  have phys := fun t ht h => nbe.Engine.whnf_walk_loop0.phys_kept t _ _ _ _ stamp ht (post.2.1 t ht h).2.1
  have names := fun ctx ht hk h => nbe.Engine.whnf_walk_loop0.names_kept ctx _ _ _ _ stamp ht hk
    (post.2.2.1 ctx ht hk h).2.1
  have key := fun k h => nbe.Engine.whnf_walk_loop0.key_kept k _ _ _ _ stamp (post.2.2.2 k h).2.1
  split at finish
  · obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    split at finish
    · iterate 2 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      obtain ⟨_, update, finish⟩ := bind_eq_ok finish
      rw [← Result.ok_injective finish]
      exact ⟨fun t ht h => ⟨trivial, nbe.Engine.whnf_walk_loop1.phys_kept t _ _ _ update ht (phys t ht h)⟩,
        fun ctx ht hk h => ⟨trivial, nbe.Engine.whnf_walk_loop1.names_kept ctx _ _ _ update ht hk (names ctx ht hk h)⟩,
        fun k h => ⟨trivial, nbe.Engine.whnf_walk_loop1.key_kept k _ _ _ update (key k h)⟩⟩
    rw [← Result.ok_injective finish]
    exact ⟨fun t ht h => ⟨trivial, phys t ht h⟩, fun ctx ht hk h => ⟨trivial, names ctx ht hk h⟩,
      fun k h => ⟨trivial, key k h⟩⟩
  rw [← Result.ok_injective finish]
  exact ⟨fun t ht h => ⟨trivial, phys t ht h⟩, fun ctx ht hk h => ⟨trivial, names ctx ht hk h⟩,
    fun k h => ⟨trivial, key k h⟩⟩

private def whnfFrames (en : nbe.Engine) (v : nbe.V) (out : Out Engine.whnf.index) : Prop :=
  workerPhys Engine.whnf.index (en, v) out ∧ workerNames Engine.whnf.index (en, v) out ∧ workerKey Engine.whnf.index (en, v) out

private theorem quietFrames (en : nbe.Engine) (v : nbe.V) (r : nbe.V) :
    whnfFrames en v (.Ok r, en) :=
  ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩

private theorem whnf_walkFrames {en next : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (p : workerPhys Engine.whnf_walk.index ({ en with in_whnf := true }, v, false) (r, next) ∧
      workerNames Engine.whnf_walk.index ({ en with in_whnf := true }, v, false) (r, next) ∧
      workerKey Engine.whnf_walk.index ({ en with in_whnf := true }, v, false) (r, next)) :
    whnfFrames en v (r, { next with in_whnf := false }) :=
  ⟨fun t ht h => p.1 t ht h, fun c ht hk h => p.2.1 c ht hk h, fun k h => p.2.2 k h⟩

private theorem observe_whnfFrames {en next : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    {n : U32} {size : Usize} (p : workerPhys Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) (r, next) ∧
      workerNames Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) (r, next) ∧
      workerKey Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) (r, next)) :
    whnfFrames en v (r, { next with in_whnf := false }) :=
  ⟨fun t ht h => p.1 t ht h, fun c ht hk h => p.2.1 c ht hk h, fun k h => p.2.2 k h⟩

private theorem nestedPost {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {q rest : Cursor pureSignature} {en : nbe.Engine} {v : nbe.V}
    {out : Out Engine.whnf.index}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t e c Engine.whnf.index (en, v))
    (post : workerSpec own t e c Engine.whnf_walk.index (en, v, false) q out rest) :
    whnfFrames en v out := by
  have p := (post.2 legal ⟨ready.1, ready.2, trivial⟩).2
  exact ⟨fun t ht h => p.1 t ht h, fun c ht hk h => p.2.1 c ht hk h, fun k h => p.2.2 k h⟩

private theorem walkPost {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {q rest : Cursor pureSignature} {en : nbe.Engine} {v : nbe.V}
    {r : core.result.Result nbe.V nbe.Fail} {next : nbe.Engine}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t e c Engine.whnf.index (en, v))
    (post : workerSpec own t e c Engine.whnf_walk.index ({ en with in_whnf := true }, v, false) q (r, next) rest) :
    whnfFrames en v (r, { next with in_whnf := false }) := by
  have p := (post.2 legal ⟨ready.1, ready.2, trivial⟩).2
  exact whnf_walkFrames p

private theorem observePost {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {q rest : Cursor pureSignature} {en : nbe.Engine} {v : nbe.V}
    {r : core.result.Result nbe.V nbe.Fail} {next : nbe.Engine} {n : U32} {size : Usize}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t e c Engine.whnf.index (en, v))
    (post : workerSpec own t e c Engine.observe_whnf.index ({ en with in_whnf := true }, v, n, size) q (r, next) rest) :
    whnfFrames en v (r, { next with in_whnf := false }) := by
  have p := (post.2 legal ⟨ready.1, trivial, trivial, trivial⟩).2
  exact observe_whnfFrames p

private theorem Worker.Engine.whnf (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (x : In Engine.whnf.index) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c Engine.whnf.index x)
      (members Engine.whnf.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.whnf own t e c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.whnf.index = Engine.whnf.member from
    member_eq% Engine.whnf.index] at run
  rcases x with ⟨en, v⟩
  change whnfFrames en v out
  unfold Engine.whnf.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨neutral, _, run⟩ := bind_lift_ok run
  cases neutral with
  | false =>
    obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective finish
    exact quietFrames _ _ _
  | true =>
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    cases cached
    case some =>
      obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective finish
      exact quietFrames _ _ _
    by_cases nested : en.in_whnf = true
    · exact nestedPost legal ready (ih Engine.whnf_walk.index (en, v, false) q out rest
        (MBody.evalWith_call_ok ((evalWith_dite_pos nested).symm.trans run)))
    replace run := (evalWith_dite_neg nested).symm.trans run
    let active := { en with in_whnf := true }
    let walk : MBody pureSignature _ In Out (Out Engine.whnf.index) :=
      (MBody.call Engine.whnf_walk.index (active, v, false)).bind fun pair =>
        MBody.lift (Result.ok (pair.1, { pair.2 with in_whnf := false }))
    have walked : walk.evalWith calls walk.entry q = .ok (out, rest) →
        whnfFrames en v out := by
      intro h
      unfold walk at h
      obtain ⟨⟨r, next⟩, mid, step, h⟩ := bind_call_ok h
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective finish
      exact walkPost legal ready (ih Engine.whnf_walk.index (active, v, false) q (r, next) rest step)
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
          exact observePost legal ready (ih Engine.observe_whnf.index (active, v, n, alloc.vec.Vec.len en.s.vals)
            q (r, next) rest step)
        | _ => exact walked run
      | _ => exact walked run
    | _ => exact walked run

-- The full and checking-snapshot key invariants each travel with the unchanged
-- environment. The name induction itself only needs their shared bounds.
theorem worker_fixed_post {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (teuc : TEUCFrame.holds en.t en.env en.context en')
    (key : NamesKey.of en' = NamesKey.of en)
    (phys : KeepsPhys.keeps en.t en')
    (names : NamesKeyOK rows en.t (NamesKey.of en) →
      EngineNamesIn ⟨en.t, NamesKey.of en, rows⟩ en →
      EngineNamesIn ⟨en.t, NamesKey.of en, rows⟩ en') :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  have frame := engineStepFrame_of_teuc teuc
  have workers : WorkerEngineNamesOK rows en → WorkerEngineNamesOK rows en' := by
    intro w
    have bounds : NamesKeyOK rows en.t (NamesKey.of en) :=
      ⟨w.tNames, w.envRows, w.envNames, w.known, w.ctxNames, w.params⟩
    have next := names bounds ⟨rfl, rfl, hp.frozen.1, hp.frozen.2, w.storeNames.toIn, w.failureNames⟩
    have carried : NamesKeyOK rows en'.t (NamesKey.of en') := by rw [teuc.1, key]; exact bounds
    have core : EngineNamesCore (NamesKey.of en') en' := by rw [key]; exact next.core key
    exact ⟨carried.terms, core.2.2.2.2.1, carried.envRows, carried.envNames, frame.1.symm ▸ w.keys,
      carried.known, carried.context, carried.params, core.2.2.2.2.2⟩
  refine ⟨⟨⟨EngineTermsPhysOK.of_keeps hp.terms phys, frame.2.2, frame.1, frame.2.1, ?_⟩,
    workers, evalTransferWF_of_teuc (WF.EvalTransferWF.toStatic wf) teuc, key⟩, teuc.1⟩
  intro full
  have w := workers (EngineNamesOK.toWorker full)
  exact ⟨w.tNames, w.storeNames, w.envRows, w.envNames, frame.1.symm ▸ full.keys,
    w.known, w.ctxNames, w.params, w.failureNames⟩

local macro "forward_capture " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    have p := ($ih _ _ _ _ _ (MBody.evalWith_call_ok $run)).2 $legal (by
      repeat' first | exact ($ready).2 | exact trivial | constructor)
    refine ⟨?_, ?_, fun k h => p.2.2.2 k h⟩
    · first | exact fun t ht h => p.2.1 t ht h
            | exact fun t ht cap h => p.2.1 t ht h cap
            | exact fun t ht cap h => p.2.1 t ht h cap.2 cap.1
    · first | exact fun c ht hk h => p.2.2.1 c ht hk h
            | exact fun c ht hk cap h => p.2.2.1 c ht hk h cap))

worker_member Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member Engine.conv_inner.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultStepFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

worker_member reduction.Engine.scoped_eval.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once
    (capture, en) ih legal ready run =>
  forward_capture ih legal ready run

local macro "worker_array_done " more:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg $more).symm.trans $run)
    first
    | obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      obtain ⟨⟨_, _⟩, head, finish⟩ := bind_eq_ok finish
    | obtain ⟨⟨_, _⟩, head, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact ⟨fun t ht h => ⟨trivial, (nbe.Engine.neutral_apply_head.phys_kept t _ _ _ _ head ht h).2⟩,
      fun c ht hk h hn => ⟨trivial, (nbe.Engine.neutral_apply_head.names_kept c _ _ _ _ head ht hk h hn).2⟩,
      fun k h => ⟨trivial, (nbe.Engine.neutral_apply_head.key_kept k _ _ _ _ head h).2⟩⟩))

local macro "worker_array_tail " ih:ident legal:ident start:ident post:ident run:ident : tactic =>
  `(tactic| (
    have p₀ := $post
    obtain ⟨_, cut⟩ := ($start).1
    obtain ⟨_, _, run⟩ := bind_lift_ok $run
    try obtain ⟨_, _, run⟩ := bind_lift_ok run
    have tail := $ih _ _ _ _ _ (MBody.evalWith_call_ok run)
    have s := tail.2 (allReplies_suffix (cut ▸ $legal))
      (by repeat' first | exact p₀.1.2 | exact trivial | constructor)
    exact ⟨fun t ht h => s.2.1 t ht (p₀.2.1 t ht h).2,
      fun c ht hk h hn => s.2.2.1 c ht hk (p₀.2.2.1 c ht hk h).2 hn,
      fun k h => s.2.2.2 k (p₀.2.2.2 k h).2⟩))

local macro "worker_array " i:ident ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    by_cases more : $i > 0#usize
    · replace run₀ := (evalWith_dite_pos more).symm.trans $run
      obtain ⟨_, _, run⟩ := bind_lift_ok run₀
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
      have first := $ih _ _ _ _ _ step
      have p := first.2 $legal ⟨($ready).1, trivial, trivial⟩
      cases r with
      | Err _ =>
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact ⟨fun t ht h => p.2.1 t ht h, fun c ht hk h _ => p.2.2.1 c ht hk h,
          fun k h => p.2.2.2 k h⟩
      | Ok _ =>
        worker_array_tail $ih $legal first p run
    · worker_array_done more $run))

worker_member Engine.eval_app_loop0 (en, env1, args, h, i, buf, k) ih legal ready run =>
  worker_array i ih legal ready run

worker_member Engine.eval_app_loop1 (en, env1, args, h, i, buf, k) ih legal ready run =>
  worker_array i ih legal ready run

worker_member Engine.eval_app_loop2 (en, env1, args, h, i, buf) ih legal ready run =>
  worker_array i ih legal ready run

local macro "worker_writeback " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨r, cap, _, _, back⟩, _, step, finish⟩ := bind_call_ok $run
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    have post := ($ih _ _ _ _ _ step).2 $legal (by
      repeat' first | exact ($ready).1 | exact trivial | constructor)
    refine ⟨?_, ?_, ?_⟩
    · intro t ht h
      have p := post.2.1 t ht h
      exact ⟨p.1, p.2.2.2.2 cap p.2.1⟩
    · intro c ht hk h
      have p := post.2.2.1 c ht hk h
      exact ⟨p.1, p.2.2.2.2 cap p.2.1⟩
    · intro k h
      have p := post.2.2.2 k h
      exact ⟨p.1, p.2.2.2.2 cap p.2.1⟩))

worker_member Engine.conv_pis (en, left, right) ih legal ready run =>
  worker_writeback ih legal ready run

worker_member Engine.conv_lambdas (en, left, right) ih legal ready run =>
  worker_writeback ih legal ready run

local macro "worker_capture_back " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨r, l, u, en⟩, _, step, finish⟩ := bind_call_ok $run
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    have post := ($ih _ _ _ _ _ step).2 $legal (by
      repeat' first | exact ($ready).1 | exact trivial | constructor)
    refine ⟨?_, ?_, ?_⟩
    · intro t ht h
      have p := post.2.1 t ht h
      exact ⟨p.1, p.2.2.2, fun _ _ => h, fun _ _ => h, fun _ live => live⟩
    · intro c ht hk h
      have p := post.2.2.1 c ht hk h
      exact ⟨p.1, p.2.2.2, fun _ _ => h, fun _ _ => h, fun _ live => live⟩
    · intro k h
      have p := post.2.2.2 k h
      exact ⟨p.1, p.2.2.2, fun _ _ => h, fun _ _ => h, fun _ live => live⟩))

worker_member Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (cap, unitArg) ih legal ready run =>
  rcases cap with ⟨left, right, en, depth⟩
  cases unitArg
  worker_capture_back ih legal ready run

worker_member Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (cap, unitArg) ih legal ready run =>
  rcases cap with ⟨left, right, en, depth⟩
  cases unitArg
  worker_capture_back ih legal ready run

worker_member Engine.eval (en, env1, expr) ih legal ready run =>
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨packed, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨kind, _, run⟩ := bind_lift_ok run
  cases kind <;> dsimp only at run
  case Bound =>
    obtain ⟨_, _, lookup⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => nbe.Engine.lookup.phys_kept t _ _ _ _ lookup ht h,
      fun c ht hk h => nbe.Engine.lookup.names_kept c _ _ _ _ lookup ht hk h,
      fun k h => nbe.Engine.lookup.key_kept k _ _ _ _ lookup h⟩

  all_goals
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 valid
      ⟨ready.1, trivial, trivial, trivial⟩
    refine ⟨?_, ?_, fun k h => post.2.2.2 k h⟩
    · intro t ht h
      have hv := nbe.Engine.view.phys_kept t en view observe ht h
      have readAt := Leap.Host.Transfer.nbe.View.impl.packed_src
        (hv.1 ▸ ht.store.terms.store.packed) legal read
      exact post.2.1 t ht h (view_packed_fact t readAt hv ht).2
    · intro c ht hk h
      have hv := nbe.Engine.view.names_kept c en view observe ht hk h
      have readAt := Leap.Host.Transfer.nbe.View.impl.packed_src
        (hv.1 ▸ ht.store.terms.store.packed) legal read
      exact post.2.2.1 c ht hk h (view_names_packed_cell readAt hv ht)

-- Name the continuation after the view, packed read and kind lookup so each
-- syntax branch can be checked separately against the generated body.
open Lean Meta Elab Term in
local elab "worker_infer_kind_body" : term => do
  let some e := (← getConstInfo ``Engine.infer.member).value? | throwError "missing infer body"
  let rec tail (e : Expr) (n : Nat) : MetaM Expr := do
    if !e.isLambda then throwError "expected infer continuation"
    let n + 1 := n | return e
    let body := e.bindingBody!.consumeMData
    unless body.isAppOf ``MBody.bind do throwError "expected infer bind, got {body.getAppFn}"
    return e.updateLambdaE! e.bindingDomain! (← tail body.appArg! n)
  tail e 3

private noncomputable def workerInferKind :
    In Engine.infer.index → nbe.View → scope_backend.PackedNode → scope_backend.PackedKind →
      MBody pureSignature _ In Out (Out Engine.infer.index) := worker_infer_kind_body

private def WorkerKept (en next : nbe.Engine) : Prop :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t next) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx next) ∧
  (next.env, next.known, next.context, next.params, next.locals) = (en.env, en.known, en.context, en.params, en.locals)

private theorem WorkerKept.trans {a b d : nbe.Engine} (first : WorkerKept a b)
    (last : WorkerKept b d) : WorkerKept a d :=
  ⟨fun t ht h => last.1 t ht (first.1 t ht h),
    fun c ht hk h => last.2.1 c ht hk (first.2.1 c ht hk h), last.2.2.trans first.2.2⟩

private def WorkerInferArm (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (kind : scope_backend.PackedKind) : Prop :=
  ∀ (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32) (view : nbe.View)
    (packed : scope_backend.PackedNode),
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en → WorkerKept en out.2)
      (workerInferKind (en, ck, env₁, e) view packed kind)

set_option hygiene false in
local macro "open_worker_infer" : tactic => `(tactic| (
  intro en ck env₁ e view packed calls ih q out rest run legal ready
  unfold workerInferKind at run
))

private theorem worker_infer_free (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) : WorkerInferArm own t ev c .Free := by
  open_worker_infer
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have call := ih Engine.local.index (en, idx) q (r, next) mid step
  have post := call.2 legal ⟨ready, trivial⟩
  have front : WorkerKept en next :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front
  | Ok val =>
    obtain ⟨_, cut⟩ := call.1
    have tail := (ih Engine.value_type.index (next, val) mid out rest (MBody.evalWith_call_ok run)).2
      (allReplies_suffix (cut ▸ legal)) ⟨post.1.2, trivial⟩
    exact front.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
      fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩

private theorem worker_infer_str (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerInferArm own t ev c .Str := by
  open_worker_infer
  have src := Ext.string_type_src (evalTransferWF_of_teuc hst ready) legal
    (MBody.evalWith_ofBody_ok run)
  exact ⟨fun t ht h => (nbe.Engine.string_type.phys_kept t _ _ src ht h).2,
    fun ctx ht hk h => (nbe.Engine.string_type.names_kept ctx _ _ src ht hk h).2,
    (nbe.Engine.string_type.key_kept _ _ _ src rfl).2⟩

private theorem worker_infer_nat (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerInferArm own t ev c .Nat := by
  open_worker_infer
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, mid0, lit, run⟩ := bind_body_ok run
  obtain ⟨_, cut0⟩ := body_prefix _ _ lit
  replace legal := allReplies_suffix (cut0 ▸ legal)
  obtain ⟨i1, _, run⟩ := bind_lift_ok run
  by_cases big : i1 > (en, ck, env₁, e).1.config.nat_max_size
  · obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos big).symm.trans run)
    obtain ⟨⟨f, self1⟩, hov, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    exact ⟨fun t ht h => (nbe.Engine.oversized_nat.phys_kept t _ _ hov ht h).2,
      fun ctx ht hk h => (nbe.Engine.oversized_nat.names_kept ctx _ _ hov ht hk h).2,
      (nbe.Engine.oversized_nat.key_kept _ _ _ hov rfl).2⟩
  replace run := (evalWith_dite_neg big).symm.trans run
  obtain ⟨⟨r, found⟩, mid, step, run⟩ := bind_body_ok run
  have src := Ext.known_src (evalTransferWF_of_teuc hst ready) legal step
  have front : WorkerKept en found :=
    ⟨fun t ht h => (nbe.Engine.impl.known.phys_kept t _ _ _ _ src ht h (fun _ _ => trivial)).2,
      fun ctx ht hk h => (nbe.Engine.impl.known.names_kept ctx _ _ _ _ src ht hk h (fun _ _ => trivial)).1.2,
      (nbe.Engine.impl.known.key_kept _ _ _ _ _ src rfl).2⟩
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front
  | Ok n =>
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    have fixed := (WF.nbe.Engine.impl.known.teuc_wf t ev c _ _ _ _ ready src).2
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, named, run⟩ := bind_body_ok run
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    have mk := Ext.named_src (evalTransferWF_of_teuc hst fixed) (allReplies_suffix (cut ▸ legal)) named
    refine ⟨fun t ht h => (nbe.Engine.named.phys_kept t _ _ _ _ mk ht (front.1 t ht h)).2,
      ?_, (nbe.Engine.named.key_kept _ _ _ _ _ mk front.2.2).2⟩
    intro ctx ht hk h
    have hn := nbe.Engine.impl.known.names_kept ctx _ _ _ _ src ht hk h (fun _ _ => trivial)
    exact (nbe.Engine.named.names_kept ctx _ _ _ _ mk ht hk hn.1.2 hn.2).2

private theorem worker_infer_bound (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) : WorkerInferArm own t ev c .Bound := by
  open_worker_infer
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next⟩, lookup, run⟩ := bind_lift_ok run
  have front : WorkerKept en next :=
    ⟨fun t ht h => (nbe.Engine.lookup.phys_kept t _ _ _ _ lookup ht h).2,
      fun ctx ht hk h => (nbe.Engine.lookup.names_kept ctx _ _ _ _ lookup ht hk h).2,
      (nbe.Engine.lookup.key_kept _ _ _ _ _ lookup rfl).2⟩
  have fixed := (WF.nbe.Engine.lookup.teuc_wf t ev c _ _ _ _ ready lookup).2
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front
  | Ok val =>
    cases ck with
    | false =>
      have tail := (ih Engine.value_type.index (next, val) q out rest (MBody.evalWith_call_ok run)).2
        legal ⟨fixed, trivial⟩
      exact front.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
        fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩
    | true =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨value, _, run⟩ := bind_lift_ok run
      have checked (step : calls Engine.checked_type.index (next, val) q = .ok (out, rest)) :
          WorkerKept en out.2 := by
        have tail := (ih Engine.checked_type.index (next, val) q out rest step).2 legal ⟨fixed, trivial⟩
        exact front.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
          fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩
      cases value with
      | Neutral hd spine =>
        by_cases empty : spine = 0#u32
        · subst spine
          cases hd with
          | Var _ _ | Let _ _ =>
            cases Result.ok_injective (MBody.evalWith_lift_ok run).1
            exact front
          | _ => exact checked (MBody.evalWith_call_ok run)
        · have nz : spine.bv ≠ 0#32 := fun h => empty (congrArg UScalar.mk h)
          dsimp only at run
          exact checked (MBody.evalWith_call_ok ((evalWith_dite_neg nz).symm.trans run))
      | _ => exact checked (MBody.evalWith_call_ok run)

private theorem worker_infer_sort (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerInferArm own t ev c .Sort := by
  open_worker_infer
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨_, imported⟩, _, imp, run⟩ := bind_body_ok run
  have src := Ext.import_level_src (evalTransferWF_of_teuc hst ready) legal imp
  have fixed := (WF.nbe.Engine.import_level.teuc_wf t ev c _ _ _ ready src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ imp
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨_, sub⟩, _, subRun, run⟩ := bind_body_ok run
  have src' := Ext.subst_level_src (evalTransferWF_of_teuc hst fixed) valid subRun
  have live := (WF.nbe.Engine.subst_level.teuc_wf t ev c _ _ _ _ fixed src').2
  have wf := evalTransferWF_of_teuc hst live
  have first : WorkerKept en imported :=
    ⟨fun t ht h => (nbe.Engine.import_level.phys_kept t _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.import_level.names_kept ctx _ _ _ src ht hk h).2,
      (nbe.Engine.import_level.key_kept _ _ _ _ src rfl).2⟩
  have second : WorkerKept imported sub :=
    ⟨fun t ht h => (nbe.Engine.subst_level.phys_kept t _ _ _ _ src' ht h).2,
      fun ctx ht hk h => (nbe.Engine.subst_level.names_kept ctx _ _ _ _ src' ht hk h).2,
      (nbe.Engine.subst_level.key_kept _ _ _ _ _ src' rfl).2⟩
  apply (first.trans second).trans
  obtain ⟨_, cut⟩ := body_prefix _ _ subRun
  have suffix := allReplies_suffix (cut ▸ valid)
  by_cases check : ck = true
  case' pos =>
    replace run := (evalWith_dite_pos check).symm.trans run
    obtain ⟨allowed, _, allow, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ allow
    have suffix := allReplies_suffix (cut ▸ suffix)
    by_cases valid : allowed = true
    case' pos => replace run := (evalWith_dite_pos valid).symm.trans run
    case neg =>
      replace run := (evalWith_dite_neg valid).symm.trans run
      obtain ⟨_, _, err, run⟩ := bind_body_ok run
      have msg := error.undefined_universe_src wf.namesWF wf.storeLevelsWF suffix err
      obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective ret
      refine ⟨?_, ?_, (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩
      · intro t ht h
        refine (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h ?_).2
        intro f conv
        cases Result.ok_injective conv
        exact error.undefined_universe.phys_kept t _ _ _ _ _ msg ht
      intro ctx ht hk h
      refine (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h ?_).2
      intro f conv
      cases Result.ok_injective conv
      exact trivial
  case' neg => replace run := (evalWith_dite_neg check).symm.trans run
  all_goals
    obtain ⟨⟨_, _⟩, _, succ, run⟩ := bind_body_ok run
    have up := Ext.universes_succ_src wf suffix succ
    obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    refine ⟨fun t ht h => (nbe.Engine.sort.phys_kept t _ _ _ mk ht h).2, ?_,
      (nbe.Engine.sort.key_kept _ _ _ _ mk rfl).2⟩
    intro ctx ht hk h
    obtain ⟨ht', env, packed, extra, ⟨levels, slots⟩, fail⟩ := h
    have newer := (term.Universes.succ.names_kept ctx _ _ _ up ht hk levels).2
    exact (nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk
      ⟨ht', env, packed, extra, ⟨newer, slots⟩, fail⟩).2

private theorem WorkerKept.refl (en : nbe.Engine) : WorkerKept en en :=
  ⟨fun _ _ h => h, fun _ _ _ h => h, rfl⟩

private theorem worker_infer_const (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerInferArm own t ev c .Const := by
  open_worker_infer
  obtain ⟨n, _, run⟩ := bind_lift_ok run
  obtain ⟨mono, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨store, env₂, _⟩, choose, run⟩ := bind_lift_ok run
  have same : store = en.s := by
    split at choose
    · exact (Prod.mk.inj (Result.ok_injective choose)).1.symm
    iterate 2 obtain ⟨_, _, choose⟩ := bind_eq_ok choose
    exact (Prod.mk.inj (Result.ok_injective choose)).1.symm
  subst store
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit with
  | some entry =>
    by_cases check : ck = true
    · replace run := (evalWith_dite_pos check).symm.trans run
      by_cases stale : (entry.2.2 != en.scope) = true
      · replace run := (evalWith_dite_pos stale).symm.trans run
        obtain ⟨⟨r, checked⟩, _, validate, run⟩ := bind_body_ok run
        have src := Ext.check_constant_src (evalTransferWF_of_teuc hst ready) legal validate
        have post : WorkerKept en checked :=
          ⟨fun t ht h => (nbe.Engine.check_constant.phys_kept t _ _ _ _ src ht h).2,
            fun ctx ht hk h => (nbe.Engine.check_constant.names_kept ctx _ _ _ _ src ht hk h).2,
            (nbe.Engine.check_constant.key_kept _ _ _ _ _ src rfl).2⟩
        have ret := (MBody.evalWith_lift_ok run).1
        cases r with
        | Err _ =>
          cases Result.ok_injective ret
          exact post
        | Ok u =>
          cases u
          obtain ⟨_, _, ret⟩ := bind_eq_ok ret
          split at ret <;> [skip; obtain ⟨_, _, ret⟩ := bind_eq_ok ret] <;>
            cases Result.ok_injective ret <;>
            exact post
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg stale).symm.trans run)).1
      exact .refl en
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)).1
    exact .refl en
  | none =>
    obtain ⟨⟨fresh, ls⟩, mid, levels, run⟩ := MBody.evalWith_bind_ok run
    have load : WorkerKept en fresh ∧ TEUCFrame.holds t ev c fresh ∧
        AllReplies (LegalReply pureClosures own) mid := by
      by_cases empty : mono = true
      · obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos empty).symm.trans levels)
        cases Result.ok_injective finish
        exact ⟨.refl en, ready, legal⟩
      replace levels := (evalWith_dite_neg empty).symm.trans levels
      obtain ⟨⟨_, imported⟩, _, imp, levels⟩ := bind_body_ok levels
      have src := Ext.const_levels_src (evalTransferWF_of_teuc hst ready) legal imp
      have fixed := (WF.nbe.Engine.const_levels.teuc_wf t ev c _ _ _ ready src).2
      obtain ⟨_, cut⟩ := body_prefix _ _ imp
      have valid := allReplies_suffix (cut ▸ legal)
      obtain ⟨⟨_, _⟩, _, sub, levels⟩ := bind_body_ok levels
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok levels
      cases Result.ok_injective finish
      have src' := Ext.subst_list_src (evalTransferWF_of_teuc hst fixed) valid sub
      obtain ⟨_, cut⟩ := body_prefix _ _ sub
      have front : WorkerKept en imported :=
        ⟨fun t ht h => (nbe.Engine.const_levels.phys_kept t _ _ _ src ht h).2,
          fun ctx ht hk h => (nbe.Engine.const_levels.names_kept ctx _ _ _ src ht hk h).2,
          (nbe.Engine.const_levels.key_kept _ _ _ _ src rfl).2⟩
      refine ⟨front.trans ?_, (WF.nbe.Engine.subst_list.teuc_wf t ev c _ _ _ _ fixed src').2,
        allReplies_suffix (cut ▸ valid)⟩
      exact ⟨fun t ht h => (nbe.Engine.subst_list.phys_kept t _ _ _ _ src' ht h).2,
        fun ctx ht hk h => (nbe.Engine.subst_list.names_kept ctx _ _ _ _ src' ht hk h).2,
        (nbe.Engine.subst_list.key_kept _ _ _ _ _ src' rfl).2⟩
    obtain ⟨front, fixed, valid⟩ := load
    obtain ⟨route, after, guardRun, run⟩ := MBody.evalWith_bind_ok run
    have checked : AllReplies (LegalReply pureClosures own) after ∧
        (match route with
         | .inl live => WorkerKept fresh live ∧ TEUCFrame.holds t ev c live
         | .inr p => WorkerKept fresh p.2) := by
      by_cases check : ck = true
      · replace guardRun := (evalWith_dite_pos check).symm.trans guardRun
        obtain ⟨⟨r, engine⟩, _, validate, guardRun⟩ := bind_body_ok guardRun
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok guardRun
        have src := Ext.check_constant_src (evalTransferWF_of_teuc hst fixed) valid validate
        obtain ⟨_, cut⟩ := body_prefix _ _ validate
        have post : WorkerKept fresh engine :=
          ⟨fun t ht h => (nbe.Engine.check_constant.phys_kept t _ _ _ _ src ht h).2,
            fun ctx ht hk h => (nbe.Engine.check_constant.names_kept ctx _ _ _ _ src ht hk h).2,
            (nbe.Engine.check_constant.key_kept _ _ _ _ _ src rfl).2⟩
        refine ⟨allReplies_suffix (cut ▸ valid), ?_⟩
        cases r with
        | Err _ =>
          cases Result.ok_injective finish
          exact post
        | Ok u =>
          cases u
          cases Result.ok_injective finish
          exact ⟨post, (WF.nbe.Engine.check_constant.teuc_wf t ev c _ _ _ _ fixed src).2⟩
      obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)
      cases Result.ok_injective finish
      exact ⟨valid, .refl fresh, fixed⟩
    apply front.trans
    cases route with
    | inr _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact checked.2
    | inl live =>
      obtain ⟨⟨r, next⟩, last, step, run⟩ := bind_call_ok run
      have post := (ih Engine.const_type.index (live, n, ls) after (r, next) last step).2
        checked.1 ⟨checked.2.2, trivial, trivial⟩
      have tail : WorkerKept fresh next := checked.2.1.trans
        ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
          (post.2.2.2 _ rfl).2⟩
      have finish := (MBody.evalWith_lift_ok run).1
      cases r with
      | Err _ =>
        cases Result.ok_injective finish
        exact tail
      | Ok _ =>
        iterate 3 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        split at finish
        · split at finish <;> iterate 2 obtain ⟨_, _, finish⟩ := bind_eq_ok finish
          all_goals
            split at finish <;> [skip; obtain ⟨_, _, finish⟩ := bind_eq_ok finish] <;>
              cases Result.ok_injective finish <;> exact tail
        · cases Result.ok_injective finish
          exact tail

private theorem worker_heartbeat_kept {en next : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    {q rest : Cursor pureSignature}
    (run : (Engine.heartbeat en).eval (Engine.heartbeat en).entry q = .ok ((r, next), rest)) :
    WorkerKept en next := by
  rw [Engine.heartbeat.eq_body] at run
  obtain ⟨⟨beat, budget⟩, _, step, run⟩ := body_bind_ok run
  have ret := (body_lift_ok run).1
  cases beat with
  | Ok _ =>
    cases Result.ok_injective ret
    exact .refl en
  | Err err =>
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨?_, ?_, (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩
    · intro t ht h
      refine (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h ?_).2
      intro f conv
      cases Result.ok_injective conv
      obtain ⟨flag, tok, ticket, cut, stopped⟩ := budget_beat_poll_split step
      cases flag with
      | true =>
        obtain ⟨_, exceeded, eq, _⟩ := stopped rfl
        cases eq
        exact limits.exceeded.phys_kept t _ _ exceeded ht
      | false =>
        have src := budget_beat_false_poll step (by
          intro used eq
          have same : used = [⟨.cancelPoll, en.budget.cancel, (false, tok), ticket⟩] :=
            List.append_cancel_right (eq.symm.trans cut)
          subst used
          intro reply mem
          cases List.mem_singleton.mp mem
          intro _ _ _ _ hit
          cases hit
          rfl) en.budget.cancel
        exact (limits.Budget.beat.phys_kept t _ _ src ht).1
    intro ctx ht hk h
    refine (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h ?_).2
    intro f conv
    cases Result.ok_injective conv
    exact trivial

private def WorkerPacked (en : nbe.Engine) (e : U32) (p : scope_backend.PackedNode) : Prop :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → e.val < termLen t.scope ∧ KeepsPhys.keeps t p) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx p)

private abbrev WorkerInferAnswer := core.result.Result nbe.V nbe.Fail × nbe.Engine
private abbrev WorkerInferBody := MBody pureSignature _ In Out WorkerInferAnswer

-- The three inference closures share the depth check and restore depth
-- without changing the result, failure, budget or cancellation flag.
private noncomputable def workerInferGuard (en : nbe.Engine) (child : nbe.Engine → WorkerInferBody) : WorkerInferBody :=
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

private theorem worker_guard_kept {en live : nbe.Engine} {child : nbe.Engine → WorkerInferBody}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {q rest : Cursor pureSignature}
    {out : WorkerInferAnswer}
    (front : WorkerKept en live)
    (post : ∀ depth (result : WorkerInferAnswer) stop,
      let next := { live with depth := depth }
      (child next).evalWith calls (child next).entry q = .ok (result, stop) → WorkerKept en result.2)
    (run : (workerInferGuard live child).evalWith calls (workerInferGuard live child).entry q =
      .ok (out, rest)) : WorkerKept en out.2 := by
  unfold workerInferGuard at run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases limit : depth > live.depth_limit
  · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos limit).symm.trans run)).1
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact front.trans ⟨fun t ht h => (nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h).2,
      fun ctx ht hk h => (nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h).2,
      (nbe.Engine.fail_depth_limit.key_kept _ _ _ failRun rfl).2⟩
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := MBody.evalWith_bind_ok ((evalWith_dite_neg limit).symm.trans run)
  obtain ⟨_, _, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective finish
  exact post depth (r, next) mid step

local macro "worker_guard_child " ih:ident valid:ident fixed:ident front:ident facts:ident : tactic =>
  `(tactic| (
    intro depth result stop next step
    have tail := ($ih _ _ _ _ _ (MBody.evalWith_call_ok step)).2 $valid
      (by exact ⟨trivial, $fixed⟩)
    exact ⟨fun t ht h => (tail.2.1 t ht ($facts.1 t ht h) ($front.1 t ht h)).2,
      fun ctx ht hk h => (tail.2.2.1 ctx ht hk ($facts.2 ctx ht hk h) ($front.2.1 ctx ht hk h)).2,
      (tail.2.2.2 _ $front.2.2).2⟩))
private noncomputable def workerInferLocal (en : nbe.Engine) (env₁ : nbe.EnvId)
    (e : U32) (packed : scope_backend.PackedNode) (free checked : Bool) (bound : U16) :
    MBody pureSignature _ In Out ((nbe.Engine × Bool) ⊕ WorkerInferAnswer) :=
  if _ : (!free) = true then MBody.lift (.ok (.inl (en, decide (bound = 0#u16))))
  else if _ : checked = true then
    if _ : bound = 0#u16 then
      (MBody.lift en.view).bind fun view =>
      (MBody.lift (view.root_of env₁)).bind fun root =>
      (MBody.lift (table.pack root e)).bind fun key =>
      (MBody.lift (table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
        en.local_infer key)).bind fun hit =>
      Option.casesOn hit
        ((workerInferGuard en fun next =>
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

private theorem worker_local_kept {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {c : synthetic.Context} {en live : nbe.Engine} {env₁ : nbe.EnvId} {e : U32}
    {packed : scope_backend.PackedNode} {free checked : Bool} {bound : U16}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {q rest : Cursor pureSignature}
    {out : (nbe.Engine × Bool) ⊕ WorkerInferAnswer}
    (ih : ∀ i y, CoreSpec (workerSpec own t ev c i y) (calls i y))
    (legal : AllReplies (LegalReply pureClosures own) q) (fixed : TEUCFrame.holds t ev c live)
    (front : WorkerKept en live) (facts : WorkerPacked en e packed)
    (run : (workerInferLocal live env₁ e packed free checked bound).evalWith calls
      (workerInferLocal live env₁ e packed free checked bound).entry q = .ok (out, rest)) :
    (out = .inl (live, decide (bound = 0#u16)) ∧ rest = q) ∨ ∃ p, out = .inr p ∧ WorkerKept en p.2 := by
  unfold workerInferLocal at run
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
        obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective finish
        exact .inr ⟨_, rfl, front⟩
      | none =>
        obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
        have post := worker_guard_kept (child := fun engine =>
          MBody.call Engine.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFail.call_once.index
            ((root, e, packed), engine)) front (by worker_guard_child ih legal fixed front facts) guarded
        obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
        cases r with
        | Err _ =>
          cases Result.ok_injective finish
          exact .inr ⟨_, rfl, post⟩
        | Ok _ =>
          obtain ⟨_, _, finish⟩ := bind_eq_ok finish
          split at finish <;> [skip; obtain ⟨_, _, finish⟩ := bind_eq_ok finish] <;>
            cases Result.ok_injective finish <;>
            exact .inr ⟨_, rfl, post⟩
    · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg small).symm.trans run)
      exact .inl ⟨(Result.ok_injective finish).symm, same⟩
  · obtain ⟨finish, same⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)
    exact .inl ⟨(Result.ok_injective finish).symm, same⟩

private theorem worker_infer_compound (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (en : nbe.Engine) (ck : Bool)
    (env₁ : nbe.EnvId) (e : U32) (view : nbe.View) (packed : scope_backend.PackedNode)
    (facts : WorkerPacked en e packed) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en → WorkerKept en out.2)
      (workerInferKind (en, ck, env₁, e) view packed .App) := by
  intro calls ih q out rest run legal ready
  unfold workerInferKind at run
  obtain ⟨m, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨beat, live⟩, mid, step, run⟩ := bind_body_ok run
  have front := worker_heartbeat_kept step
  cases beat with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front
  | Ok _ =>
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    have valid := allReplies_suffix (cut ▸ legal)
    obtain ⟨ht, he, hc, hs, _⟩ := Rec.heartbeat_rec_uncond step
    have fixed : TEUCFrame.holds t ev c live :=
      ⟨ht.trans ready.1, he.trans ready.2.1, hc.trans ready.2.2.1,
        hs ▸ ready.2.2.2.1, hs ▸ ready.2.2.2.2⟩
    obtain ⟨free, _, run⟩ := bind_lift_ok run
    obtain ⟨bound, _, run⟩ := bind_lift_ok run
    obtain ⟨s, after, cache, branch⟩ := MBody.evalWith_bind_ok run
    rcases worker_local_kept (env₁ := env₁) (free := free) (checked := ck) (bound := bound)
        ih valid fixed front facts cache with ⟨rfl, same⟩ | ⟨_, rfl, cached⟩
    · subst after
      obtain ⟨scope, _, run⟩ := bind_lift_ok branch
      by_cases closed : (!free) = true
      case neg =>
        replace run := (evalWith_dite_neg closed).symm.trans run
        exact worker_guard_kept (child := fun engine =>
          MBody.call Engine.infer.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
            ((ck, env₁, e, packed), engine)) front (by worker_guard_child ih valid fixed front facts) run
      replace run := (evalWith_dite_pos closed).symm.trans run
      obtain ⟨⟨key, keyed⟩, fork, keyRun, run⟩ := bind_body_ok run
      have src := Ext.fast_key_env_inline_src (evalTransferWF_of_teuc hst fixed) valid keyRun
      have keyedFixed := (WF.nbe.Engine.fast_key_env_inline.teuc_wf t ev c _ _ _ _ _ fixed src).2
      have held : WorkerKept en keyed := front.trans
        ⟨fun t ht h => (nbe.Engine.fast_key_env_inline.phys_kept t _ _ _ _ _ src ht h).2,
          fun ctx ht hk h => (nbe.Engine.fast_key_env_inline.names_kept ctx _ _ _ _ _ src ht hk h).2,
          (nbe.Engine.fast_key_env_inline.key_kept _ _ _ _ _ _ src rfl).2⟩
      obtain ⟨_, keyCut⟩ := body_prefix _ _ keyRun
      have keyLegal := allReplies_suffix (keyCut ▸ valid)
      cases key with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact held
      | Ok keyEnv =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨hit, _, run⟩ := bind_lift_ok run
        obtain ⟨route, routed, run⟩ := bind_lift_ok run
        cases route with
        | inl _ =>
          obtain ⟨⟨r, next⟩, cursor, guarded, run⟩ := MBody.evalWith_bind_ok run
          have child := worker_guard_kept (child := fun engine =>
            MBody.call Engine.infer.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultVFail.call_once.index
              ((ck, keyEnv, e, packed), engine)) held
              (by worker_guard_child ih keyLegal keyedFixed held facts) guarded
          have finish := (MBody.evalWith_lift_ok run).1
          cases r with
          | Err _ =>
            cases Result.ok_injective finish
            exact child
          | Ok _ =>
            obtain ⟨_, _, finish⟩ := bind_eq_ok finish
            obtain ⟨_, write, finish⟩ := bind_eq_ok finish
            cases Result.ok_injective finish
            exact child.trans ⟨fun t ht h => nbe.region.Engine.insert_infer.phys_kept t _ _ _ _ write ht h ⟨trivial, trivial⟩,
                fun ctx ht hk h => nbe.region.Engine.insert_infer.names_kept ctx _ _ _ _ write ht hk h ⟨trivial, trivial⟩,
                nbe.region.Engine.insert_infer.key_kept _ _ _ _ _ write rfl ⟨trivial, trivial⟩⟩
        | inr val =>
          cases Result.ok_injective (MBody.evalWith_lift_ok run).1
          cases hit with
          | none => cases Result.ok_injective routed
          | some p =>
            rcases p with ⟨ty, saved⟩
            dsimp only at routed
            split at routed
            · change (if saved = scope then Result.ok (Sum.inr (.Ok ty, keyed))
                else Result.ok (Sum.inl ())) = Result.ok (Sum.inr (out : WorkerInferAnswer)) at routed
              split at routed
              · cases Result.ok_injective routed
                exact held
              · cases Result.ok_injective routed
            · cases Result.ok_injective routed
              exact held
    · cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
      exact cached

private theorem worker_infer_cases (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (en : nbe.Engine) (ck : Bool)
    (env₁ : nbe.EnvId) (e : U32) (view : nbe.View) (packed : scope_backend.PackedNode)
    (facts : WorkerPacked en e packed) (kind : scope_backend.PackedKind) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en → WorkerKept en out.2)
      (workerInferKind (en, ck, env₁, e) view packed kind) := by
  cases kind with
  | Bound => exact worker_infer_bound own t ev c en ck env₁ e view packed
  | Free => exact worker_infer_free own t ev c en ck env₁ e view packed
  | «Sort» => exact worker_infer_sort own t ev c hst en ck env₁ e view packed
  | Const => exact worker_infer_const own t ev c hst en ck env₁ e view packed
  | Nat => exact worker_infer_nat own t ev c hst en ck env₁ e view packed
  | Str => exact worker_infer_str own t ev c hst en ck env₁ e view packed
  | _ => exact worker_infer_compound own t ev c hst en ck env₁ e view packed facts

set_option hygiene false in
local macro "worker_packed_facts " expr:ident : tactic => `(tactic| (
  have facts : WorkerPacked en $expr packed := by
    constructor
    · intro t ht h
      have hv := nbe.Engine.view.phys_kept t en view observe ht h
      have src := Leap.Host.Transfer.nbe.View.impl.packed_src
        (hv.1 ▸ ht.store.terms.store.packed) legal read
      exact view_packed_fact t src hv ht
    · intro ctx ht hk h
      have hv := nbe.Engine.view.names_kept ctx en view observe ht hk h
      have src := Leap.Host.Transfer.nbe.View.impl.packed_src
        (hv.1 ▸ ht.store.terms.store.packed) legal read
      exact view_names_packed_cell src hv ht))

private theorem Worker.Engine.infer (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.infer.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.infer.index x)
      (members Engine.infer.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.infer own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, ck, env₁, e⟩
  rw [show members Engine.infer.index = Engine.infer.member from member_eq% Engine.infer.index] at run
  unfold Engine.infer.member at run
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨packed, mid, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  obtain ⟨kind, _, run⟩ := bind_lift_ok run
  worker_packed_facts e
  have post := worker_infer_cases own t ev c hst en ck env₁ e view packed facts kind
    calls ih mid out rest run (allReplies_suffix (cut ▸ legal)) ready.1
  exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, post.1 t ht h⟩,
    fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, post.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, post.2.2.trans h⟩⟩

open Lean Meta Elab Term in
local elab "worker_compound_kind_body" : term => do
  let some e := (← getConstInfo ``Engine.infer_compound.member).value? | throwError "missing infer_compound body"
  let body := e.bindingBody!.consumeMData
  unless body.isAppOf ``MBody.bind do throwError "expected kind lookup"
  return e.updateLambdaE! e.bindingDomain! body.appArg!

private noncomputable def workerCompoundKind :
    In Engine.infer_compound.index → scope_backend.PackedKind →
      MBody pureSignature _ In Out (Out Engine.infer_compound.index) := worker_compound_kind_body

private def WorkerCompoundArm (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (kind : scope_backend.PackedKind) : Prop :=
  ∀ (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32) (p : scope_backend.PackedNode),
    p.kind = kind →
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en →
        workerPhys Engine.infer_compound.index (en, ck, env₁, e, p) out ∧
        workerNames Engine.infer_compound.index (en, ck, env₁, e, p) out ∧
        workerKey Engine.infer_compound.index (en, ck, env₁, e, p) out)
      (workerCompoundKind (en, ck, env₁, e, p) kind)

set_option hygiene false in
local macro "open_worker_compound" : tactic => `(tactic| (
  intro en ck env₁ e p kind calls ih q out rest run legal ready
  unfold workerCompoundKind at run))

set_option hygiene false in
local macro "worker_compound_child" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal (by repeat' first | exact ready | exact trivial | constructor)
  have kept := kept.trans (d := next)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ _ => ⟨trivial, kept.1 t ht h⟩,
      fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩
  case' Ok =>
    obtain ⟨_, cut⟩ := child.1
    have legal := allReplies_suffix (cut ▸ legal)
    have ready : TEUCFrame.holds t ev c next := post.1.2))

set_option hygiene false in
local macro "worker_projection_name " frame:term : tactic => `(tactic| (
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨idx, index, run⟩ := bind_lift_ok run
  obtain ⟨pair, _, extra, run⟩ := bind_body_ok run
  have src := Ext.view_extra_src (evalTransferWF_of_teuc hst $frame) observe legal extra
  obtain ⟨_, cut⟩ := body_prefix _ _ extra
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨n, nameRead, run⟩ := bind_lift_ok run
  obtain ⟨i, fieldRead, run⟩ := bind_lift_ok run
  have bound : ∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
      KeepsNames.keeps ctx en → KeepsNames.keeps ctx p → n.val < ctx.count := by
    intro ctx ht hk h hp
    have hv := nbe.Engine.view.names_kept ctx en view observe ht hk h
    have cell := view_names_extra_fact ctx src hv ht
    cases Result.ok_injective index
    exact projection_name_of_extra hk hp kind cell (array_name_get nameRead) (array_name_get fieldRead)))

private theorem worker_compound_proj (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerCompoundArm own t ev c .Proj := by
  open_worker_compound
  have kept := WorkerKept.refl en
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  worker_projection_name ready
  worker_compound_child
  worker_compound_child
  obtain ⟨⟨r, final⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready, trivial, trivial, trivial, trivial, trivial⟩
  have phys := fun t ht h => (post.2.1 t ht (kept.1 t ht h)).2
  have names := fun ctx ht hk h hp =>
    (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h) (bound ctx ht hk h hp)).2
  have key := (post.2.2.2 _ kept.2.2).2
  have ret := (MBody.evalWith_lift_ok run).1
  cases r with
  | Ok _ =>
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ _ => ⟨trivial, phys t ht h⟩,
      fun ctx ht hk h hp => ⟨trivial, names ctx ht hk h hp⟩, fun k h => ⟨trivial, key.trans h⟩⟩
  | Err _ =>
    obtain ⟨last, update, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ he => ⟨trivial,
        nbe.diagnostic.Engine.replace_invalid_proj.phys_kept t _ _ _ _ update ht (phys t ht h) he⟩,
      fun ctx ht hk h hp => ⟨trivial,
        nbe.diagnostic.Engine.replace_invalid_proj.names_kept ctx _ _ _ _ update ht hk (names ctx ht hk h hp)⟩,
      fun k h => ⟨trivial, nbe.diagnostic.Engine.replace_invalid_proj.key_kept k _ _ _ _ update (key.trans h)⟩⟩

private def CompoundKept (p : scope_backend.PackedNode) (en next : nbe.Engine) : Prop :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p → KeepsPhys.keeps t next) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx next) ∧
  (next.env, next.known, next.context, next.params, next.locals) = (en.env, en.known, en.context, en.params, en.locals)

private theorem CompoundKept.thenKept {p : scope_backend.PackedNode} {a b d : nbe.Engine}
    (first : CompoundKept p a b) (last : WorkerKept b d) : CompoundKept p a d :=
  ⟨fun t ht h hp => last.1 t ht (first.1 t ht h hp),
    fun c ht hk h => last.2.1 c ht hk (first.2.1 c ht hk h), last.2.2.trans first.2.2⟩

set_option hygiene false in
local macro "return_compound " facts:ident : tactic => `(tactic| (
  exact ⟨fun t ht h hp _ => ⟨trivial, $facts.1 t ht h hp⟩,
    fun ctx ht hk h _ => ⟨trivial, $facts.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, $facts.2.2.trans h⟩⟩))

set_option hygiene false in
local macro "compound_sort_call" : tactic => `(tactic| (
  obtain ⟨⟨r, checked⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial, trivial⟩
  have checkedPost : CompoundKept p en checked :=
    ⟨fun t ht h hp => (post.2.1 t ht (kept.1 t ht h) (domBound t hp)).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h)).2,
      (post.2.2.2 _ kept.2.2).2⟩
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : TEUCFrame.holds t ev c checked := post.1.2))

set_option hygiene false in
local macro "worker_under_enter" : tactic => `(tactic| (
  obtain ⟨⟨res, final⟩, pos, underRun, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨arg, fresh⟩, make, underRun⟩ := bind_lift_ok underRun
  have freshReady := (WF.nbe.Engine.fresh.teuc_wf t ev c _ _ _ _ ready make).2
  have freshKept := front.thenKept (d := fresh)
    ⟨fun t ht h => (nbe.Engine.fresh.phys_kept t _ _ _ _ make ht h).2,
      fun ctx ht hk h => (nbe.Engine.fresh.names_kept ctx _ _ _ _ make ht hk h).2,
      (nbe.Engine.fresh.key_kept _ _ _ _ _ make rfl).2⟩
  obtain ⟨_, _, underRun⟩ := bind_lift_ok underRun
  obtain ⟨⟨r, inner⟩, _, call, underRun⟩ := bind_call_ok underRun
  have child := ih _ _ _ _ _ call
  have innerPost := child.2 legal (by repeat' first | exact freshReady | exact trivial | constructor)
  have inside : CompoundKept p en inner :=
    ⟨fun t ht h hp => by
        first
        | exact (innerPost.2.1 t ht ⟨freshKept.1 t ht h hp, trivial⟩).2
        | exact (innerPost.2.1 t ht (by
            repeat' first | exact bodyBound t hp | exact trivial | constructor)
            ⟨freshKept.1 t ht h hp, trivial⟩).2,
      fun ctx ht hk h => (innerPost.2.2.1 ctx ht hk ⟨freshKept.2.1 ctx ht hk h, trivial⟩).2,
      (innerPost.2.2.2 _ ⟨freshKept.2.2, trivial⟩).2⟩
))

set_option hygiene false in
local macro "worker_under_post" : tactic => `(tactic| (
  worker_under_enter
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok underRun
  obtain ⟨decr, _, ret⟩ := bind_eq_ok ret
  obtain ⟨failed, _, ret⟩ := bind_eq_ok ret
  have restored : CompoundKept p en { inner with d := decr } := inside
  have fixed : TEUCFrame.holds t ev c { inner with d := decr } := innerPost.1.2
  have ended : CompoundKept p en final ∧ TEUCFrame.holds t ev c final := by
    by_cases err : failed = true
    · rw [ite_eq_left err] at ret
      obtain ⟨⟨_, _⟩, failure, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact ⟨restored.thenKept
        ⟨fun t ht h => (nbe.diagnostic.Engine.binder_failure.phys_kept t _ _ _ failure ht h).2,
          fun ctx ht hk h => (nbe.diagnostic.Engine.binder_failure.names_kept ctx _ _ _ failure ht hk h).2,
          (nbe.diagnostic.Engine.binder_failure.key_kept _ _ _ _ failure rfl).2⟩,
        (WF.nbe.diagnostic.Engine.binder_failure.teuc_wf t ev c _ _ _ fixed failure).2⟩
    rw [ite_eq_right err] at ret
    cases Result.ok_injective ret
    exact ⟨restored, fixed⟩
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)))

set_option hygiene false in
local macro "worker_domain_eval " input:ident : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok $input
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial⟩
  have front := checkedPost.thenKept (d := next)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound front
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : TEUCFrame.holds t ev c next := post.1.2))

set_option hygiene false in
local macro "worker_source_binder" : tactic => `(tactic| (
    exact ⟨fun t ht h hp he => ⟨trivial,
        (nbe.diagnostic.Engine.source_binder.phys_kept t _ _ _ annotate ht (ended.1.1 t ht h hp) he).2⟩,
      fun ctx ht hk h _ => ⟨trivial,
        (nbe.diagnostic.Engine.source_binder.names_kept ctx _ _ _ annotate ht hk (ended.1.2.1 ctx ht hk h)).2⟩,
      fun k h => ⟨trivial, (nbe.diagnostic.Engine.source_binder.key_kept k _ _ _ annotate (ended.1.2.2.trans h)).2⟩⟩))

private theorem worker_compound_pi (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerCompoundArm own t ev c .Pi := by
  open_worker_compound
  have kept := WorkerKept.refl en
  obtain ⟨⟨dom, body⟩, binary, run⟩ := bind_lift_ok run
  obtain ⟨hd, hb⟩ := packed_binary_fact t binary
  have domBound : ∀ t, KeepsPhys.keeps t p → dom.val < termLen t.scope :=
    fun t hp => hd ▸ (hp.2.2.2.1 kind).1
  have bodyBound : ∀ t, KeepsPhys.keeps t p → body.val < termLen t.scope :=
    fun t hp => hb ▸ (hp.2.2.2.1 kind).2
  worker_compound_child
  compound_sort_call
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound checkedPost
  worker_domain_eval run
  worker_under_post
  cases res
  case Err =>
    obtain ⟨⟨_, _⟩, annotate, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    worker_source_binder
  obtain ⟨⟨_, _⟩, _, imaxRun, run⟩ := bind_body_ok run
  have up := Ext.universes_imax_src (evalTransferWF_of_teuc hst ended.2) legal imaxRun
  obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  refine ⟨fun t ht h hp _ => ⟨trivial, (nbe.Engine.sort.phys_kept t _ _ _ mk ht (ended.1.1 t ht h hp)).2⟩, ?_,
    fun k h => ⟨trivial, (nbe.Engine.sort.key_kept k _ _ _ mk (ended.1.2.2.trans h)).2⟩⟩
  intro ctx ht hk h _
  obtain ⟨ht', env, packed, extra, ⟨levels, slots⟩, fail⟩ := ended.1.2.1 ctx ht hk h
  have newer := (term.Universes.imax.names_kept ctx _ _ _ _ up ht hk levels).2
  exact ⟨trivial, (nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk
    ⟨ht', env, packed, extra, ⟨newer, slots⟩, fail⟩).2⟩

set_option hygiene false in
local macro "worker_lam_push " front:ident " from " ret:ident : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, push, finish⟩ := bind_eq_ok $ret
  cases Result.ok_injective finish
  exact ⟨fun t ht h hp _ => ⟨trivial,
      (nbe.Engine.push.phys_kept t _ _ _ push ht ($front.1 t ht h hp) (bodyBound t hp)).2⟩,
    fun ctx ht hk h _ => ⟨trivial,
      (nbe.Engine.push.names_kept ctx _ _ _ push ht hk ($front.2.1 ctx ht hk h) trivial).2⟩,
    fun k h => ⟨trivial, (nbe.Engine.push.key_kept k _ _ _ push ($front.2.2.trans h)).2⟩⟩))

private theorem worker_compound_lam (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) : WorkerCompoundArm own t ev c .Lam := by
  open_worker_compound
  have kept := WorkerKept.refl en
  obtain ⟨⟨dom, body⟩, binary, run⟩ := bind_lift_ok run
  obtain ⟨hd, hb⟩ := packed_binary_fact t binary
  have domBound : ∀ t, KeepsPhys.keeps t p → dom.val < termLen t.scope :=
    fun t hp => hd ▸ (hp.2.2.1 kind).1
  have bodyBound : ∀ t, KeepsPhys.keeps t p → body.val < termLen t.scope :=
    fun t hp => hb ▸ (hp.2.2.1 kind).2
  obtain ⟨route, after, guardRun, run⟩ := MBody.evalWith_bind_ok run
  by_cases check : ck = true
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)
    cases Result.ok_injective ret
    worker_compound_child
    have result : CompoundKept p en next := ⟨fun t ht h _ => kept.1 t ht h, kept.2⟩
    have ret := (MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)).1
    worker_lam_push result from ret
  replace guardRun := (evalWith_dite_pos check).symm.trans guardRun
  obtain ⟨⟨r, first⟩, _, call, guardRun⟩ := bind_call_ok guardRun
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨ready, trivial, trivial, trivial⟩
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok guardRun).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ _ => ⟨trivial, kept.1 t ht h⟩,
      fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : TEUCFrame.holds t ev c first := post.1.2
  have tail := run
  replace run := guardRun
  compound_sort_call
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    return_compound checkedPost
  cases Result.ok_injective ret
  worker_domain_eval tail
  replace run := (evalWith_dite_pos check).symm.trans run
  worker_under_post
  obtain ⟨failed, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  by_cases err : failed = true
  · rw [ite_eq_left err] at ret
    obtain ⟨⟨_, _⟩, annotate, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    worker_source_binder
  rw [ite_eq_right err] at ret
  have done := ended.1
  worker_lam_push done from ret

set_option hygiene false in
local macro "let_guard_child" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, mid, step, guardRun⟩ := bind_call_ok guardRun
  have child := ih _ _ _ _ _ step
  have post := child.2 legal (by repeat' first | exact ready | exact trivial | constructor)
  have front := front.thenKept (d := next)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok guardRun).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound front
  case' Ok =>
    obtain ⟨_, cut⟩ := child.1
    have legal := allReplies_suffix (cut ▸ legal)
    have ready : TEUCFrame.holds t ev c next := post.1.2))

-- Select continuations directly from the generated member bodies.
open Lean Meta Elab Term in
private def workerSelect (e : Expr) (steps : List (Name × Nat)) : MetaM Expr := do
  lambdaTelescope e fun xs body => do
    let body := body.consumeMData
    let pair :: steps := steps | return (← mkLambdaFVars xs body)
    unless body.isAppOf pair.1 do throwError "expected {pair.1}, got {body.getAppFn}"
    let part ← workerSelect (body.getAppArgs[body.getAppNumArgs - 1 - pair.2]!) steps
    mkLambdaFVars (xs.filter fun x => part.containsFVar x.fvarId!) part

open Lean Meta Elab Term in
local elab "worker_branch_body " phase:ident : term => do
  let step := (``MBody.bind, 0)
  let success := (``core.result.Result.casesOn, 1)
  let yes := (``dite, 1)
  if phase.getId == `spineCheck then
    let some e := (← getConstInfo ``Engine.spine_type_loop.member).value? | throwError "missing spine loop"
    return ← workerSelect e ([step, (``Option.casesOn, 0), step, step, step, (``MBody.bind, 1),
      success, (``Option.casesOn, 0), (``MBody.bind, 1)])
  if phase.getId == `inferStop then
    let some e := (← getConstInfo ``Engine.infer_compound_loop0.member).value? | throwError "missing infer_compound_loop0 body"
    return ← workerSelect e ([step, (``Sum.casesOn, 1)])
  if phase.getId == `fields || phase.getId == `fieldEnd || phase.getId == `fieldLast || phase.getId == `fieldPi || phase.getId == `fieldApply then
    let some e := (← getConstInfo ``Engine.projection_type_loop0_loop0.member).value? | throwError "missing field loop"
    if phase.getId == `fieldLast then return ← workerSelect e ([step, (``Option.casesOn, 1)])
    let arm := if phase.getId == `fieldEnd then 1 else 0
    let common := [step, (``Option.casesOn, arm), step, success, (``Option.casesOn, 0), step]
    if phase.getId == `fieldApply then return ← workerSelect e (common ++ [step])
    if phase.getId == `fieldPi then return ← workerSelect e (common.take 5)
    return ← workerSelect e (common ++ [(``MBody.bind, 1)])
  if phase.getId == `parameters then
    let some e := (← getConstInfo ``Engine.projection_type_loop0.member).value? | throwError "missing projection loop"
    return ← workerSelect e ([step, (``Option.casesOn, 1)])
  if phase.getId == `lambdaLoop || phase.getId == `piLoop then
    let owner := if phase.getId == `lambdaLoop then
      ``Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member
    else ``Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member
    let some e := (← getConstInfo owner).value? | throwError "missing binder loop"
    let no := (``dite, 0)
    return ← workerSelect e ([step, no, step, success, no, step, step, no, step, success,
      step, success, step, step, (``Sum.casesOn, 1)])
  if phase.getId == `projectionType then
    let some e := (← getConstInfo ``Engine.projection_type.member).value? | throwError "missing projection type body"
    return ← workerSelect e ([step, success, step, step, (``nbe.Val.casesOn, 7), (``nbe.Head.casesOn, 0),
      (``dite, 0), step, success, step])
  if phase.getId == `tryProject then
    let some e := (← getConstInfo ``Engine.try_project.member).value? | throwError "missing try_project body"
    return ← workerSelect e ([step, step, step])
  if phase.getId == `incrementRead || phase.getId == `incrementResume then
    let some e := (← getConstInfo ``Engine.increment_operand_loop.member).value? | throwError "missing increment loop"
    let start := (``MBody.bind, 1)
    if phase.getId == `incrementRead then return ← workerSelect e ([step, step, start])
    return ← workerSelect e ([step, step, step, start, (``Sum.casesOn, 1)])
  if phase.getId == `quotTest || phase.getId == `quotResume || phase.getId == `quotFinish then
    let some e := (← getConstInfo ``Engine.quot.member).value? | throwError "missing quotient body"
    let start := (``MBody.bind, 1)
    let major := List.replicate 6 step ++ [(``dite, 0)] ++ List.replicate 4 step ++
      [(``core.result.Result.casesOn, 1), step, step, (``nbe.Val.casesOn, 7), (``nbe.Head.casesOn, 0),
        (``nbe.Class.casesOn, 3), step, step, (``dite, 0)] ++ List.replicate 4 step
    if phase.getId == `quotTest then return ← workerSelect e (major ++ [start])
    if phase.getId == `quotResume then return ← workerSelect e (major ++ [step])
    return ← workerSelect e (major ++ [step, step])
  if phase.getId == `arithArgs || phase.getId == `arithResume || phase.getId == `arithCompute then
    let some e := (← getConstInfo ``Engine.native_arithmetic.member).value? | throwError "missing arithmetic body"
    let no := (``dite, 0)
    let someVal := (``Option.casesOn, 0)
    let args := [step, no, step, step, no, step, step, step, someVal, step, someVal, yes]
    if phase.getId == `arithArgs then return ← workerSelect e args
    let resume := args ++ List.replicate 8 step
    if phase.getId == `arithResume then return ← workerSelect e resume
    return ← workerSelect e (resume ++ [step, (``Sum.casesOn, 1), success, someVal])
  if phase.getId == `checkedNode then
    let some e := (← getConstInfo ``Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member).value?
      | throwError "missing checked type closure"
    return ← workerSelect e ([step, step])
  if phase.getId == `typeBinder then
    let some e := (← getConstInfo ``Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member).value? | throwError "missing type level body"
    let arm ← workerSelect e ([step, success, step, step, (``nbe.Val.casesOn, 5)])
    return ← lambdaTelescope arm fun xs body => mkLambdaFVars (xs.filter fun x => body.containsFVar x.fvarId!) body
  if phase.getId == `coldStuck then
    let some e := (← getConstInfo ``Engine.conv_cold.member).value? | throwError "missing cold conversion body"
    let left := (``Sum.casesOn, 1)
    return ← workerSelect e ([step, step, step, step, left, step, step, step, step, left, (``MBody.bind, 1)])
  if phase.getId == `coldInfer then
    let some e := (← getConstInfo ``Engine.conv_cold.member).value? | throwError "missing cold conversion body"
    let left := (``Sum.casesOn, 1)
    return ← workerSelect e ([step, step, step, step, left, step, step, step, step, left, step, left,
      (``MBody.bind, 1)])
  if phase.getId == `cold then
    let some e := (← getConstInfo ``Engine.conv_cold.member).value? | throwError "missing cold conversion body"
    let left := (``Sum.casesOn, 1)
    let pre := [step, step, step, step, left, step, step, step, step, left, step, left, step, left]
    return ← workerSelect e (pre ++ [step, success, (``Option.casesOn, 1), step, step, step, step, (``MBody.bind, 1)])
  let some e := (← getConstInfo ``Engine.infer_compound.member).value? | throwError "missing infer_compound body"
  let shared := [step, (``scope_backend.PackedKind.casesOn, 6), step, step, step, step, step, step, step,
    (``dite, 0), (``MBody.bind, 1), yes, yes, step, step, yes, step]
  match phase.getId with
  | `domain => workerSelect e shared
  | `argument => workerSelect e (shared ++ [step, success, step, success, step, success, step, success])
  | `letTail => workerSelect e ([step, (``scope_backend.PackedKind.casesOn, 3), step, step, step, step,
      step, step, step, (``Sum.casesOn, 1)])
  | `spine => workerSelect e (shared.take 10 ++ [step, (``Sum.casesOn, 1)])
  | _ => throwError "unknown compound branch"

open Lean Meta Elab Term in
local elab "worker_eval_body " phase:ident : term => do
  let step := (``MBody.bind, 0)
  let success := (``core.result.Result.casesOn, 1)
  let yes := (``dite, 1)
  if [`etaTyped, `etaInduct, `etaCtor, `etaTest, `etaFinish].contains phase.getId then
    let some e := (← getConstInfo ``Engine.structure_eta.member).value? | throwError "missing eta body"
    let start := (``MBody.bind, 1)
    let left := (``Sum.casesOn, 1)
    let neutral := (``nbe.Val.casesOn, 7)
    let no := (``dite, 0)
    let typed := [step, step, neutral, step, step, (``dite, 1), step, step, left]
    let induct := typed ++ [step, success, step, step, neutral, (``nbe.Head.casesOn, 0), no, step,
      success, step, success, (``env.Kind.casesOn, 3)]
    let ctor := induct ++ [step, left, step, left, step, step, success, (``env.Kind.casesOn, 2)]
    if phase.getId == `etaTyped then return ← workerSelect e typed
    if phase.getId == `etaInduct then return ← workerSelect e induct
    if phase.getId == `etaCtor then return ← workerSelect e ctor
    if phase.getId == `etaTest then return ← workerSelect e (ctor ++ [step, step, step, no, start])
    return ← workerSelect e (ctor ++ [step, step, step, no, step, left])
  if [`cgHead, `cgProject, `cgSpines, `cgBinder].contains phase.getId then
    let some e := (← getConstInfo ``Engine.congruent_step.member).value? | throwError "missing congruence step"
    let start := (``MBody.bind, 1)
    let view := List.replicate 4 step
    let neutral := view ++ [start, (``nbe.Val.casesOn, 7), (``nbe.Val.casesOn, 7)] ++
      List.replicate 4 step ++ [(``dite, 0)]
    if phase.getId == `cgHead then return ← workerSelect e (view ++ [start])
    if phase.getId == `cgProject then return ← workerSelect e (neutral ++ [start])
    if phase.getId == `cgSpines then return ← workerSelect e (neutral ++ [step])
    return ← workerSelect e (view ++ [step, (``Sum.casesOn, 1)])
  if [`deltaProbe, `deltaElim, `deltaDefs, `deltaRank, `deltaPair, `deltaFinish, `deltaProj].contains phase.getId then
    let some e := (← getConstInfo ``Engine.conv_delta.member).value? | throwError "missing delta body"
    let start := (``MBody.bind, 1)
    let left := (``Sum.casesOn, 1)
    let reduce := [step, step, step, left]
    let probe := reduce ++ reduce
    let elim := probe ++ [step, step, step, step, left, step, (``core.result.Result.casesOn, 1), (``Option.casesOn, 1)]
    let defs := elim ++ reduce ++ reduce ++ List.replicate 4 step
    let both := defs ++ [start, yes, yes] ++ List.replicate 5 step
    if phase.getId == `deltaProbe then return ← workerSelect e probe
    if phase.getId == `deltaElim then return ← workerSelect e elim
    if phase.getId == `deltaDefs then return ← workerSelect e (defs ++ [start])
    if phase.getId == `deltaRank then return ← workerSelect e (both ++ [start])
    if phase.getId == `deltaPair then return ← workerSelect e (both ++ [step])
    if phase.getId == `deltaFinish then return ← workerSelect e (defs ++ [step, left])
    return ← workerSelect e (defs ++ [step, left, step, left])
  if [`appRoute, `appNeutral, `appLambda].contains phase.getId then
    let some e := (← getConstInfo ``Engine.eval_app_loop3.member).value? | throwError "missing application body"
    let next := (``MBody.bind, 0)
    let first := (``MBody.bind, 1)
    let route := [(``dite, 1), next, next, first]
    let neutral := route ++ [(``nbe.Val.casesOn, 7)]
    if phase.getId == `appRoute then return ← workerSelect e route
    if phase.getId == `appNeutral then return ← workerSelect e neutral
    return ← workerSelect e (route ++ [(``nbe.Val.casesOn, 6)])
  if [`unaryApp, `spineApp].contains phase.getId then
    let some e := (← getConstInfo ``Engine.eval_app.member).value? | throwError "missing eval_app body"
    let front := List.replicate 4 step
    if phase.getId == `unaryApp then return ← workerSelect e (front ++ [yes])
    return ← workerSelect e (front ++ [(``dite, 0)])
  if [`convHead, `convPi, `convNeutral, `convProj, `convFinish].contains phase.getId then
    let some e := (← getConstInfo ``Engine.conv_step.member).value? | throwError "missing conversion step"
    let start := (``MBody.bind, 1)
    let left := (``Sum.casesOn, 1)
    let front := List.replicate 4 step
    let pi := front ++ [step, left]
    let neutral := pi ++ List.flatten (List.replicate 3 ([step, step, step, left])) ++ List.replicate 4 step
    let proj := neutral ++ [start, (``dite, 1), step, step, (``dite, 0), step, step, step, (``dite, 0), step, step]
    if phase.getId == `convHead then return ← workerSelect e (front ++ [start])
    if phase.getId == `convPi then return ← workerSelect e pi
    if phase.getId == `convNeutral then return ← workerSelect e (neutral ++ [start])
    if phase.getId == `convProj then return ← workerSelect e proj
    return ← workerSelect e (neutral ++ [step])
  throwError "unknown evaluator branch"

private noncomputable def workerBeta := worker_branch_body argument
private noncomputable def workerBetaDomain := worker_branch_body domain

private noncomputable def workerLetTail := worker_branch_body letTail
private noncomputable def workerSpineTail := worker_branch_body spine

private theorem worker_let_tail (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32)
    (p : scope_backend.PackedNode) (next : nbe.Engine) (value body : U32) (letTy : Option nbe.V)
    (front : CompoundKept p en next) (ready : TEUCFrame.holds t ev c next) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        workerPhys Engine.infer_compound.index (en, ck, env₁, e, p) out ∧
        workerNames Engine.infer_compound.index (en, ck, env₁, e, p) out ∧
        workerKey Engine.infer_compound.index (en, ck, env₁, e, p) out)
      (workerLetTail (en, ck, env₁, e, p) (next, value, body, letTy)) := by
  intro calls ih q out rest run legal
  unfold workerLetTail at run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial⟩
  have front := front.thenKept (d := next)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound front
  case' Ok =>
    obtain ⟨_, cut⟩ := child.1
    have legal := allReplies_suffix (cut ▸ legal)
    cases letTy with
    | none =>
      obtain ⟨⟨_, extended⟩, extend, run⟩ := bind_lift_ok run
      have fixed := (WF.nbe.Engine.extend.teuc_wf t ev c _ _ _ _ post.1.2 extend).2
      have added := front.thenKept (d := extended)
        ⟨fun t ht h => (nbe.Engine.extend.phys_kept t _ _ _ _ extend ht h).2,
          fun ctx ht hk h => (nbe.Engine.extend.names_kept ctx _ _ _ _ extend ht hk h).2,
          (nbe.Engine.extend.key_kept _ _ _ _ _ extend rfl).2⟩
      have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
      exact ⟨fun t ht h hp _ => tail.2.1 t ht (added.1 t ht h hp),
        fun ctx ht hk h _ => tail.2.2.1 ctx ht hk (added.2.1 ctx ht hk h),
        fun k h => tail.2.2.2 k (added.2.2.trans h)⟩
    | some tyVal =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨_, wrapped⟩, hwrap, run⟩ := bind_lift_ok run
      have fixed1 := (WF.nbe.Engine.neutral_apply_head.teuc_wf t ev c _ _ _ _ post.1.2 hwrap).2
      have added1 := front.thenKept (d := wrapped)
        ⟨fun t ht h => (nbe.Engine.neutral_apply_head.phys_kept t _ _ _ _ hwrap ht h).2,
          fun ctx ht hk h => (nbe.Engine.neutral_apply_head.names_kept ctx _ _ _ _ hwrap ht hk h trivial).2,
          (nbe.Engine.neutral_apply_head.key_kept _ _ _ _ _ hwrap rfl).2⟩
      obtain ⟨⟨_, extended⟩, extend, run⟩ := bind_lift_ok run
      have fixed := (WF.nbe.Engine.extend.teuc_wf t ev c _ _ _ _ fixed1 extend).2
      have added := added1.thenKept (d := extended)
        ⟨fun t ht h => (nbe.Engine.extend.phys_kept t _ _ _ _ extend ht h).2,
          fun ctx ht hk h => (nbe.Engine.extend.names_kept ctx _ _ _ _ extend ht hk h).2,
          (nbe.Engine.extend.key_kept _ _ _ _ _ extend rfl).2⟩
      have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
      exact ⟨fun t ht h hp _ => tail.2.1 t ht (added.1 t ht h hp),
        fun ctx ht hk h _ => tail.2.2.1 ctx ht hk (added.2.1 ctx ht hk h),
        fun k h => tail.2.2.2 k (added.2.2.trans h)⟩

private theorem worker_compound_let (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) : WorkerCompoundArm own t ev c .Let := by
  open_worker_compound
  have kept := WorkerKept.refl en
  obtain ⟨dom, unary, run⟩ := bind_lift_ok run
  have domBound : ∀ t, KeepsPhys.keeps t p → dom.val < termLen t.scope := by
    cases Result.ok_injective unary
    exact fun _ hp => hp.2.2.2.2.1 kind
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, extra, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ extra
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨value, _, run⟩ := bind_lift_ok run
  obtain ⟨body, _, run⟩ := bind_lift_ok run
  obtain ⟨route, after, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have front : CompoundKept p en en := ⟨fun _ _ h _ => h, kept.2⟩
  by_cases check : ck = true
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)
    cases Result.ok_injective ret
    exact worker_let_tail own t ev c en ck env₁ e p _ value body none front ready calls ih _ _ _ run legal
  replace guardRun := (evalWith_dite_pos check).symm.trans guardRun
  let_guard_child
  obtain ⟨⟨r, checked⟩, mid, step, guardRun⟩ := bind_call_ok guardRun
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial, trivial⟩
  have front : CompoundKept p en checked :=
    ⟨fun t ht h hp => (post.2.1 t ht (front.1 t ht h hp) (domBound t hp)).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk (front.2.1 ctx ht hk h)).2,
      (post.2.2.2 _ front.2.2).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok guardRun).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound front
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : TEUCFrame.holds t ev c checked := post.1.2
  iterate 2 let_guard_child
  obtain ⟨⟨r, last⟩, _, call, guardRun⟩ := bind_call_ok guardRun
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨ready, trivial, trivial⟩
  have front := front.thenKept (d := last)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok guardRun
  cases r with
  | Err _ =>
    cases Result.ok_injective ret
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_compound front
  | Ok b =>
    cases b
    · obtain ⟨⟨_, _⟩, diag, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h hp he => ⟨trivial,
          (nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ diag ht (front.1 t ht h hp) he).2⟩,
        fun ctx ht hk h _ => ⟨trivial,
          (nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ diag ht hk (front.2.1 ctx ht hk h) trivial).2⟩,
        fun k h => ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.key_kept k _ _ _ diag (front.2.2.trans h)).2⟩⟩
    cases Result.ok_injective ret
    obtain ⟨_, cut⟩ := child.1
    have legal := allReplies_suffix (cut ▸ legal)
    have ready : TEUCFrame.holds t ev c last := post.1.2
    exact worker_let_tail own t ev c en ck env₁ e p _ value body (some _) front ready calls ih _ _ _ run legal

private abbrev WorkerPeel :=
  (U32 × scope_backend.PackedNode × Slice U32) × Std.Array U32 16#usize × alloc.vec.Vec U32

private abbrev WorkerSpine :=
  nbe.Engine × U32 × scope_backend.PackedNode × Slice U32 × nbe.EnvId × Usize

private def WorkerAppDone (x : In Engine.infer_compound.index) (out : WorkerInferAnswer) : Prop :=
  workerPhys Engine.infer_compound.index x out ∧ workerNames Engine.infer_compound.index x out ∧
    workerKey Engine.infer_compound.index x out

private theorem worker_app_done {en next : nbe.Engine} {ck : Bool} {env₁ : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {r : core.result.Result nbe.V nbe.Fail}
    (kept : CompoundKept p en next) :
    WorkerAppDone (en, ck, env₁, e, p) (r, next) := by
  cases r <;> return_compound kept

set_option hygiene false in
local macro "worker_beta_extend" : tactic => `(tactic| (
  obtain ⟨⟨_, extended⟩, extend, run⟩ := bind_lift_ok run
  have fixed := (WF.nbe.Engine.extend.teuc_wf t ev c _ _ _ _ ready extend).2
  have added := front.thenKept (d := extended)
    ⟨fun t ht h => (nbe.Engine.extend.phys_kept t _ _ _ _ extend ht h).2,
      fun ctx ht hk h => (nbe.Engine.extend.names_kept ctx _ _ _ _ extend ht hk h).2,
      (nbe.Engine.extend.key_kept _ _ _ _ _ extend rfl).2⟩
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have tail := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial⟩
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  cases Result.ok_injective ret
  exact worker_app_done (added.thenKept (d := last)
    ⟨fun t ht h => (tail.2.1 t ht h).2, fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2,
      (tail.2.2.2 _ rfl).2⟩)))

private theorem worker_beta (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32)
    (p : scope_backend.PackedNode) (args : WorkerPeel) (binder : U32 × U32)
    (dom : nbe.V) (start : nbe.Engine) (bt : nbe.V)
    (bodyBound : ∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
      binder.2.val < termLen t.scope)
    (argBounds : ∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
      SliceIn (termLen t.scope) args.1.2.2) :
    MBodySpec (workerSpec own t ev c)
      (fun q route _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c start → CompoundKept p en start →
        Sum.elim (fun _ => False) (WorkerAppDone (en, ck, env₁, e, p)) route)
      (workerBeta (en, ck, env₁, e, p) args binder dom (.Ok bt, start) bt) := by
  intro calls ih q route rest run legal ready front
  unfold workerBeta at run
  obtain ⟨a, read, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, eager, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ eager
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, first⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial, trivial⟩
  have front := front.thenKept (d := first)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨⟨second, verdict⟩, after, checkRun, run⟩ := MBody.evalWith_bind_ok run
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok checkRun).1
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact worker_app_done front
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨_, _⟩, _, call, checkRun⟩ := bind_call_ok checkRun
  have comparison := ih _ _ _ _ _ call
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok checkRun
  cases Result.ok_injective ret
  have conv := comparison.2 legal ⟨post.1.2, trivial, trivial⟩
  have front := front.thenKept (d := second)
    ⟨fun t ht h => (conv.2.1 t ht h).2, fun ctx ht hk h => (conv.2.2.1 ctx ht hk h).2,
      (conv.2.2.2 _ rfl).2⟩
  obtain ⟨_, cut⟩ := comparison.1
  have legal := allReplies_suffix (cut ▸ legal)
  cases verdict with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact worker_app_done front
  | Ok matched =>
    by_cases same : matched = true
    · replace run := (evalWith_dite_pos same).symm.trans run
      obtain ⟨⟨closed, tested⟩, test, run⟩ := bind_lift_ok run
      have ready := (WF.nbe.Engine.closed.teuc_wf t ev c { second with eager := start.eager } _ _ conv.1.2 test).2
      have front := front.thenKept (d := tested)
        ⟨fun t ht h => (nbe.Engine.closed.phys_kept t _ _ _ test ht h).2,
          fun ctx ht hk h => (nbe.Engine.closed.names_kept ctx _ _ _ test ht hk h).2,
          (nbe.Engine.closed.key_kept _ _ _ _ test rfl).2⟩
      by_cases done : closed = true
      · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos done).symm.trans run)).1
        exact worker_app_done front
      replace run := (evalWith_dite_neg done).symm.trans run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨_, _, mask, run⟩ := bind_body_ok run
      obtain ⟨_, cut⟩ := body_prefix _ _ mask
      have legal := allReplies_suffix (cut ▸ legal)
      obtain ⟨bit, _, run⟩ := bind_lift_ok run
      by_cases used : (bit != 0#u64) = true
      · replace run := (evalWith_dite_pos used).symm.trans run
        obtain ⟨⟨r, next⟩, _, step, run⟩ := bind_call_ok run
        have child := ih _ _ _ _ _ step
        have post := child.2 legal ⟨ready, trivial, trivial⟩
        have front := front.thenKept (d := next)
          ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
            (post.2.2.2 _ rfl).2⟩
        cases r
        case Err =>
          cases Result.ok_injective (MBody.evalWith_lift_ok run).1
          exact worker_app_done front
        obtain ⟨_, cut⟩ := child.1
        have legal := allReplies_suffix (cut ▸ legal)
        have ready := post.1.2
        worker_beta_extend
      replace run := (evalWith_dite_neg used).symm.trans run
      worker_beta_extend
    replace run := (evalWith_dite_neg same).symm.trans run
    obtain ⟨⟨retry, last⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨conv.1.2, trivial, trivial, trivial⟩
    have front := front.thenKept (d := last)
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases retry
    case Err =>
      cases Result.ok_injective ret
      exact worker_app_done front
    obtain ⟨⟨_, _⟩, push, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, diag, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨?_, ?_, fun k h => ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.key_kept k _ _ _ diag
      (nbe.Engine.push.key_kept k _ _ _ push (front.2.2.trans h)).2).2⟩⟩
    · intro t ht h hp he
      have added := (nbe.Engine.push.phys_kept t _ _ _ push ht (front.1 t ht h hp) (bodyBound t ht h hp)).2
      exact ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ diag ht added
        ⟨he, (argBounds t ht h hp).mem (slice_index_mem_fact t read)⟩).2⟩
    · intro ctx ht hk h _
      have added := (nbe.Engine.push.names_kept ctx _ _ _ push ht hk (front.2.1 ctx ht hk h) trivial).2
      exact ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ diag ht hk added trivial).2⟩

private def WorkerPending (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (p : scope_backend.PackedNode) (s : WorkerSpine) : Prop :=
  TEUCFrame.holds t ev c s.1 ∧
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
    KeepsPhys.keeps t s.1 ∧ KeepsPhys.keeps t s.2.2.1 ∧ SliceIn (termLen t.scope) s.2.2.2.1) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx p →
    KeepsNames.keeps ctx s.1 ∧ KeepsNames.keeps ctx s.2.2.1) ∧
  (s.1.env, s.1.known, s.1.context, s.1.params, s.1.locals) = (en.env, en.known, en.context, en.params, en.locals)

private def WorkerAppRoute (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (x : In Engine.infer_compound.index) (route : WorkerSpine ⊕ WorkerInferAnswer) : Prop :=
  Sum.elim (WorkerPending t ev c x.1 x.2.2.2.2) (WorkerAppDone x) route

-- The final application loop uses both the original and the returned engine's
-- packed and extra slices, and the argument bounds returned by the first loop.
set_option hygiene false in
local macro "worker_spine_enter" : tactic => `(tactic| (
  obtain ⟨⟨r, inferred⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have headPost := child.2 legal ⟨pending.1, trivial, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h hp _ => headPost.2.1 t ht (pending.2.1 t ht h hp).1,
      fun ctx ht hk h hp => headPost.2.2.1 ctx ht hk (pending.2.2.1 ctx ht hk h hp).1,
      fun k h => headPost.2.2.2 k (pending.2.2.2.trans h)⟩
  case' Ok =>
    obtain ⟨_, cut⟩ := child.1
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨choice, _, loop, run⟩ := bind_call_ok run
    have tail := (ih _ _ _ _ _ loop).2 legal (by
      repeat' first | exact headPost.1.2 | exact ready.2.1 | exact ready.2.2.1 | exact pending.1.2.1 | exact pending.1.2.2.1 | exact trivial | constructor)))

private theorem worker_spine_tail (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32)
    (p : scope_backend.PackedNode) (binary : U32 × U32) (args : WorkerPeel) (spine : WorkerSpine)
    (ready : TEUCFrame.holds t ev c en) (pending : WorkerPending t ev c en p spine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        WorkerAppDone (en, ck, env₁, e, p) out)
      (workerSpineTail (en, ck, env₁, e, p) binary args spine) := by
  intro calls ih q out rest run legal
  unfold workerSpineTail at run
  worker_spine_enter
  have phys := fun t ht h hp he =>
    let a := pending.2.1 t ht h hp
    tail.2.1 t ht (headPost.2.1 t ht a.1).2 hp a.2.1 trivial
      a.1.2.2.2.1 a.1.2.2.2.2.1 he a.2.2
  have names := fun ctx ht hk h hp =>
    let a := pending.2.2.1 ctx ht hk h hp
    tail.2.2.1 ctx ht hk (headPost.2.2.1 ctx ht hk a.1).2 hp a.2
      h.2.1 a.1.2.2.1 a.1.2.2.2.1 a.1.2.1
  have key := fun k (h : (en.env, en.known, en.context, en.params, en.locals) = k) =>
    let same := pending.2.2.2.trans h
    tail.2.2.2 k (headPost.2.2.2 k same).2 (congrArg Prod.fst h)
      (congrArg (fun x => x.2.2.1) h) (congrArg Prod.fst same) (congrArg (fun x => x.2.2.1) same)
  have ret := (MBody.evalWith_lift_ok run).1
  cases choice <;> cases Result.ok_injective ret <;> exact ⟨phys, names, key⟩

set_option hygiene false in
local macro "worker_first_loop" : tactic => `(tactic| (
  obtain ⟨choice, _, step, guardRun⟩ := bind_call_ok guardRun
  have post := (ih _ _ _ _ _ step).2 legal (by
    repeat' first | exact ready | exact ready.2.1 | exact ready.2.2.1 | exact trivial | constructor)
  have phys := fun t ht h hp =>
    post.2.1 t ht h hp (peeled.2.1 t ht h hp).2.1 (peeled.2.1 t ht h hp).2.2
  have names := fun ctx ht hk h hp =>
    post.2.2.1 ctx ht hk h hp (peeled.2.2.1 ctx ht hk h hp).2 h.2.1
  have key := post.2.2.2 _ rfl rfl rfl
  have ret := (MBody.evalWith_lift_ok guardRun).1
  cases choice with
  | inl _ =>
    cases Result.ok_injective ret
    exact ⟨fun t ht h hp _ => (phys t ht h hp).1, names,
      fun k h => (by cases h; exact key)⟩
  | inr s =>
    cases Result.ok_injective ret
    refine ⟨post.1.1, ?_, ?_, key.1⟩
    · intro t ht h hp
      have a := phys t ht h hp
      exact ⟨a.1.1, a.1.2.2.1, a.2⟩
    · intro ctx ht hk h hp
      have a := names ctx ht hk h hp
      exact ⟨a.1, a.2.2.1⟩))

private theorem worker_beta_domain (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine) (ck : Bool) (env₁ : nbe.EnvId) (e : U32)
    (p : scope_backend.PackedNode) (args : WorkerPeel) (binder : U32 × U32)
    (peeled : WorkerPending t ev c en p
      (en, args.1.1, args.1.2.1, args.1.2.2, env₁, args.1.2.2.len))
    (headBound : ∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
      args.1.1.val < termLen t.scope)
    (lam : args.1.2.1.kind = .Lam) (binary : args.1.2.1.binary = .ok binder) :
    MBodySpec (workerSpec own t ev c)
      (fun q route _ => AllReplies (LegalReply pureClosures own) q →
        WorkerAppRoute t ev c (en, ck, env₁, e, p) route)
      (workerBetaDomain (en, ck, env₁, e, p) args binder) := by
  intro calls ih q route rest run legal
  unfold workerBetaDomain at run
  obtain ⟨hd, hb⟩ := packed_binary_fact t (d := binder.1) (b := binder.2) binary
  have bounds : ∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
      binder.1.val < termLen t.scope ∧ binder.2.val < termLen t.scope := by
    intro t ht h hp
    have both := ((peeled.2.1 t ht h hp).2.1.2.2.1 lam)
    rw [hd, hb] at both
    exact both
  have ready : TEUCFrame.holds t ev c en := peeled.1
  have kept := WorkerKept.refl en
  worker_compound_child
  obtain ⟨⟨r, checked⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready, trivial, trivial, trivial⟩
  have front : CompoundKept p en checked :=
    ⟨fun t ht h hp => (post.2.1 t ht (kept.1 t ht h) (bounds t ht h hp).1).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h)).2,
      (post.2.2.2 _ kept.2.2).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact worker_app_done front
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨post.1.2, trivial, trivial⟩
  have front := front.thenKept (d := next)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact worker_app_done front
  rename_i dom
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have ready : TEUCFrame.holds t ev c next := post.1.2
  worker_under_post
  cases res with
  | Err _ =>
    obtain ⟨⟨_, _⟩, annotate, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact worker_app_done (p := p) (en := en)
      ⟨fun t ht h hp =>
        (nbe.diagnostic.Engine.source_binder.phys_kept t _ _ _ annotate ht (ended.1.1 t ht h hp)
          (headBound t ht h hp)).2,
        fun ctx ht hk h =>
          (nbe.diagnostic.Engine.source_binder.names_kept ctx _ _ _ annotate ht hk (ended.1.2.1 ctx ht hk h)).2,
        (nbe.diagnostic.Engine.source_binder.key_kept _ _ _ _ annotate ended.1.2.2).2⟩
  | Ok bt =>
    have done := worker_beta own t ev c en ck env₁ e p args binder dom final bt
      (fun t ht h hp => (bounds t ht h hp).2) (fun t ht h hp => (peeled.2.1 t ht h hp).2.2)
      calls ih _ _ _ run legal ended.2 ended.1
    cases route
    · exact False.elim done
    exact done

private theorem worker_lam_kind {k : scope_backend.PackedKind}
    (test : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k .Lam = .ok true) :
    k = .Lam := by
  cases k <;> first | rfl | cases Result.ok_injective test

private theorem worker_compound_app (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerCompoundArm own t ev c .App := by
  open_worker_compound
  obtain ⟨⟨f, a⟩, binary, run⟩ := bind_lift_ok run
  obtain ⟨buf, update, run⟩ := bind_lift_ok run
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨args, live, peel, run⟩ := bind_body_ok run
  have src := Ext.view_peel_apps_from_src (evalTransferWF_of_teuc hst ready) observe legal peel
  obtain ⟨_, cut⟩ := body_prefix _ _ peel
  have legal := allReplies_suffix (cut ▸ legal)
  have bounds : ∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t p →
      args.1.1.val < termLen t.scope ∧ SliceIn (termLen t.scope) args.1.2.2 := by
    intro t ht h hp
    have hv := nbe.Engine.view.phys_kept t en view observe ht h
    have ha : a.val < termLen t.scope := (packed_binary_fact t binary).2 ▸ (hp.2.1 kind).2
    exact peel_bounds_fact t src hv ht rfl (by decide) (array_update_bufIn_fact t update ha BufIn.zero)
  have peeled : WorkerPending t ev c en p
      (en, args.1.1, args.1.2.1, args.1.2.2, env₁, args.1.2.2.len) := by
    refine ⟨ready, ?_, ?_, rfl⟩
    · intro t ht h hp
      have hv := nbe.Engine.view.phys_kept t en view observe ht h
      exact ⟨h, (nbe.View.peel_apps_from.phys_kept t _ _ _ _ _ _ src ht hv).1.2.1,
        (bounds t ht h hp).2⟩
    · intro ctx ht hk h _
      have hv := nbe.Engine.view.names_kept ctx en view observe ht hk h
      exact ⟨h, (nbe.View.peel_apps_from.names_kept ctx _ _ _ _ _ _ src ht hk hv).1.2.1⟩
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases over : depth > en.depth_limit
  · obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans run)
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ _ => nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h,
      fun ctx ht hk h _ => nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h,
      fun k h => nbe.Engine.fail_depth_limit.key_kept k _ _ failRun h⟩
  replace run := (evalWith_dite_neg over).symm.trans run
  obtain ⟨route, after, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have post : WorkerAppRoute t ev c (en, ck, env₁, e, p) route := by
    by_cases check : ck = true
    · replace guardRun := (evalWith_dite_pos check).symm.trans guardRun
      by_cases one : args.1.2.2.len = 1#usize
      · replace guardRun := (evalWith_dite_pos one).symm.trans guardRun
        obtain ⟨k, getKind, guardRun⟩ := bind_lift_ok guardRun
        obtain ⟨lam, test, guardRun⟩ := bind_lift_ok guardRun
        by_cases beta : lam = true
        · replace guardRun := (evalWith_dite_pos beta).symm.trans guardRun
          obtain ⟨binder, binary, guardRun⟩ := bind_lift_ok guardRun
          have lamKind := (packed_kind_fact t getKind).trans
            (worker_lam_kind (test.trans (congrArg Result.ok beta)))
          exact worker_beta_domain own t ev c en ck env₁ e p args binder peeled
            (fun t ht h hp => (bounds t ht h hp).1) lamKind binary calls ih _ _ _ guardRun legal
        cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg beta).symm.trans guardRun)).1
        exact peeled
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg one).symm.trans guardRun)).1
      exact peeled
    replace guardRun := (evalWith_dite_neg check).symm.trans guardRun
    worker_first_loop
  cases route with
  | inr _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact post
  | inl spine =>
    have pending : WorkerPending t ev c en p spine := post
    have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
    obtain ⟨_, cut⟩ := member_prefix consumed _ _ guardRun
    have legal := allReplies_suffix (cut ▸ legal)
    exact worker_spine_tail own t ev c en ck env₁ e p (f, a) args spine ready pending calls ih _ _ _ run legal

private theorem Worker.Engine.infer_compound (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.infer_compound.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.infer_compound.index x)
      (members Engine.infer_compound.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.infer_compound own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, ck, env₁, e, p⟩
  rw [show members Engine.infer_compound.index = Engine.infer_compound.member from
    member_eq% Engine.infer_compound.index] at run
  unfold Engine.infer_compound.member at run
  obtain ⟨kind, observe, run⟩ := bind_lift_ok run
  have same := packed_kind_fact t observe
  cases kind
  case App => exact worker_compound_app own t ev c hst en ck env₁ e p same calls ih q out rest run legal ready.1
  case Lam => exact worker_compound_lam own t ev c en ck env₁ e p same calls ih q out rest run legal ready.1
  case Pi => exact worker_compound_pi own t ev c hst en ck env₁ e p same calls ih q out rest run legal ready.1
  case Let => exact worker_compound_let own t ev c en ck env₁ e p same calls ih q out rest run legal ready.1
  case Proj => exact worker_compound_proj own t ev c hst en ck env₁ e p same calls ih q out rest run legal ready.1
  all_goals exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

local macro "return_worker_kept " kept:ident : tactic => `(tactic| (
  exact ⟨fun t ht h => ⟨trivial, $kept.1 t ht h⟩, fun ctx ht hk h => ⟨trivial, $kept.2.1 ctx ht hk h⟩,
    fun k h => ⟨trivial, $kept.2.2.trans h⟩⟩))

set_option hygiene false in
local macro "worker_decl_read " input:term " with " stop:tactic : tactic => `(tactic| (
  obtain ⟨⟨r, first⟩, _, decl, run⟩ := bind_body_ok run
  have src := Ext.decl_src (evalTransferWF_of_teuc hst $input) legal decl
  have found : WorkerKept _ first :=
    ⟨fun t ht h => (nbe.Engine.decl.phys_kept t _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.decl.names_kept ctx _ _ _ src ht hk h).2,
      (nbe.Engine.decl.key_kept _ _ _ _ src rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    $stop:tactic
  rename_i d
  obtain ⟨_, cut⟩ := body_prefix _ _ decl
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := (WF.nbe.Engine.decl.teuc_wf t ev c _ _ _ $input src).2))

private theorem Worker.Engine.const_type (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.const_type.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.const_type.index x)
      (members Engine.const_type.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.const_type own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, n, ls⟩
  rw [show members Engine.const_type.index = Engine.const_type.member from member_eq% Engine.const_type.index] at run
  unfold Engine.const_type.member at run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some => quiet_worker run
  worker_decl_read ready.1 with (return_worker_kept found)
  have wf := evalTransferWF_of_teuc hst fixed
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨levels, _, run⟩ := bind_lift_ok run
  by_cases mismatch : (d.params.len != levels.len) = true
  · replace run := (evalWith_dite_pos mismatch).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, err, run⟩ := bind_body_ok run
    have msg := Ext.universe_arity_src wf legal err
    obtain ⟨⟨_, last⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    have stopped : WorkerKept first last := by
      refine ⟨?_, ?_, (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩
      · intro t ht h
        refine (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h ?_).2
        intro f conv
        cases Result.ok_injective conv
        exact error.universe_arity.phys_kept t _ _ _ _ _ msg ht
      intro ctx ht hk h
      refine (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h ?_).2
      exact fun _ conv => names_from_error conv
    have done := found.trans stopped
    return_worker_kept done
  replace run := (evalWith_dite_neg mismatch).symm.trans run
  obtain ⟨⟨r, next⟩, _, sub, run⟩ := bind_body_ok run
  have root := Ext.subst_root_src wf legal sub
  have front := found.trans (d := next)
    ⟨fun t ht h => (nbe.Engine.subst_root.phys_kept t _ _ _ _ root ht h).2,
      fun ctx ht hk h => (nbe.Engine.subst_root.names_kept ctx _ _ _ _ root ht hk h).2,
      (nbe.Engine.subst_root.key_kept _ _ _ _ _ root rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_worker_kept front
  obtain ⟨_, cut⟩ := body_prefix _ _ sub
  have legal := allReplies_suffix (cut ▸ legal)
  have ready := (WF.nbe.Engine.subst_root.teuc_wf t ev c _ _ _ _ fixed root).2
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready, trivial, trivial⟩
  have done := front.trans (d := last)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Err =>
    cases Result.ok_injective ret
    return_worker_kept done
  obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  split at ret
  · cases Result.ok_injective ret
    return_worker_kept done
  obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  return_worker_kept done

private theorem Worker.Engine.value_type (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.value_type.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.value_type.index x)
      (members Engine.value_type.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.value_type own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v⟩
  rw [show members Engine.value_type.index = Engine.value_type.member from member_eq% Engine.value_type.index] at run
  unfold Engine.value_type.member at run
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨node, seen, run⟩ := bind_lift_ok run
  suffices post : WorkerKept en out.2 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, post.1 t ht h⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, post.2.1 ctx ht hk h⟩,
      fun k h => ⟨trivial, post.2.2.trans h⟩⟩
  have fixed := ready.1
  cases node with
  | Neutral h sp =>
    have headNames (ctx : NamesFrameContext) (ht : TermsPhysOK ctx.t)
        (hk : NamesKeyOK ctx.rows ctx.t ctx.key) (keep : KeepsNames.keeps ctx en) :
        KeepsNames.keeps ctx h :=
      view_names_val_fact ctx seen
        (nbe.Engine.view.names_kept ctx en view observe ht hk keep)
    obtain ⟨s, mid, step, branch⟩ := MBody.evalWith_bind_ok run
    have front : (s = Sum.inl h ∧ mid = q) ∨ WorkerKept en out.2 := by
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
        have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
        exact .inr ⟨fun t ht h => (post.2.1 t ht h).2,
          fun ctx ht hk h => (post.2.2.1 ctx ht hk h (headNames ctx ht hk h)).2, (post.2.2.2 _ rfl).2⟩
      obtain ⟨ret, stop⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg empty).symm.trans step)
      exact .inl ⟨(Result.ok_injective ret).symm, stop⟩
    rcases front with ⟨eq, same⟩ | done
    case inr => exact done
    subst s mid
    obtain ⟨hit, _, run⟩ := bind_lift_ok branch
    cases hit
    case some =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact WorkerKept.refl en
    obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
    have post := worker_guard_kept (child := fun engine => MBody.call
      Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
      ((h, sp), engine)) (WorkerKept.refl en) (by
        intro depth result stop live call
        have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok call)).2 legal ⟨trivial, fixed⟩
        exact ⟨fun t ht h => (post.2.1 t ht h).2,
          fun ctx ht hk h => (post.2.2.1 ctx ht hk (headNames ctx ht hk h) h).2, (post.2.2.2 _ rfl).2⟩) guarded
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact post
    obtain ⟨_, write, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact post.trans ⟨fun t ht h => nbe.region.Engine.insert_type.phys_kept t _ _ _ _ write ht h,
        fun ctx ht hk h => nbe.region.Engine.insert_type.names_kept ctx _ _ _ _ write ht hk h,
        nbe.region.Engine.insert_type.key_kept _ _ _ _ _ write rfl⟩
  | Str _ =>
    have src := Ext.string_type_src (evalTransferWF_of_teuc hst fixed) legal
      (MBody.evalWith_ofBody_ok run)
    exact ⟨fun t ht h => (nbe.Engine.string_type.phys_kept t _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.string_type.names_kept ctx _ _ src ht hk h).2,
      (nbe.Engine.string_type.key_kept _ _ _ src rfl).2⟩
  | Nat _ =>
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨i1, _, run⟩ := bind_lift_ok run
    by_cases big : i1 > (en, v).1.config.nat_max_size
    · obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos big).symm.trans run)
      obtain ⟨⟨f, self1⟩, hov, finish⟩ := bind_eq_ok finish
      cases Result.ok_injective finish
      exact ⟨fun t ht h => (nbe.Engine.oversized_nat.phys_kept t _ _ hov ht h).2,
        fun ctx ht hk h => (nbe.Engine.oversized_nat.names_kept ctx _ _ hov ht hk h).2,
        (nbe.Engine.oversized_nat.key_kept _ _ _ hov rfl).2⟩
    replace run := (evalWith_dite_neg big).symm.trans run
    obtain ⟨⟨r, found⟩, mid, step, run⟩ := bind_body_ok run
    have src := Ext.known_src (evalTransferWF_of_teuc hst fixed) legal step
    have front : WorkerKept en found :=
      ⟨fun t ht h => (nbe.Engine.impl.known.phys_kept t _ _ _ _ src ht h (fun _ _ => trivial)).2,
        fun ctx ht hk h => (nbe.Engine.impl.known.names_kept ctx _ _ _ _ src ht hk h (fun _ _ => trivial)).1.2,
        (nbe.Engine.impl.known.key_kept _ _ _ _ _ src rfl).2⟩
    cases r with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact front
    | Ok n =>
      obtain ⟨_, cut⟩ := body_prefix _ _ step
      have fixed := (WF.nbe.Engine.impl.known.teuc_wf t ev c _ _ _ _ fixed src).2
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨_, _⟩, _, named, run⟩ := bind_body_ok run
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      have mk := Ext.named_src (evalTransferWF_of_teuc hst fixed) (allReplies_suffix (cut ▸ legal)) named
      refine ⟨fun t ht h => (nbe.Engine.named.phys_kept t _ _ _ _ mk ht (front.1 t ht h)).2,
        ?_, (nbe.Engine.named.key_kept _ _ _ _ _ mk front.2.2).2⟩
      intro ctx ht hk h
      have hn := nbe.Engine.impl.known.names_kept ctx _ _ _ _ src ht hk h (fun _ _ => trivial)
      exact (nbe.Engine.named.names_kept ctx _ _ _ _ mk ht hk hn.1.2 hn.2).2
  | «Sort» _ =>
    obtain ⟨⟨_, _⟩, _, succ, run⟩ := bind_body_ok run
    have up := Ext.universes_succ_src (evalTransferWF_of_teuc hst fixed) legal succ
    obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    refine ⟨fun t ht h => (nbe.Engine.sort.phys_kept t _ _ _ mk ht h).2, ?_,
      (nbe.Engine.sort.key_kept _ _ _ _ mk rfl).2⟩
    intro ctx ht hk h
    obtain ⟨ht', env, packed, extra, ⟨levels, slots⟩, fail⟩ := h
    have newer := (term.Universes.succ.names_kept ctx _ _ _ up ht hk levels).2
    exact (nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk
      ⟨ht', env, packed, extra, ⟨newer, slots⟩, fail⟩).2
  | Unused =>
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact ⟨fun t ht h => (nbe.Engine.fail_str.phys_kept t _ _ _ failRun ht h).2,
      fun ctx ht hk h => (nbe.Engine.fail_str.names_kept ctx _ _ _ failRun ht hk h).2,
      (nbe.Engine.fail_str.key_kept _ _ _ _ failRun rfl).2⟩
  | _ =>
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
    have front : WorkerKept en next :=
      ⟨fun t ht h => (post.2.1 t ht h).2,
        fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact front
    obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    first
    | refine ⟨?_, fun ctx ht hk h =>
        (nbe.Engine.push.names_kept ctx _ _ _ mk ht hk (front.2.1 ctx ht hk h) trivial).2,
        (nbe.Engine.push.key_kept _ _ _ _ mk front.2.2).2⟩
      intro t ht h
      have hv := nbe.Engine.view.phys_kept t en view observe ht h
      have lam := nbe.View.val.phys_kept t _ _ _ seen ht hv
      exact (nbe.Engine.push.phys_kept t _ _ _ mk ht (front.1 t ht h) lam.2).2
    | exact ⟨fun t ht h => (nbe.Engine.sort.phys_kept t _ _ _ mk ht (front.1 t ht h)).2,
        fun ctx ht hk h => (nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk (front.2.1 ctx ht hk h)).2,
        (nbe.Engine.sort.key_kept _ _ _ _ mk front.2.2).2⟩

worker_member Engine.type_level (en, ty) ih legal ready run =>
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases over : depth > en.depth_limit
  · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans run)).1
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h => nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h,
      fun ctx ht hk h => nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h,
      fun k h => nbe.Engine.fail_depth_limit.key_kept k _ _ failRun h⟩
  replace run := (evalWith_dite_neg over).symm.trans run
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨trivial, ready.1⟩
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact ⟨fun t ht h => post.2.1 t ht h,
    fun ctx ht hk h => post.2.2.1 ctx ht hk h, fun k h => post.2.2.2 k h⟩

worker_member Engine.lam_domain (en, v) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨slot, _, run⟩ := bind_lift_ok run
  obtain ⟨s, decoded, run⟩ := bind_lift_ok run
  cases s with
  | inr out =>
    cases hval : slot.val with
    | LamType d _ _ =>
      rw [hval] at decoded
      have outEq : (core.result.Result.Ok d, en) = out :=
        Sum.inr.inj (Result.ok_injective decoded)
      subst out
      quiet_worker run
    | _ =>
      rw [hval] at decoded
      simp at decoded
  | inl pair =>
    by_cases cached : (slot.whnf_or_domain != nbe.NONE) = true
    · replace run := (evalWith_dite_pos cached).symm.trans run
      quiet_worker run
    replace run := (evalWith_dite_neg cached).symm.trans run
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial, trivial⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
        fun k h => post.2.2.2 k h⟩
    have kept : WorkerKept en next :=
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    obtain ⟨_, write, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    have updated := kept.trans ⟨fun t ht h => nbe.region.Engine.set_domain.phys_kept t _ _ _ _ write ht h,
        fun ctx ht hk h => nbe.region.Engine.set_domain.names_kept ctx _ _ _ _ write ht hk h,
        nbe.region.Engine.set_domain.key_kept _ _ _ _ _ write rfl⟩
    return_worker_kept updated

worker_member Engine.head_type (en, head) ih legal ready run =>
  cases head with
  | Var _ _ | Let _ _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  | Local _ =>
    have ret := (MBody.evalWith_lift_ok run).1
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  | Const _ _ _ =>
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨ready.1, trivial, trivial⟩
    exact ⟨post.2.1, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h, post.2.2.2⟩
  | Stuck _ =>
    have post := (ih Engine.value_type.index _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨ready.1, trivial⟩
    exact ⟨post.2.1, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h, post.2.2.2⟩
  | Proj _ _ _ =>
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have step := ih _ _ _ _ _ call
    have post := step.2 legal ⟨ready.1, trivial⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨post.2.1, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h, post.2.2.2⟩
    obtain ⟨_, cut⟩ := step.1
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
      ⟨post.1.2, trivial, trivial, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
      fun ctx ht hk h hn => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2 hn,
      fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩

local macro "worker_instantiate_tail " ih:ident legal:ident step:ident post:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨_, cut⟩ := $step.1
    have tail := ($ih _ _ _ _ _ (MBody.evalWith_call_ok $run)).2 (allReplies_suffix (cut ▸ $legal))
      ⟨$post.1.2, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht ($post.2.1 t ht h.1).2,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk ($post.2.2.1 ctx ht hk h.1).2,
      fun k h => tail.2.2.2 k ($post.2.2.2 k h.1).2⟩))

local macro "worker_after_instantiate " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok $run
    have step := $ih _ _ _ _ _ call
    have post := step.2 $legal ⟨$ready.2.1, trivial, trivial⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h.1).2⟩,
        fun ctx ht hk h => ⟨trivial, (post.2.2.1 ctx ht hk h.1).2⟩, fun k h => post.2.2.2 k h.1⟩
    worker_instantiate_tail $ih $legal step post run))

worker_member Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_after_instantiate ih legal ready run

worker_member Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_after_instantiate ih legal ready run

worker_member Engine.instantiate (en, p, a) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, _, run⟩ := bind_lift_ok run
  cases v with
  | Pi _ _ _ =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    cases cached
    case some => quiet_worker run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial, trivial, trivial⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
        fun k h => post.2.2.2 k h⟩
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret <;> [skip; obtain ⟨_, _, ret⟩ := bind_eq_ok ret] <;>
      cases Result.ok_injective ret <;>
      exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
        fun k h => post.2.2.2 k h⟩
  | LamType _ _ _ =>
    obtain ⟨⟨_, _⟩, grow, run⟩ := bind_lift_ok run
    have fixed := (WF.nbe.Engine.extend.teuc_wf _ _ _ _ _ _ _ ready.1 grow).2
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => post.2.1 t ht (nbe.Engine.extend.phys_kept t _ _ _ _ grow ht h).2,
      fun ctx ht hk h => post.2.2.1 ctx ht hk (nbe.Engine.extend.names_kept ctx _ _ _ _ grow ht hk h).2,
      fun k h => post.2.2.2 k (nbe.Engine.extend.key_kept k _ _ _ _ grow h).2⟩
  | _ => exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

worker_member Engine.is_prop_type (en, ty) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial⟩
  have front : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_worker_kept front
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_worker_kept front
  obtain ⟨_, cut⟩ := step.1
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨answer, last⟩, _, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have done : WorkerKept en last := by
    obtain ⟨depth, _, guardRun⟩ := bind_lift_ok guardRun
    by_cases over : depth > first.depth_limit
    · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans guardRun)).1
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact front.trans ⟨fun t ht h => (nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h).2,
        fun ctx ht hk h => (nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h).2,
        (nbe.Engine.fail_depth_limit.key_kept _ _ _ failRun rfl).2⟩
    replace guardRun := (evalWith_dite_neg over).symm.trans guardRun
    obtain ⟨⟨_, _⟩, _, child, guardRun⟩ := bind_call_ok guardRun
    have tail := (ih _ _ _ _ _ child).2 valid ⟨trivial, post.1.2⟩
    obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok guardRun).1
    cases Result.ok_injective ret
    exact front.trans ⟨fun t ht h => (tail.2.1 t ht h).2, fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2,
      (tail.2.2.2 _ rfl).2⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases answer
  case Err =>
    cases Result.ok_injective ret
    return_worker_kept done
  obtain ⟨_, write, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  have updated := done.trans ⟨fun t ht h => nbe.region.Engine.insert_prop.phys_kept t _ _ _ _ write ht h,
      fun ctx ht hk h => nbe.region.Engine.insert_prop.names_kept ctx _ _ _ _ write ht hk h,
      nbe.region.Engine.insert_prop.key_kept _ _ _ _ _ write rfl⟩
  return_worker_kept updated

worker_member Engine.local (en, i) ih legal ready run =>
  obtain ⟨index, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨s, branch, run⟩ := bind_lift_ok run
  cases s with
  | inr ans =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    split at branch <;> try split at branch
    all_goals cases Result.ok_injective branch
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  | inl u =>
    cases u
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
    have front : WorkerKept en next :=
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      return_worker_kept front
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret
    · cases Result.ok_injective ret
      return_worker_kept front
    by_cases grow : alloc.vec.Vec.len next.local_values ≤ index
    case pos =>
      replace ret := (ite_eq_left grow).symm.trans ret
      iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      return_worker_kept front
    replace ret := (ite_eq_right grow).symm.trans ret
    obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    return_worker_kept front

worker_member Engine.make_local (en, i) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨entry, read, run⟩ := bind_lift_ok run
  cases entry with
  | none =>
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact ⟨fun t ht h => nbe.Engine.fail_str.phys_kept t _ _ _ failRun ht h,
      fun ctx ht hk h => nbe.Engine.fail_str.names_kept ctx _ _ _ failRun ht hk h,
      fun k h => nbe.Engine.fail_str.key_kept k _ _ _ failRun h⟩
  | some pair =>
    obtain ⟨hit, _, lookup, run⟩ := bind_body_ok run
    cases hit
    case some => quiet_worker run
    obtain ⟨_, cut⟩ := body_prefix _ _ lookup
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ⟨ready.1, trivial, trivial⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
        fun k h => post.2.2.2 k h⟩
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, make, ret⟩ := bind_eq_ok ret
    obtain ⟨_, pushed, ret⟩ := bind_eq_ok ret
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨?_, fun ctx ht hk h => ⟨trivial,
      (nbe.Engine.push.names_kept ctx _ _ _ make ht hk (post.2.2.1 ctx ht hk h).2 trivial).2⟩,
      fun k h => ⟨trivial, (nbe.Engine.push.key_kept k _ _ _ make (post.2.2.2 k h).2).2⟩⟩
    intro t ht h
    have kept := (nbe.Engine.push.phys_kept t _ _ _ make ht (post.2.1 t ht h).2 trivial).2
    have bound := (locals_get_fact t read h.2.2.1).2
    exact ⟨trivial, kept.1, ⟨kept.2.1.1, locals_push_in pushed kept.2.1 bound⟩, kept.2.2⟩

set_option hygiene false in
local macro "worker_memo_guard" : tactic => `(tactic| (
  obtain ⟨depth, _, guardRun⟩ := bind_lift_ok guardRun
  by_cases over : depth > en.depth_limit
  · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans guardRun)).1
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ => nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h,
      fun ctx ht hk h _ => nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h,
      fun k h => nbe.Engine.fail_depth_limit.key_kept k _ _ failRun h⟩
  replace guardRun := (evalWith_dite_neg over).symm.trans guardRun
  obtain ⟨⟨_, _⟩, _, child, guardRun⟩ := bind_call_ok guardRun
  have tail := (ih _ _ _ _ _ child).2 legal ⟨trivial, ready.1⟩
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok guardRun).1
  cases Result.ok_injective ret
  exact ⟨fun t ht h hp => tail.2.1 t ht hp h, fun ctx ht hk h hp => tail.2.2.1 ctx ht hk hp h,
    fun k h => tail.2.2.2 k h⟩))

private theorem Worker.Engine.eval_memo (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.eval_memo.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_memo.index x)
      (members Engine.eval_memo.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_memo own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, env₁, e, p⟩
  rw [show members Engine.eval_memo.index = Engine.eval_memo.member from member_eq% Engine.eval_memo.index] at run
  unfold Engine.eval_memo.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨free, _, run⟩ := bind_lift_ok run
  by_cases localEnv : free = true
  · replace run := (evalWith_dite_pos localEnv).symm.trans run
    obtain ⟨bound, _, run⟩ := bind_lift_ok run
    by_cases nonzero : (bound != 0#u16) = true
    · have guardRun := (evalWith_dite_pos nonzero).symm.trans run
      worker_memo_guard
    replace run := (evalWith_dite_neg nonzero).symm.trans run
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    cases cached
    case some =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
    obtain ⟨⟨r, next⟩, mid, guardRun, run⟩ := MBody.evalWith_bind_ok run
    have post : workerPhys Engine.eval_memo.index (en, env₁, e, p) (r, next) ∧
        workerNames Engine.eval_memo.index (en, env₁, e, p) (r, next) ∧
        workerKey Engine.eval_memo.index (en, env₁, e, p) (r, next) := by worker_memo_guard
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Ok =>
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      split at ret <;> [skip; obtain ⟨_, _, ret⟩ := bind_eq_ok ret] <;>
        cases Result.ok_injective ret <;> exact post
    cases Result.ok_injective ret
    exact post
  replace run := (evalWith_dite_neg localEnv).symm.trans run
  obtain ⟨⟨key, keyed⟩, mid, keyRun, run⟩ := bind_body_ok run
  have src := Ext.fast_key_env_inline_src (evalTransferWF_of_teuc hst ready.1) legal keyRun
  have fixed := (WF.nbe.Engine.fast_key_env_inline.teuc_wf t ev c _ _ _ _ _ ready.1 src).2
  have front : WorkerKept en keyed :=
    ⟨fun t ht h => (nbe.Engine.fast_key_env_inline.phys_kept t _ _ _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.fast_key_env_inline.names_kept ctx _ _ _ _ _ src ht hk h).2,
      (nbe.Engine.fast_key_env_inline.key_kept _ _ _ _ _ _ src rfl).2⟩
  cases key
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ => ⟨trivial, front.1 t ht h⟩, fun ctx ht hk h _ => ⟨trivial, front.2.1 ctx ht hk h⟩,
      fun k h => ⟨trivial, front.2.2.trans h⟩⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ keyRun
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨fixed, trivial, trivial, trivial⟩
  exact ⟨fun t ht h hp => tail.2.1 t ht (front.1 t ht h) hp,
    fun ctx ht hk h hp => tail.2.2.1 ctx ht hk (front.2.1 ctx ht hk h) hp,
    fun k h => tail.2.2.2 k (front.2.2.trans h)⟩

private theorem worker_binder_bounds {p : scope_backend.PackedNode} {pk : scope_backend.PackedKind}
    {dom body : U32} (read : scope_backend.PackedNode.impl.kind p = .ok pk)
    (classify : (match pk with
      | .Lam => Result.ok true
      | .Pi => Result.ok true
      | _ => Result.ok false) = .ok true)
    (binary : scope_backend.PackedNode.binary p = .ok (dom, body)) :
    ∀ t, KeepsPhys.keeps t p → dom.val < termLen t.scope ∧ body.val < termLen t.scope := by
  intro t hp
  obtain ⟨hd, hb⟩ := packed_binary_fact t binary
  rw [← hd, ← hb]
  have kind := packed_kind_fact t read
  cases pk <;> cases Result.ok_injective classify
  · exact hp.2.2.1 kind
  · exact hp.2.2.2.1 kind

private theorem worker_keyed_guard {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {c : synthetic.Context} {en : nbe.Engine} {key : nbe.EnvId} {p : scope_backend.PackedNode}
    {e : U32} {calls : ∀ i, In i → Core pureSignature (Out i)} {q mid : Cursor pureSignature}
    {out : WorkerInferAnswer}
    (ih : ∀ i y, CoreSpec (workerSpec own t ev c i y) (calls i y))
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t ev c Engine.eval_memo_keyed.index (en, key, e, p))
    (guardRun :
      let guard := workerInferGuard en (fun engine =>
        MBody.call Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
          ((key, p), engine))
      guard.evalWith calls guard.entry q = .ok (out, mid)) :
    workerPhys Engine.eval_memo_keyed.index (en, key, e, p) out ∧
    workerNames Engine.eval_memo_keyed.index (en, key, e, p) out ∧
    workerKey Engine.eval_memo_keyed.index (en, key, e, p) out := by
  dsimp only [workerInferGuard] at guardRun
  worker_memo_guard

private theorem worker_base_guard {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {c : synthetic.Context} {en : nbe.Engine} {key : nbe.EnvId} {p : scope_backend.PackedNode}
    {e : U32} {calls : ∀ i, In i → Core pureSignature (Out i)} {q mid : Cursor pureSignature}
    {out : WorkerInferAnswer}
    (ih : ∀ i y, CoreSpec (workerSpec own t ev c i y) (calls i y))
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : L014InTEUC t ev c Engine.eval_memo_keyed.index (en, key, e, p))
    (guardRun :
      let guard := workerInferGuard en (fun engine =>
        MBody.call Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
          ((key, p), engine))
      guard.evalWith calls guard.entry q = .ok (out, mid)) :
    workerPhys Engine.eval_memo_keyed.index (en, key, e, p) out ∧
    workerNames Engine.eval_memo_keyed.index (en, key, e, p) out ∧
    workerKey Engine.eval_memo_keyed.index (en, key, e, p) out := by
  dsimp only [workerInferGuard] at guardRun
  worker_memo_guard

open Lean Meta Elab Term in
local elab "worker_region_body " phase:ident : term => do
  let step := (``MBody.bind, 0)
  if phase.getId == `scan then
    let some e := (← getConstInfo ``Engine.whnf_walk_inner_loop0.member).value? | throwError "missing WHNF loop"
    return ← workerSelect e ([step, (``Option.casesOn, 1), (``MBody.bind, 1)])
  let some e := (← getConstInfo ``Engine.eval_memo_keyed.member).value? | throwError "missing memo evaluator"
  let arm := if phase.getId == `scratch then 1 else 0
  return ← workerSelect e ([(``dite, 0), step, step, (``dite, arm)])

private noncomputable def workerScratchMemo := worker_region_body scratch
private noncomputable def workerBaseMemo := worker_region_body base
private noncomputable def workerScan := worker_region_body scan

private theorem worker_scratch_memo (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine) (key : nbe.EnvId) (e : U32) (p : scope_backend.PackedNode)
    (evalKey : U64) (inside : Bool) (active : inside = true) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.eval_memo_keyed.index (en, key, e, p) →
        workerPhys Engine.eval_memo_keyed.index (en, key, e, p) out ∧
        workerNames Engine.eval_memo_keyed.index (en, key, e, p) out ∧
        workerKey Engine.eval_memo_keyed.index (en, key, e, p) out)
      (workerScratchMemo (en, key, e, p) evalKey inside active) := by
  intro calls ih q out rest run legal ready
  unfold workerScratchMemo at run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨pk, read, run⟩ := bind_lift_ok run
  obtain ⟨binder, classify, run⟩ := bind_lift_ok run
  by_cases direct : binder = true
  · replace run := (evalWith_dite_pos direct).symm.trans run
    have probe := (MBody.evalWith_lift_ok run).1
    split at probe
    · obtain ⟨⟨_, _⟩, failRun, probe⟩ := bind_eq_ok probe
      cases Result.ok_injective probe
      exact ⟨fun t ht h _ => nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h,
        fun ctx ht hk h _ => nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h,
        fun k h => nbe.Engine.fail_depth_limit.key_kept k _ _ failRun h⟩
    obtain ⟨⟨dom, body⟩, binary, probe⟩ := bind_eq_ok probe
    have bounds := worker_binder_bounds read (direct ▸ classify) binary
    iterate 2 obtain ⟨_, _, probe⟩ := bind_eq_ok probe
    obtain ⟨found, _, probe⟩ := bind_eq_ok probe
    cases found
    case some =>
      obtain ⟨_, write, probe⟩ := bind_eq_ok probe
      cases Result.ok_injective probe
      exact ⟨fun t ht h _ => ⟨trivial, nbe.region.Engine.insert_eval_region.phys_kept t _ _ _ _ write ht h⟩,
        fun ctx ht hk h _ => ⟨trivial, nbe.region.Engine.insert_eval_region.names_kept ctx _ _ _ _ write ht hk h⟩,
        fun k h => ⟨trivial, nbe.region.Engine.insert_eval_region.key_kept k _ _ _ _ write h⟩⟩
    dsimp only at probe
    split at probe
    all_goals
      obtain ⟨⟨_, _⟩, push, probe⟩ := bind_eq_ok probe
      obtain ⟨_, publish, probe⟩ := bind_eq_ok probe
      obtain ⟨_, write, probe⟩ := bind_eq_ok probe
      cases Result.ok_injective probe
      exact ⟨fun t ht h hp => ⟨trivial, nbe.region.Engine.insert_eval_region.phys_kept t _ _ _ _ write ht
          (nbe.region.Engine.insert_closure.phys_kept t _ _ _ _ _ _ _ publish ht
            (nbe.Engine.push.phys_kept t _ _ _ push ht h (bounds t hp)).2)⟩,
        fun ctx ht hk h _ => ⟨trivial, nbe.region.Engine.insert_eval_region.names_kept ctx _ _ _ _ write ht hk
          (nbe.region.Engine.insert_closure.names_kept ctx _ _ _ _ _ _ _ publish ht hk
            (nbe.Engine.push.names_kept ctx _ _ _ push ht hk h trivial).2)⟩,
        fun k h => ⟨trivial, nbe.region.Engine.insert_eval_region.key_kept k _ _ _ _ write
          (nbe.region.Engine.insert_closure.key_kept k _ _ _ _ _ _ _ publish (nbe.Engine.push.key_kept k _ _ _ push h).2)⟩⟩
  replace run := (evalWith_dite_neg direct).symm.trans run
  obtain ⟨⟨r, next⟩, mid, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have post := worker_keyed_guard (en := en) (key := key) (e := e) (p := p) ih legal ready guardRun
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Err => cases Result.ok_injective ret; exact post
  obtain ⟨_, write, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact ⟨fun t ht h hp => ⟨trivial, nbe.region.Engine.insert_eval_region.phys_kept t _ _ _ _ write ht
      (post.1 t ht h hp).2⟩,
    fun ctx ht hk h hp => ⟨trivial, nbe.region.Engine.insert_eval_region.names_kept ctx _ _ _ _ write ht hk
      (post.2.1 ctx ht hk h hp).2⟩,
    fun k h => ⟨trivial, nbe.region.Engine.insert_eval_region.key_kept k _ _ _ _ write (post.2.2 k h).2⟩⟩

private theorem worker_base_memo (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine) (key : nbe.EnvId) (e : U32) (p : scope_backend.PackedNode)
    (evalKey : U64) (inside : Bool) (active : ¬ inside = true) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.eval_memo_keyed.index (en, key, e, p) →
        workerPhys Engine.eval_memo_keyed.index (en, key, e, p) out ∧
        workerNames Engine.eval_memo_keyed.index (en, key, e, p) out ∧
        workerKey Engine.eval_memo_keyed.index (en, key, e, p) out)
      (workerBaseMemo (en, key, e, p) evalKey inside active) := by
  intro calls ih q out rest run legal ready
  unfold workerBaseMemo at run
  obtain ⟨pk, read, run⟩ := bind_lift_ok run
  obtain ⟨binder, classify, run⟩ := bind_lift_ok run
  by_cases direct : binder = true
  · replace run := (evalWith_dite_pos direct).symm.trans run
    have probe := (MBody.evalWith_lift_ok run).1
    obtain ⟨⟨slot, cache⟩, _, probe⟩ := bind_eq_ok probe
    cases slot
    case Found =>
      cases Result.ok_injective probe
      exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
    dsimp only at probe
    split at probe
    · obtain ⟨⟨_, _⟩, failRun, probe⟩ := bind_eq_ok probe
      cases Result.ok_injective probe
      exact ⟨fun t ht h _ => nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h,
        fun ctx ht hk h _ => nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h,
        fun k h => nbe.Engine.fail_depth_limit.key_kept k _ _ failRun h⟩
    obtain ⟨⟨dom, body⟩, binary, probe⟩ := bind_eq_ok probe
    have bounds := worker_binder_bounds read (direct ▸ classify) binary
    iterate 3 obtain ⟨_, _, probe⟩ := bind_eq_ok probe
    obtain ⟨route, lookup, probe⟩ := bind_eq_ok probe
    cases route
    case inr =>
      cases Result.ok_injective probe
      split at lookup
      · cases Result.ok_injective lookup
      obtain ⟨found, _, lookup⟩ := bind_eq_ok lookup
      cases found
      case none => cases Result.ok_injective lookup
      obtain ⟨_, _, lookup⟩ := bind_eq_ok lookup
      cases Result.ok_injective lookup
      exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
    dsimp only at probe
    split at probe
    all_goals
      obtain ⟨⟨_, _⟩, push, probe⟩ := bind_eq_ok probe
      obtain ⟨_, _, probe⟩ := bind_eq_ok probe
      cases Result.ok_injective probe
      exact ⟨fun t ht h hp => nbe.Engine.push.phys_kept t _ _ _ push ht h (bounds t hp),
        fun ctx ht hk h _ => nbe.Engine.push.names_kept ctx _ _ _ push ht hk h trivial,
        fun k h => nbe.Engine.push.key_kept k _ _ _ push h⟩
  replace run := (evalWith_dite_neg direct).symm.trans run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨⟨r, next⟩, mid, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have post := worker_base_guard (en := en) (key := key) (e := e) (p := p) ih legal ready guardRun
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Ok => obtain ⟨_, _, ret⟩ := bind_eq_ok ret; cases Result.ok_injective ret; exact post
  cases Result.ok_injective ret
  exact post

worker_member Engine.eval_memo_keyed (en, key, e, p) ih legal ready run =>
  by_cases trial : key >= en.first_trial_env
  · replace run := (evalWith_dite_pos trial).symm.trans run
    exact ((ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready).2
  replace run := (evalWith_dite_neg trial).symm.trans run
  obtain ⟨evalKey, _, run⟩ := bind_lift_ok run
  obtain ⟨inside, _, run⟩ := bind_lift_ok run
  by_cases active : inside = true
  · exact worker_scratch_memo _ _ _ _ en key e p evalKey inside active _ ih _ _ _ ((evalWith_dite_pos active).symm.trans run) legal ready
  exact worker_base_memo _ _ _ _ en key e p evalKey inside active _ ih _ _ _ ((evalWith_dite_neg active).symm.trans run) legal ready

open Lean Meta Elab Term in
local elab "worker_leaf_kind_body" : term => do
  let some e := (← getConstInfo ``Engine.eval_leaf.member).value? | throwError "missing eval_leaf body"
  let body := e.bindingBody!.consumeMData
  unless body.isAppOf ``MBody.bind do throwError "expected kind lookup"
  return e.updateLambdaE! e.bindingDomain! body.appArg!

private noncomputable def workerLeafKind :
    In Engine.eval_leaf.index → scope_backend.PackedKind →
      MBody pureSignature _ In Out (Out Engine.eval_leaf.index) := worker_leaf_kind_body

private def WorkerLeafArm (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (kind : scope_backend.PackedKind) : Prop :=
  ∀ (en : nbe.Engine) (env₁ : nbe.EnvId) (e : U32) (p : scope_backend.PackedNode),
    p.kind = kind →
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en →
        workerPhys Engine.eval_leaf.index (en, env₁, e, p) out ∧
        workerNames Engine.eval_leaf.index (en, env₁, e, p) out ∧
        workerKey Engine.eval_leaf.index (en, env₁, e, p) out)
      (workerLeafKind (en, env₁, e, p) kind)

set_option hygiene false in
local macro "open_worker_leaf" : tactic => `(tactic| (
  intro en env₁ e p kind calls ih q out rest run legal ready
  unfold workerLeafKind at run))

private theorem worker_leaf_sort (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerLeafArm own t ev c .Sort := by
  open_worker_leaf
  obtain ⟨level, _, run⟩ := bind_lift_ok run
  by_cases zero : level = 0#u32
  · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans run)).1
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret
    · cases Result.ok_injective ret
      exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
    obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok ret
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret <;>
      cases Result.ok_injective ret <;>
      exact ⟨fun t ht h _ => nbe.Engine.sort.phys_kept t _ _ _ mk ht h,
        fun ctx ht hk h _ => nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk h,
        fun k h => nbe.Engine.sort.key_kept k _ _ _ mk h⟩
  replace run := (evalWith_dite_neg zero).symm.trans run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨⟨_, imported⟩, _, imp, run⟩ := bind_body_ok run
  have src := Ext.import_level_src (evalTransferWF_of_teuc hst ready) legal imp
  have fixed := (WF.nbe.Engine.import_level.teuc_wf t ev c _ _ _ ready src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ imp
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨_, sub⟩, _, subRun, run⟩ := bind_body_ok run
  have src' := Ext.subst_level_src (evalTransferWF_of_teuc hst fixed) valid subRun
  have first : WorkerKept en imported :=
    ⟨fun t ht h => (nbe.Engine.import_level.phys_kept t _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.import_level.names_kept ctx _ _ _ src ht hk h).2,
      (nbe.Engine.import_level.key_kept _ _ _ _ src rfl).2⟩
  have second : WorkerKept imported sub :=
    ⟨fun t ht h => (nbe.Engine.subst_level.phys_kept t _ _ _ _ src' ht h).2,
      fun ctx ht hk h => (nbe.Engine.subst_level.names_kept ctx _ _ _ _ src' ht hk h).2,
      (nbe.Engine.subst_level.key_kept _ _ _ _ _ src' rfl).2⟩
  have front := first.trans second
  obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  split at ret
  · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret <;> [skip; obtain ⟨_, _, ret⟩ := bind_eq_ok ret] <;>
      cases Result.ok_injective ret <;>
      exact ⟨fun t ht h _ => nbe.Engine.sort.phys_kept t _ _ _ mk ht (front.1 t ht h),
        fun ctx ht hk h _ => nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk (front.2.1 ctx ht hk h),
        fun k h => nbe.Engine.sort.key_kept k _ _ _ mk (front.2.2.trans h)⟩
  cases Result.ok_injective ret
  exact ⟨fun t ht h _ => nbe.Engine.sort.phys_kept t _ _ _ mk ht (front.1 t ht h),
    fun ctx ht hk h _ => nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk (front.2.1 ctx ht hk h),
    fun k h => nbe.Engine.sort.key_kept k _ _ _ mk (front.2.2.trans h)⟩

private theorem worker_leaf_const (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) : WorkerLeafArm own t ev c .Const := by
  open_worker_leaf
  obtain ⟨n, unary, run⟩ := bind_lift_ok run
  cases Result.ok_injective unary
  obtain ⟨empty, _, run⟩ := bind_lift_ok run
  by_cases mono : empty = true
  · replace run := (evalWith_dite_pos mono).symm.trans run
    obtain ⟨⟨_, _⟩, _, mk, run⟩ := bind_body_ok run
    have src := Ext.constant_src (evalTransferWF_of_teuc hst ready) legal mk
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ => nbe.Engine.constant.phys_kept t _ _ _ _ src ht h,
      fun ctx ht hk h hp => nbe.Engine.constant.names_kept ctx _ _ _ _ src ht hk h
        (const_name_of_packed ht hk hp kind),
      fun k h => nbe.Engine.constant.key_kept k _ _ _ _ src h⟩
  replace run := (evalWith_dite_neg mono).symm.trans run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨⟨_, imported⟩, _, imp, run⟩ := bind_body_ok run
  have src := Ext.const_levels_src (evalTransferWF_of_teuc hst ready) legal imp
  have fixed := (WF.nbe.Engine.const_levels.teuc_wf t ev c _ _ _ ready src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ imp
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨_, sub⟩, _, subRun, run⟩ := bind_body_ok run
  have src' := Ext.subst_list_src (evalTransferWF_of_teuc hst fixed) valid subRun
  have first : WorkerKept en imported :=
    ⟨fun t ht h => (nbe.Engine.const_levels.phys_kept t _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.const_levels.names_kept ctx _ _ _ src ht hk h).2,
      (nbe.Engine.const_levels.key_kept _ _ _ _ src rfl).2⟩
  have second : WorkerKept imported sub :=
    ⟨fun t ht h => (nbe.Engine.subst_list.phys_kept t _ _ _ _ src' ht h).2,
      fun ctx ht hk h => (nbe.Engine.subst_list.names_kept ctx _ _ _ _ src' ht hk h).2,
      (nbe.Engine.subst_list.key_kept _ _ _ _ _ src' rfl).2⟩
  have front := first.trans second
  obtain ⟨_, cut⟩ := body_prefix _ _ subRun
  have live := (WF.nbe.Engine.subst_list.teuc_wf t ev c _ _ _ _ fixed src').2
  obtain ⟨⟨v, last⟩, _, mk, run⟩ := bind_body_ok run
  have made := Ext.constant_src (evalTransferWF_of_teuc hst live) (allReplies_suffix (cut ▸ valid)) mk
  have post : workerPhys Engine.eval_leaf.index (en, env₁, e, p) (.Ok v, last) ∧
      workerNames Engine.eval_leaf.index (en, env₁, e, p) (.Ok v, last) ∧
      workerKey Engine.eval_leaf.index (en, env₁, e, p) (.Ok v, last) :=
    ⟨fun t ht h _ => nbe.Engine.constant.phys_kept t _ _ _ _ made ht (front.1 t ht h),
      fun ctx ht hk h hp => nbe.Engine.constant.names_kept ctx _ _ _ _ made ht hk
        (front.2.1 ctx ht hk h) (const_name_of_packed ht hk hp kind),
      fun k h => nbe.Engine.constant.key_kept k _ _ _ _ made (front.2.2.trans h)⟩
  obtain ⟨i, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  by_cases base : i < len
  · replace run := (evalWith_dite_pos base).symm.trans run
    obtain ⟨_, _, _, run⟩ := bind_body_ok run
    have ret := (MBody.evalWith_lift_ok run).1
    split at ret
    · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      split at ret <;> [skip; obtain ⟨_, _, ret⟩ := bind_eq_ok ret] <;>
        cases Result.ok_injective ret <;>
        exact post
    cases Result.ok_injective ret
    exact post
  cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg base).symm.trans run)).1
  exact post

private theorem Worker.Engine.eval_leaf (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.eval_leaf.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_leaf.index x)
      (members Engine.eval_leaf.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_leaf own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, env₁, e, p⟩
  rw [show members Engine.eval_leaf.index = Engine.eval_leaf.member from
    member_eq% Engine.eval_leaf.index] at run
  unfold Engine.eval_leaf.member at run
  obtain ⟨kind, observe, run⟩ := bind_lift_ok run
  have same := packed_kind_fact t observe
  cases kind
  case «Sort» => exact worker_leaf_sort own t ev c hst en env₁ e p same calls ih q out rest run legal ready.1
  case Const => exact worker_leaf_const own t ev c hst en env₁ e p same calls ih q out rest run legal ready.1
  case Free =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨ready.1, trivial⟩
    exact ⟨fun t ht h _ => post.2.1 t ht h, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  case Nat | Str =>
    obtain ⟨⟨_, _⟩, _, lit, run⟩ := bind_body_ok run
    have src := Ext.literal_src (evalTransferWF_of_teuc hst ready.1) legal lit
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ => nbe.Engine.literal.phys_kept t _ _ _ src ht h,
      fun ctx ht hk h _ => nbe.Engine.literal.names_kept ctx _ _ _ src ht hk h,
      fun k h => nbe.Engine.literal.key_kept k _ _ _ src h⟩
  all_goals exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim

private theorem worker_checked_head_const (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (en : nbe.Engine)
    (n : U32) (levels : nbe.List) (cls : nbe.Class)
    (calls : ∀ i, In i → Core pureSignature (Out i))
    (ih : ∀ i y, CoreSpec (workerSpec own t ev c i y) (calls i y))
    (q : Cursor pureSignature) (out : Out Engine.checked_head_type.index) (rest : Cursor pureSignature)
    (run : (Engine.checked_head_type.member (en, .Const n levels cls)).evalWith calls
      (Engine.checked_head_type.member (en, .Const n levels cls)).entry q = .ok (out, rest))
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : TEUCFrame.holds t ev c en) :
    workerPhys Engine.checked_head_type.index (en, .Const n levels cls) out ∧
    workerNames Engine.checked_head_type.index (en, .Const n levels cls) out ∧
    workerKey Engine.checked_head_type.index (en, .Const n levels cls) out := by
  unfold Engine.checked_head_type.member at run
  obtain ⟨⟨r, checked⟩, _, validate, run⟩ := bind_body_ok run
  have src := Ext.check_constant_src (evalTransferWF_of_teuc hst ready) legal validate
  have front : WorkerKept en checked :=
    ⟨fun t ht h => (nbe.Engine.check_constant.phys_kept t _ _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.check_constant.names_kept ctx _ _ _ _ src ht hk h).2,
      (nbe.Engine.check_constant.key_kept _ _ _ _ _ src rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, front.1 t ht h⟩, fun ctx ht hk h _ => ⟨trivial, front.2.1 ctx ht hk h⟩,
      fun k h => ⟨trivial, front.2.2.trans h⟩⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ validate
  have fixed := (WF.nbe.Engine.check_constant.teuc_wf t ev c _ _ _ _ ready src).2
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨fixed, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (front.1 t ht h),
    fun ctx ht hk h hn => tail.2.2.1 ctx ht hk (front.2.1 ctx ht hk h) hn,
    fun k h => tail.2.2.2 k (front.2.2.trans h)⟩

private theorem worker_checked_head_proj (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine)
    (n i : U32) (s : nbe.V)
    (calls : ∀ i, In i → Core pureSignature (Out i))
    (ih : ∀ i y, CoreSpec (workerSpec own t ev c i y) (calls i y))
    (q : Cursor pureSignature) (out : Out Engine.checked_head_type.index) (rest : Cursor pureSignature)
    (run : (Engine.checked_head_type.member (en, .Proj n i s)).evalWith calls
      (Engine.checked_head_type.member (en, .Proj n i s)).entry q = .ok (out, rest))
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ready : TEUCFrame.holds t ev c en) :
    workerPhys Engine.checked_head_type.index (en, .Proj n i s) out ∧
    workerNames Engine.checked_head_type.index (en, .Proj n i s) out ∧
    workerKey Engine.checked_head_type.index (en, .Proj n i s) out := by
  unfold Engine.checked_head_type.member at run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := step.1
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨post.1.2, trivial, trivial, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
    fun ctx ht hk h hn => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2 hn,
    fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩

private theorem Worker.Engine.checked_head_type (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.checked_head_type.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.checked_head_type.index x)
      (members Engine.checked_head_type.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.checked_head_type own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, head⟩
  rw [show members Engine.checked_head_type.index = Engine.checked_head_type.member from
    member_eq% Engine.checked_head_type.index] at run
  -- Built once: every head other than a projection or a constant falls through to `head_type`.
  have fallthrough : L014InTEUC t ev c Engine.head_type.index (en, head) := ⟨ready.1, trivial⟩
  cases head with
  | Const n levels cls =>
    exact worker_checked_head_const own t ev c hst en n levels cls calls ih q out rest run legal ready.1
  | Proj n i s =>
    exact worker_checked_head_proj own t ev c en n i s calls ih q out rest run legal ready.1
  | Stuck _ =>
    unfold Engine.checked_head_type.member at run
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal fallthrough
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  | Var _ _ | Local _ | Let _ _ =>
    unfold Engine.checked_head_type.member at run
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal fallthrough
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h hn => post.2.2.1 ctx ht hk h hn,
      fun k h => post.2.2.2 k h⟩

worker_member Engine.spine_type (en, head, sp, checked) ih legal ready run =>
  obtain ⟨s, mid, step, branch⟩ := MBody.evalWith_bind_ok run
  by_cases check : checked = true
  case' pos => replace step := (evalWith_dite_pos check).symm.trans step
  case' neg => replace step := (evalWith_dite_neg check).symm.trans step
  all_goals
    obtain ⟨⟨r, first⟩, _, call, step⟩ := bind_call_ok step
    have child := ih _ _ _ _ _ call
    have post := child.2 legal ⟨ready.1, trivial⟩
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases r
    case Err =>
      cases Result.ok_injective ret
      cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
      exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h hn => post.2.2.1 ctx ht hk h hn,
        fun k h => post.2.2.2 k h⟩
    cases Result.ok_injective ret
    obtain ⟨_, cut⟩ := child.1
    have valid := allReplies_suffix (cut ▸ legal)
    iterate 4 obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨s, _, loop, branch⟩ := bind_call_ok branch
    have tail := (ih _ _ _ _ _ loop).2 valid
      ⟨trivial, post.1.2, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, post.1.2.2.1, post.1.2.2.2.1, ready.1.2.1, ready.1.2.2.1⟩
    cases s <;> cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
    all_goals
      refine ⟨?_, ?_, ?_⟩
      · intro t ht h
        have h1 := (post.2.1 t ht h).2
        exact tail.2.1 t ht h1 trivial h1.2.2.2.1 h1.2.2.2.2.1
      · intro ctx ht hk h hn
        have h1 := (post.2.2.1 ctx ht hk h hn).2
        exact tail.2.2.1 ctx ht hk h1 hn h1.2.2.1 h1.2.2.2.1 h1.2.1 h.2.1
      · intro k h
        have h1 := (post.2.2.2 k h).2
        exact tail.2.2.2 k h1 (congrArg Prod.fst h1) (congrArg (fun x => x.2.2.1) h1)
          (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)

worker_member Engine.checked_type (en, v) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨⟨r, next⟩, mid, guarded, run⟩ := MBody.evalWith_bind_ok run
  have post := worker_guard_kept (child := fun engine => MBody.call
    Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index
    (v, engine)) (WorkerKept.refl en) (by
      intro depth result stop live call
      have child := (ih _ _ _ _ _ (MBody.evalWith_call_ok call)).2 legal ⟨trivial, ready.1⟩
      exact ⟨fun t ht h => (child.2.1 t ht h).2,
        fun ctx ht hk h => (child.2.2.1 ctx ht hk h).2, (child.2.2.2 _ rfl).2⟩) guarded
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Err =>
    cases Result.ok_injective ret
    return_worker_kept post
  obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  obtain ⟨_, write, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  have updated := post.trans ⟨fun t ht h => nbe.region.Engine.insert_checked.phys_kept t _ _ _ _ write ht h,
      fun ctx ht hk h => nbe.region.Engine.insert_checked.names_kept ctx _ _ _ _ write ht hk h,
      nbe.region.Engine.insert_checked.key_kept _ _ _ _ _ write rfl⟩
  return_worker_kept updated

local macro "worker_extend_infer " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨_, _⟩, grow, run⟩ := bind_lift_ok $run
    have fixed := (WF.nbe.Engine.extend.teuc_wf _ _ _ _ _ _ _ $ready.2.1 grow).2
    have post := ($ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 $legal ⟨fixed, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => post.2.1 t ht (nbe.Engine.extend.phys_kept t _ _ _ _ grow ht h.1).2,
      fun ctx ht hk h => post.2.2.1 ctx ht hk (nbe.Engine.extend.names_kept ctx _ _ _ _ grow ht hk h.1).2,
      fun k h => post.2.2.2 k (nbe.Engine.extend.key_kept k _ _ _ _ grow h.1).2⟩))

worker_member Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_extend_infer ih legal ready run

worker_member Engine.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_extend_infer ih legal ready run

worker_member Engine.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_extend_infer ih legal ready run

local macro "worker_extend_sort_tail " ih:ident legal:ident step:ident post:ident r:ident
    run:ident front:ident names:ident key:ident : tactic =>
  `(tactic| (
    cases ($r)
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok $run).1
      exact ⟨fun t ht _ h => ⟨trivial, $front t ht h.1⟩, fun ctx ht hk h => ⟨trivial, $names ctx ht hk h.1⟩,
        fun k h => ⟨trivial, $key k h.1⟩⟩
    obtain ⟨_, cut⟩ := $step.1
    have tail := ($ih _ _ _ _ _ (MBody.evalWith_call_ok $run)).2 (allReplies_suffix (cut ▸ $legal))
      ⟨$post.1.2, trivial, trivial, trivial⟩
    exact ⟨fun t ht cap h => tail.2.1 t ht ($front t ht h.1) cap,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk ($names ctx ht hk h.1),
      fun k h => tail.2.2.2 k ($key k h.1)⟩))

local macro "worker_extend_sort " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨_, _⟩, grow, run⟩ := bind_lift_ok $run
    have fixed := (WF.nbe.Engine.extend.teuc_wf _ _ _ _ _ _ _ $ready.2.1 grow).2
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have step := $ih _ _ _ _ _ call
    have post := step.2 $legal ⟨fixed, trivial, trivial, trivial⟩
    have front := fun t ht h => (post.2.1 t ht (nbe.Engine.extend.phys_kept t _ _ _ _ grow ht h).2).2
    have names := fun ctx ht hk h =>
      (post.2.2.1 ctx ht hk (nbe.Engine.extend.names_kept ctx _ _ _ _ grow ht hk h).2).2
    have key := fun k h => (post.2.2.2 k (nbe.Engine.extend.key_kept k _ _ _ _ grow h).2).2
    worker_extend_sort_tail $ih $legal step post r run front names key))

worker_member Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_extend_sort ih legal ready run

worker_member Engine.infer_compound.closure_2.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Fail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_extend_sort ih legal ready run

worker_member Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once
    (capture, en, arg) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h.1).2⟩,
      fun ctx ht hk h => ⟨trivial, (post.2.2.1 ctx ht hk h.1).2⟩, fun k h => post.2.2.2 k h.1⟩
  obtain ⟨_, cut⟩ := step.1
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, second⟩, _, check, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ check
  have checked := child.2 valid ⟨post.1.2, trivial⟩
  have front : WorkerKept en second :=
    ⟨fun t ht h => (checked.2.1 t ht (post.2.1 t ht h).2).2,
      fun ctx ht hk h => (checked.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2).2,
      (checked.2.2.2 _ (post.2.2.2 _ rfl).2).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, front.1 t ht h.1⟩, fun ctx ht hk h => ⟨trivial, front.2.1 ctx ht hk h.1⟩,
      fun k h => ⟨trivial, front.2.2.trans h.1⟩⟩
  obtain ⟨_, cut⟩ := child.1
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ valid))
    ⟨checked.1.2, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (front.1 t ht h.1),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (front.2.1 ctx ht hk h.1),
    fun k h => tail.2.2.2 k (front.2.2.trans h.1)⟩

worker_member Engine.sort_level (en, ty) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
  have front : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Err =>
    cases Result.ok_injective ret
    return_worker_kept front
  iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  split at ret
  · cases Result.ok_injective ret
    return_worker_kept front
  obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact ⟨fun t ht h => nbe.Engine.fail_str.phys_kept t _ _ _ failRun ht (front.1 t ht h),
    fun ctx ht hk h => nbe.Engine.fail_str.names_kept ctx _ _ _ failRun ht hk (front.2.1 ctx ht hk h),
    fun k h => nbe.Engine.fail_str.key_kept k _ _ _ failRun (front.2.2.trans h)⟩

worker_member Engine.value_sort_level (en, ty, source) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Ok =>
    cases Result.ok_injective ret
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨⟨msg, next⟩, take, ret⟩ := bind_eq_ok ret
  have front : WorkerKept en next :=
    ⟨fun t ht h => (nbe.Engine.take_error_if_msg.phys_kept t _ _ _ take ht (post.2.1 t ht h).2).2,
      fun ctx ht hk h => (nbe.Engine.take_error_if_msg.names_kept ctx _ _ _ take ht hk (post.2.2.1 ctx ht hk h).2).2,
      (nbe.Engine.take_error_if_msg.key_kept _ _ _ _ take (post.2.2.2 _ rfl).2).2⟩
  by_cases found : core.option.Option.is_some msg = true
  case pos =>
    replace ret := (ite_eq_left found).symm.trans ret
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h => nbe.Engine.value_type_expected.phys_kept t _ _ _ failRun ht (front.1 t ht h),
      fun ctx ht hk h => nbe.Engine.value_type_expected.names_kept ctx _ _ _ failRun ht hk (front.2.1 ctx ht hk h),
      fun k h => nbe.Engine.value_type_expected.key_kept k _ _ _ failRun (front.2.2.trans h)⟩
  replace ret := (ite_eq_right found).symm.trans ret
  cases Result.ok_injective ret
  return_worker_kept front

worker_member Engine.source_sort_level (en, ty, env₁, source) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Ok =>
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨⟨msg, next⟩, take, ret⟩ := bind_eq_ok ret
  have front : WorkerKept en next :=
    ⟨fun t ht h => (nbe.Engine.take_error_if_msg.phys_kept t _ _ _ take ht (post.2.1 t ht h).2).2,
      fun ctx ht hk h => (nbe.Engine.take_error_if_msg.names_kept ctx _ _ _ take ht hk (post.2.2.1 ctx ht hk h).2).2,
      (nbe.Engine.take_error_if_msg.key_kept _ _ _ _ take (post.2.2.2 _ rfl).2).2⟩
  by_cases found : core.option.Option.is_some msg = true
  case pos =>
    replace ret := (ite_eq_left found).symm.trans ret
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h bound => nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ failRun ht (front.1 t ht h) bound,
      fun ctx ht hk h => nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ failRun ht hk (front.2.1 ctx ht hk h) trivial,
      fun k h => nbe.diagnostic.Engine.diagnostic'.key_kept k _ _ _ failRun (front.2.2.trans h)⟩
  replace ret := (ite_eq_right found).symm.trans ret
  cases Result.ok_injective ret
  exact ⟨fun t ht h _ => ⟨trivial, front.1 t ht h⟩, fun ctx ht hk h => ⟨trivial, front.2.1 ctx ht hk h⟩,
    fun k h => ⟨trivial, front.2.2.trans h⟩⟩

local macro "return_pi_frame " kept:ident : tactic => `(tactic| (
  refine ⟨fun t ht h bound => ⟨?_, $kept.1 t ht h⟩,
    fun ctx ht hk h => ⟨trivial, $kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, $kept.2.2.trans h⟩⟩
  first | exact trivial | exact bound | exact bound.2))

worker_member Engine.pi_apply (en, pi, a) ih legal ready run =>
  obtain ⟨route, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  cases pi
  case Value =>
    obtain ⟨⟨r, last⟩, _, call, step⟩ := bind_call_ok step
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial, trivial⟩
    obtain ⟨_, mapRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok step).1
    cases Result.ok_injective ret
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    have kept : WorkerKept en last :=
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    unfold core.result.Result.map at mapRun
    cases r
    case Ok =>
      obtain ⟨_, value, mapRun⟩ := bind_eq_ok mapRun
      cases Result.ok_injective value
      cases Result.ok_injective mapRun
      return_pi_frame kept
    cases Result.ok_injective mapRun
    return_pi_frame kept
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok step).1
    obtain ⟨_, _, finish⟩ := bind_lift_ok finish
    obtain ⟨_, _, _, finish⟩ := bind_body_ok finish
    have ret := (MBody.evalWith_lift_ok finish).1
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    have same := WorkerKept.refl en
    split at ret
    · iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      return_pi_frame same
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret
    case isFalse =>
      obtain ⟨⟨_, last⟩, extend, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      have kept : WorkerKept en last :=
        ⟨fun t ht h => (nbe.Engine.extend.phys_kept t _ _ _ _ extend ht h).2,
          fun ctx ht hk h => (nbe.Engine.extend.names_kept ctx _ _ _ _ extend ht hk h).2,
          (nbe.Engine.extend.key_kept _ _ _ _ _ extend rfl).2⟩
      return_pi_frame kept
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    split at ret
    · cases Result.ok_injective ret
      return_pi_frame same
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨r, last⟩, lookup, ret⟩ := bind_eq_ok ret
    have kept : WorkerKept en last :=
      ⟨fun t ht h => (nbe.Engine.lookup.phys_kept t _ _ _ _ lookup ht h).2,
        fun ctx ht hk h => (nbe.Engine.lookup.names_kept ctx _ _ _ _ lookup ht hk h).2,
        (nbe.Engine.lookup.key_kept _ _ _ _ _ lookup rfl).2⟩
    cases r <;> cases Result.ok_injective ret <;> return_pi_frame kept

set_option hygiene false in
local macro "worker_string_apply" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨fixed, trivial, trivial⟩
  have kept : WorkerKept en next := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_worker_kept kept
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2))

worker_member Engine.string_list_loop (en, chars, ofNat, list, cons, i) ih legal ready run =>
  by_cases more : i > 0#usize
  case neg =>
    replace run := (evalWith_dite_neg more).symm.trans run
    quiet_worker run
  replace run := (evalWith_dite_pos more).symm.trans run
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨v, fresh⟩, mk, run⟩ := bind_lift_ok run
  have fixed := (WF.nbe.Engine.nat.teuc_wf _ _ _ _ _ _ ready.1 mk).2
  have kept : WorkerKept en fresh :=
    ⟨fun t ht h => (nbe.Engine.nat.phys_kept t _ _ _ mk ht h).2,
      fun ctx ht hk h => (nbe.Engine.nat.names_kept ctx _ _ _ mk ht hk h).2,
      (nbe.Engine.nat.key_kept _ _ _ _ mk rfl).2⟩
  iterate 3 worker_string_apply
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal
    ⟨fixed, trivial, trivial, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩

local macro "worker_result_frame " en:ident out:ident : tactic =>
  `(tactic| (
  suffices kept : WorkerKept $en ($out).2 by
    exact ⟨fun t ht h => ⟨by cases ($out).1 <;> first | exact trivial | exact fun _ _ => trivial | exact fun _ _ => ⟨trivial, trivial⟩, kept.1 t ht h⟩,
      fun ctx ht hk h => ⟨by cases ($out).1 <;> first | exact trivial | exact fun _ _ => trivial | exact fun _ _ => ⟨trivial, trivial⟩, kept.2.1 ctx ht hk h⟩,
      fun k h => ⟨trivial, kept.2.2.trans h⟩⟩))

/-- What one `nat_from_whnf_loop0` step keeps: the engine of a break, of the next scan step
(with its frame), or of an early return. -/
private def WorkerScanKept (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (e1 : env.Environment) (c1 : synthetic.Context)
    (s : (nbe.Engine × nbe.V × U64 × alloc.vec.Vec nbe.V × Option num_bigint.biguint.BigUint) ⊕
      ((nbe.Engine × nbe.V × U64 × alloc.vec.Vec nbe.V × env.Environment × synthetic.Context) ⊕
        (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail × nbe.Engine))) : Prop :=
  match s with
  | .inl b => WorkerKept en b.1
  | .inr (.inl a) => WorkerKept en a.1 ∧ TEUCFrame.holds t ev c a.1 ∧ a.2.2.2.2 = (e1, c1)
  | .inr (.inr p) => WorkerKept en p.2

private theorem Worker.Engine.nat_from_whnf_loop0 (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.nat_from_whnf_loop0.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.nat_from_whnf_loop0.index x)
      (members Engine.nat_from_whnf_loop0.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.nat_from_whnf_loop0 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v, succs, pending, e1, c1⟩
  rw [show members Engine.nat_from_whnf_loop0.index = Engine.nat_from_whnf_loop0.member from
    member_eq% Engine.nat_from_whnf_loop0.index] at run
  unfold Engine.nat_from_whnf_loop0.member at run
  have hpre : ∀ i x q w mid, calls i x q = .ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (ih i x q w mid h).1
  have same := WorkerKept.refl en
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  obtain ⟨s, qs, hs, tail⟩ := MBody.evalWith_bind_ok run
  have hqs : AllReplies (LegalReply pureClosures own) qs := by
    obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs; exact allReplies_suffix legal
  have hK : WorkerScanKept t ev c en e1 c1 s := by
    cases hit
    case some =>
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok hs
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      split at ret
      · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        split at ret
        · obtain ⟨⟨f, self1⟩, hov, ret⟩ := bind_eq_ok ret
          cases Result.ok_injective ret
          exact ⟨fun t ht h => (nbe.Engine.oversized_nat.phys_kept t _ _ hov ht h).2,
            fun ctx ht hk h => (nbe.Engine.oversized_nat.names_kept ctx _ _ hov ht hk h).2,
            (nbe.Engine.oversized_nat.key_kept _ _ _ hov rfl).2⟩
        · cases Result.ok_injective ret; exact same
      · cases Result.ok_injective ret; exact same
    obtain ⟨_, _, hs⟩ := bind_lift_ok hs
    obtain ⟨val, read, hs⟩ := bind_lift_ok hs
    clear read
    obtain ⟨s1, q1, h1, hs⟩ := MBody.evalWith_bind_ok hs
    obtain ⟨hs, -⟩ := MBody.evalWith_lift_ok hs
    have k1 : s1 = .inl () ∨ ∃ s1', s1 = .inr s1' ∧ WorkerScanKept t ev c en e1 c1
        (match s1' with
          | .inl a => .inr (.inl a)
          | .inr (.inl b) => .inl b
          | .inr (.inr p) => .inr (.inr p)) := by
      cases val
      case Neutral hd0 sp =>
        cases hd0
        case Const n ls cls =>
          cases cls
          case Constructor =>
            obtain ⟨_, _, h1⟩ := bind_lift_ok h1
            obtain ⟨route, zero, h1⟩ := bind_lift_ok h1
            obtain ⟨s3, q3, h3, h1⟩ := MBody.evalWith_bind_ok h1
            obtain ⟨h1, -⟩ := MBody.evalWith_lift_ok h1
            cases route
            case inr b0 =>
              split at zero
              · split at zero
                · obtain ⟨gate, hgate, zero⟩ := bind_eq_ok zero
                  cases gate with
                  | inl _ =>
                    obtain ⟨_, _, zero⟩ := bind_eq_ok zero
                    cases Result.ok_injective zero
                    cases Result.ok_injective (MBody.evalWith_lift_ok h3).1
                    cases Result.ok_injective h1
                    exact .inr ⟨_, rfl, same⟩
                  | inr p =>
                    obtain ⟨f, self1, hov, rfl⟩ : ∃ f self1, en.oversized_nat = .ok (f, self1) ∧ p = (.Err f, self1) := by
                      split at hgate
                      · split at hgate
                        · obtain ⟨⟨f, self1⟩, hov, hgate⟩ := bind_eq_ok hgate
                          exact ⟨f, self1, hov, (Sum.inr.inj (Result.ok_injective hgate)).symm⟩
                        · cases Result.ok_injective hgate
                      · cases Result.ok_injective hgate
                    cases Result.ok_injective zero
                    cases Result.ok_injective (MBody.evalWith_lift_ok h3).1
                    cases Result.ok_injective h1
                    exact .inr ⟨_, rfl, ⟨fun t ht h => (nbe.Engine.oversized_nat.phys_kept t _ _ hov ht h).2,
                      fun ctx ht hk h => (nbe.Engine.oversized_nat.names_kept ctx _ _ hov ht hk h).2,
                      (nbe.Engine.oversized_nat.key_kept _ _ _ hov rfl).2⟩⟩
                · cases Result.ok_injective zero
              · cases Result.ok_injective zero
            obtain ⟨isSucc, _, h3⟩ := bind_lift_ok h3
            obtain ⟨s4, q4, h4, h3⟩ := MBody.evalWith_bind_ok h3
            obtain ⟨h3, -⟩ := MBody.evalWith_lift_ok h3
            have done4 : s4 = .inl () → s1 = .inr (.inr (.inl (en, v, succs, pending, none))) := by
              intro h; subst h
              cases Result.ok_injective h3
              exact (Result.ok_injective h1).symm
            by_cases yes : isSucc = true
            case neg =>
              cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans h4)).1
              exact .inr ⟨_, done4 rfl, same⟩
            obtain ⟨_, _, h4⟩ := bind_lift_ok ((evalWith_dite_pos yes).symm.trans h4)
            obtain ⟨len, _, h4⟩ := bind_lift_ok h4
            by_cases one : len = 1#u32
            case neg =>
              cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg one).symm.trans h4)).1
              exact .inr ⟨_, done4 rfl, same⟩
            replace h4 := (evalWith_dite_pos one).symm.trans h4
            iterate 8 obtain ⟨_, _, h4⟩ := bind_lift_ok h4
            obtain ⟨⟨closed, first⟩, check, h4⟩ := bind_lift_ok h4
            have fixed := (WF.nbe.Engine.closed.teuc_wf _ _ _ _ _ _ ready.1 check).2
            have kept : WorkerKept en first :=
              ⟨fun t ht h => (nbe.Engine.closed.phys_kept t _ _ _ check ht h).2,
                fun ctx ht hk h => (nbe.Engine.closed.names_kept ctx _ _ _ check ht hk h).2,
                (nbe.Engine.closed.key_kept _ _ _ _ check rfl).2⟩
            have via3 : ∀ s4', s4 = .inr s4' → s1 = .inr (match s4' with
                | .inl a => .inl a
                | .inr (.inl b) => .inr (.inl b)
                | .inr (.inr p) => .inr (.inr p)) := by
              intro s4' h; subst h
              cases s4' with
              | inl a => cases Result.ok_injective h3; exact (Result.ok_injective h1).symm
              | inr b =>
                cases b with
                | inl b => cases Result.ok_injective h3; exact (Result.ok_injective h1).symm
                | inr p => cases Result.ok_injective h3; exact (Result.ok_injective h1).symm
            by_cases isClosed : closed = true
            case neg =>
              cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg isClosed).symm.trans h4)).1
              exact .inr ⟨_, via3 _ rfl, kept⟩
            replace h4 := (evalWith_dite_pos isClosed).symm.trans h4
            iterate 2 obtain ⟨_, _, h4⟩ := bind_lift_ok h4
            obtain ⟨b3, _, h4⟩ := bind_lift_ok h4
            by_cases neu : b3 = true
            case neg =>
              cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg neu).symm.trans h4)).1
              exact .inr ⟨_, via3 _ rfl, kept, fixed, rfl⟩
            obtain ⟨⟨r, last⟩, _, call, h4⟩ := bind_call_ok ((evalWith_dite_pos neu).symm.trans h4)
            have step := ih _ _ _ _ _ call
            have post := step.2 legal ⟨fixed, trivial, trivial⟩
            have front : WorkerKept en last := kept.trans
              ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
                (post.2.2.2 _ rfl).2⟩
            cases r
            case Err =>
              cases Result.ok_injective (MBody.evalWith_lift_ok h4).1
              exact .inr ⟨_, via3 _ rfl, front⟩
            cases Result.ok_injective (MBody.evalWith_lift_ok h4).1
            exact .inr ⟨_, via3 _ rfl, front, post.1.2, rfl⟩
          all_goals exact .inl (Result.ok_injective (MBody.evalWith_lift_ok h1).1).symm
        all_goals exact .inl (Result.ok_injective (MBody.evalWith_lift_ok h1).1).symm
      all_goals exact .inl (Result.ok_injective (MBody.evalWith_lift_ok h1).1).symm
    rcases k1 with rfl | ⟨s1', rfl, k1⟩
    · cases Result.ok_injective hs; exact same
    · rcases s1' with a | b | p
      · cases Result.ok_injective hs; exact k1
      · cases Result.ok_injective hs; exact k1
      · cases Result.ok_injective hs; exact k1
  rcases s with b | a | p
  · obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok tail
    cases Result.ok_injective finish
    exact ⟨fun t ht h => ⟨hK.1 t ht h, trivial, trivial, trivial, fun _ _ => trivial⟩,
      fun ctx ht hk h _ => ⟨hK.2.1 ctx ht hk h, trivial, trivial, trivial, fun _ _ => trivial⟩,
      fun k h _ _ => ⟨hK.2.2.trans h, trivial, trivial, trivial, trivial⟩⟩
  · obtain ⟨en1, v1, s1, p1, e2, c2⟩ := a
    obtain ⟨hk1, hh1, he⟩ := hK
    cases he
    have recPost := (ih _ _ _ _ _ (MBody.evalWith_call_ok tail)).2 hqs ⟨hh1, ready.2⟩
    exact ⟨fun t ht h => recPost.2.1 t ht (hk1.1 t ht h),
      fun ctx ht hk h => recPost.2.2.1 ctx ht hk (hk1.2.1 ctx ht hk h),
      fun k h => recPost.2.2.2 k (hk1.2.2.trans h)⟩
  · obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok tail
    cases Result.ok_injective finish
    exact ⟨fun t ht h => ⟨by cases p.1 <;> first | exact trivial | exact fun _ _ => trivial, hK.1 t ht h⟩,
      fun ctx ht hk h _ => ⟨by cases p.1 <;> first | exact trivial | exact fun _ _ => trivial, hK.2.1 ctx ht hk h⟩,
      fun k h _ _ => ⟨trivial, hK.2.2.trans h⟩⟩

private theorem worker_neutral_kept {en next : nbe.Engine} {h : nbe.Head} {sp : U32}
    {view : nbe.View} {f v : nbe.V} {args : Slice nbe.V} (observe : en.view = .ok view)
    (read : view.val f = .ok (.Neutral h sp))
    (step : en.neutral_apply_slice h sp args = .ok (v, next)) : WorkerKept en next := by
  exact ⟨fun t ht h => (nbe.Engine.neutral_apply_slice.phys_kept t _ _ _ _ _ step ht h).2,
    fun ctx ht hk h => (nbe.Engine.neutral_apply_slice.names_kept ctx _ _ _ _ _ step ht hk h
      (view_names_val_fact ctx read (nbe.Engine.view.names_kept ctx en view observe ht hk h))).2,
    (nbe.Engine.neutral_apply_slice.key_kept _ _ _ _ _ _ step rfl).2⟩

private theorem worker_neutral_slice (en : nbe.Engine) (h : nbe.Head) (sp : U32) (a : nbe.V)
    {view : nbe.View} {f : nbe.V} (observe : en.view = .ok view)
    (read : view.val f = .ok (.Neutral h sp))
    (out : core.result.Result nbe.V nbe.Fail × nbe.Engine)
    (run : (do
      let s ← lift (Array.to_slice (Array.make 1#usize (List.cons a List.nil)))
      let (v, next) ← nbe.Engine.neutral_apply_slice en h sp s
      Result.ok (core.result.Result.Ok v, next)) = Result.ok out) :
    WorkerKept en out.2 := by
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, step, done⟩ := bind_eq_ok run
  cases Result.ok_injective done
  exact worker_neutral_kept observe read step

private theorem Worker.Engine.apply (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.apply.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.apply.index x)
      (members Engine.apply.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.apply own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, f, a⟩
  rw [show members Engine.apply.index = Engine.apply.member from
    member_eq% Engine.apply.index] at run
  unfold Engine.apply.member at run
  worker_result_frame en out
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨v, read, run⟩ := bind_lift_ok run
  cases v with
  | Lam _ _ _ =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨ready.1, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  | Neutral h sp =>
    exact worker_neutral_slice en h sp a observe read out (MBody.evalWith_lift_ok run).1
  | _ =>
    obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => (nbe.Engine.apply_stuck.phys_kept t _ _ _ _ ret ht h).2,
      fun ctx ht hk h => (nbe.Engine.apply_stuck.names_kept ctx _ _ _ _ ret ht hk h).2,
      (nbe.Engine.apply_stuck.key_kept _ _ _ _ _ ret rfl).2⟩

local macro "worker_family_stop " post:ident : tactic =>
  `(tactic| (exact ⟨fun t ht h => ⟨trivial, (($post).2.1 t ht h).2, trivial, trivial⟩,
        fun ctx ht hk h => ⟨trivial, (($post).2.2.1 ctx ht hk h).2, trivial, trivial⟩,
        fun k h => ⟨trivial, (($post).2.2.2 k h).2, trivial, trivial⟩⟩))

local macro "worker_family_tail " ih:ident legal:ident step:ident post:ident yes:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨_, cut⟩ := ($step).1
    have tail := ($ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos $yes).symm.trans $run))).2
      (allReplies_suffix (cut ▸ $legal)) ⟨trivial, ($post).1.2, trivial, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht (($post).2.1 t ht h).2,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (($post).2.2.1 ctx ht hk h).2,
      fun k h => tail.2.2.2 k (($post).2.2.2 k h).2⟩))

local macro "worker_family_loop " ih:ident legal:ident ready:ident run:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok $run
    cases item
    case none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ h => h⟩
    iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have step := $ih _ _ _ _ _ call
    have post := step.2 $legal ⟨($ready).2.1, trivial, trivial⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      worker_family_stop post
    rename_i equal
    by_cases yes : equal = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
      worker_family_stop post
    worker_family_tail $ih $legal step post yes run))

worker_member Engine.constructor_of_family_loop (iter, en, left, right) ih legal ready run =>
  worker_family_loop ih legal ready run

worker_member Engine.same_family_instance_loop (iter, en, left, right) ih legal ready run =>
  worker_family_loop ih legal ready run

worker_member Engine.proof_only_structure_loop (iter, en, ty, start) ih legal ready run =>
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.2.1, trivial⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    worker_family_stop post
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases yes : pi = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
    worker_family_stop post
  obtain ⟨_, cut⟩ := step.1
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_pos yes).symm.trans run)
  have child := ih _ _ _ _ _ call
  have legal := allReplies_suffix (cut ▸ legal)
  have next := child.2 legal ⟨post.1.2, trivial, trivial⟩
  have kept : WorkerKept en last :=
    ⟨fun t ht h => (next.2.1 t ht (post.2.1 t ht h).2).2,
      fun ctx ht hk h => (next.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2).2,
      (next.2.2.2 _ (post.2.2.2 _ rfl).2).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h, trivial, trivial⟩,
      fun ctx ht hk h => ⟨trivial, kept.2.1 ctx ht hk h, trivial, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h, trivial, trivial⟩⟩
  obtain ⟨_, cut⟩ := child.1
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, next.1.2, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩

private theorem Worker.Engine.proof_only_structure (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.proof_only_structure.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.proof_only_structure.index x)
      (members Engine.proof_only_structure.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.proof_only_structure own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, n, ls, sp⟩
  rw [show members Engine.proof_only_structure.index = Engine.proof_only_structure.member from member_eq% Engine.proof_only_structure.index] at run
  unfold Engine.proof_only_structure.member at run
  worker_decl_read ready.1 with (return_worker_kept found)
  dsimp only at run
  cases kind : d.kind <;> rw [kind] at run
  case Inductive =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, second⟩, _, call, run⟩ := bind_call_ok run
    have step := ih _ _ _ _ _ call
    have post := step.2 legal ⟨fixed, trivial, trivial⟩
    have kept : WorkerKept en second := found.trans
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      return_worker_kept kept
    obtain ⟨_, cut⟩ := step.1
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨res, _, loop, run⟩ := bind_call_ok run
    have tail := (ih _ _ _ _ _ loop).2 (allReplies_suffix (cut ▸ legal))
      ⟨trivial, post.1.2, trivial, trivial⟩
    cases res
    case inl =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
        fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
        fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨(tail.2.1 t ht (kept.1 t ht h)).1, (tail.2.1 t ht (kept.1 t ht h)).2.1⟩,
      fun ctx ht hk h => ⟨(tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h)).1,
        (tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h)).2.1⟩,
      fun k h => ⟨trivial, (tail.2.2.2 k (kept.2.2.trans h)).2.1⟩⟩
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_worker_kept found

local macro "worker_eta_stop " phys:ident names:ident key:ident : tactic =>
  `(tactic| (exact ⟨fun t ht h => ⟨trivial, ($phys) t ht h, trivial, trivial⟩,
      fun ctx ht hk h hn => ⟨trivial, ($names) ctx ht hk h hn, trivial, trivial⟩,
      fun k h => ⟨trivial, ($key) k h, trivial, trivial⟩⟩))

worker_member Engine.conv_structure_fields_loop (iter, en, x, induct, params, start) ih legal ready run =>
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => h, fun _ _ _ h _ => h, fun _ h => h⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h).2, trivial, trivial⟩,
      fun ctx ht hk h hn => ⟨trivial, (post.2.2.1 ctx ht hk h hn).2, trivial, trivial⟩,
      fun k h => ⟨trivial, (post.2.2.2 k h).2, trivial, trivial⟩⟩
  obtain ⟨_, cut⟩ := step.1
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have legal := allReplies_suffix (cut ▸ legal)
  have next := child.2 legal ⟨post.1.2, trivial, trivial⟩
  have phys := fun t ht h => (next.2.1 t ht (post.2.1 t ht h).2).2
  have names := fun ctx ht hk h hn => (next.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h hn).2).2
  have key := fun k h => (next.2.2.2 k (post.2.2.2 k h).2).2
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    worker_eta_stop phys names key
  rename_i equal
  by_cases yes : equal = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
    worker_eta_stop phys names key
  obtain ⟨_, cut⟩ := child.1
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok ((evalWith_dite_pos yes).symm.trans run))).2
    (allReplies_suffix (cut ▸ legal)) ⟨trivial, next.1.2, trivial, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (phys t ht h),
    fun ctx ht hk h hn => tail.2.2.1 ctx ht hk (names ctx ht hk h hn) hn,
    fun k h => tail.2.2.2 k (key k h)⟩

-- The fields of a saturated constructor application against the projections of `x`.
worker_member Engine.conv_structure_fields (en, x, y, induct, params, fields) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨size, _, run⟩ := bind_lift_ok run
    obtain ⟨arity, _, run⟩ := bind_lift_ok run
    by_cases wrong : (size != arity) = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos wrong).symm.trans run)).1
      exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
    replace run := (evalWith_dite_neg wrong).symm.trans run
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨res, _, loop, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ loop).2 legal (by repeat' first | exact ready.1 | exact trivial | constructor)
    cases res
    case inl =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h => ⟨trivial, post.2.1 t ht h⟩,
        fun ctx ht hk h hn => ⟨trivial, post.2.2.1 ctx ht hk h hn⟩,
        fun k h => ⟨trivial, post.2.2.2 k h⟩⟩
    case inr p =>
      rcases p with ⟨r, last, _, _⟩
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h => ⟨(post.2.1 t ht h).1, (post.2.1 t ht h).2.1⟩,
        fun ctx ht hk h hn => ⟨(post.2.2.1 ctx ht hk h hn).1, (post.2.2.1 ctx ht hk h hn).2.1⟩,
        fun k h => ⟨(post.2.2.2 k h).1, (post.2.2.2 k h).2.1⟩⟩
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩

set_option hygiene false in
local macro "worker_eta_first" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨fixed, trivial⟩
  have phys := fun t ht h => (post.2.1 t ht h).2
  have names := fun ctx ht hk h (_ : induct.val < NamesFrameContext.count ctx) => (post.2.2.1 ctx ht hk h).2
  have key := fun k h => (post.2.2.2 k h).2
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, phys t ht h⟩, fun ctx ht hk h hn => ⟨trivial, names ctx ht hk h hn⟩,
      fun k h => ⟨trivial, key k h⟩⟩
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2))

set_option hygiene false in
local macro "worker_eta_child " input:term : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal $input
  have phys := fun t ht h => (post.2.1 t ht (phys t ht h)).2
  have names := fun ctx ht hk h hn => (post.2.2.1 ctx ht hk (names ctx ht hk h hn)).2
  have key := fun k h => (post.2.2.2 k (key k h)).2
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, phys t ht h⟩, fun ctx ht hk h hn => ⟨trivial, names ctx ht hk h hn⟩,
      fun k h => ⟨trivial, key k h⟩⟩
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2))

-- One binder of structure eta: the type brought to a Π, a fresh variable for its domain, both sides
-- applied to it and the codomain instantiated, then the next binder.
worker_member Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop (iter, en, saved, induct, params, fields, x, y, ty) ih legal ready run =>
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal
      ⟨ready.2.1, trivial, trivial, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h hn => post.2.2.1 ctx ht hk h hn,
      fun k h => post.2.2.2 k h⟩
  have fixed := ready.2.1
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases over : depth ≥ en.depth_limit
  · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans run)).1
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h => nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h,
      fun ctx ht hk h _ => nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h,
      fun k h => nbe.Engine.fail_depth_limit.key_kept k _ _ failRun h⟩
  replace run := (evalWith_dite_neg over).symm.trans run
  worker_eta_first
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg isPi).symm.trans run)).1
    exact ⟨fun t ht h => ⟨trivial, phys t ht h⟩, fun ctx ht hk h hn => ⟨trivial, names ctx ht hk h hn⟩,
      fun k h => ⟨trivial, key k h⟩⟩
  replace run := (evalWith_dite_pos isPi).symm.trans run
  worker_eta_child ⟨fixed, trivial⟩
  obtain ⟨⟨_, bound⟩, make, run⟩ := bind_lift_ok run
  have phys := fun t ht h => (nbe.Engine.fresh.phys_kept t _ _ _ _ make ht (phys t ht h)).2
  have names := fun ctx ht hk h hn => (nbe.Engine.fresh.names_kept ctx _ _ _ _ make ht hk (names ctx ht hk h hn)).2
  have key := fun k h => (nbe.Engine.fresh.key_kept _ _ _ _ _ make (key k h)).2
  have fixed := (WF.nbe.Engine.fresh.teuc_wf _ _ _ _ _ _ _ fixed make).2
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  iterate 3 worker_eta_child ⟨fixed, trivial, trivial⟩
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal
    ⟨trivial, fixed, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (phys t ht h),
    fun ctx ht hk h hn => tail.2.2.1 ctx ht hk (names ctx ht hk h hn) hn,
    fun k h => tail.2.2.2 k (key k h)⟩

worker_member Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut (cap, unitArg) ih legal ready run =>
  rcases cap with ⟨vx, vy, vt, applied, arity, en, saved, induct, params, fields⟩
  cases unitArg
  obtain ⟨⟨r, last⟩, _, step, finish⟩ := bind_call_ok run
  cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
  have post := (ih _ _ _ _ _ step).2 legal (by
    repeat' first | exact (ready).1 | exact trivial | constructor)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht h
    have p := post.2.1 t ht h
    exact ⟨p.1, p.2, fun _ kept => kept⟩
  · intro ctx ht hk h
    have p := post.2.2.1 ctx ht hk h.1 h.2
    exact ⟨p.1, ⟨p.2, h.2⟩, fun _ kept => ⟨kept.1, h.2⟩⟩
  · intro k h
    have p := post.2.2.2 k h
    exact ⟨p.1, p.2, fun _ kept => kept⟩

set_option hygiene false in
local macro "worker_frame_child " stop:tactic : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal (by member_entry_goal; repeat' first | exact fixed | exact trivial | constructor)
  have kept : WorkerKept en next := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    $stop:tactic
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2))

worker_member Engine.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFail.call_once
    (capture, en, arg) ih legal ready run =>
  have fixed := ready.2.1
  have kept := WorkerKept.refl en
  iterate 2 worker_frame_child (exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h.1⟩, fun ctx ht hk h => ⟨trivial, kept.2.1 ctx ht hk h.1⟩,
      fun k h => ⟨trivial, kept.2.2.trans h.1⟩⟩)
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2
    legal ⟨fixed, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h.1),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h.1),
    fun k h => tail.2.2.2 k (kept.2.2.trans h.1)⟩

worker_member Engine.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once
    (capture, en, arg) ih legal ready run =>
  worker_after_instantiate ih legal ready run

set_option hygiene false in
local macro "worker_binder_restore" : tactic => `(tactic| (
  have restored : WorkerKept en { inner with d := decr } := frames
  by_cases err : failed = true
  · rw [ite_eq_left err] at ret
    obtain ⟨⟨_, last⟩, failure, ret⟩ := bind_eq_ok ret
    have done : WorkerKept en last := restored.trans
      ⟨fun t ht h => (nbe.diagnostic.Engine.binder_failure.phys_kept t _ _ _ failure ht h).2,
        fun ctx ht hk h => (nbe.diagnostic.Engine.binder_failure.names_kept ctx _ _ _ failure ht hk h).2,
        (nbe.diagnostic.Engine.binder_failure.key_kept _ _ _ _ failure rfl).2⟩
    cases Result.ok_injective ret
    first
    | exact done
    | exact ⟨done, (WF.nbe.diagnostic.Engine.binder_failure.teuc_wf t ev c _ _ _ live failure).2⟩
  rw [ite_eq_right err] at ret
  cases Result.ok_injective ret
  first | exact restored | exact ⟨restored, live⟩))

set_option hygiene false in
local macro "worker_binder_enter " step:term : tactic => `(tactic| (
  obtain ⟨⟨arg, fresh⟩, make, run⟩ := bind_lift_ok $step
  have freshReady := (WF.nbe.Engine.fresh.teuc_wf t ev c _ _ _ _ fixed make).2
  have front : WorkerKept en fresh := kept.trans
    ⟨fun t ht h => (nbe.Engine.fresh.phys_kept t _ _ _ _ make ht h).2,
      fun ctx ht hk h => (nbe.Engine.fresh.names_kept ctx _ _ _ _ make ht hk h).2,
      (nbe.Engine.fresh.key_kept _ _ _ _ _ make rfl).2⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, inner⟩, _, call, run⟩ := bind_call_ok run
  have inside := (ih _ _ _ _ _ call).2 legal ⟨trivial, freshReady, trivial⟩
  have frames : WorkerKept en inner :=
    ⟨fun t ht h => by
        first
        | exact (inside.2.1 t ht ⟨front.1 t ht h, trivial⟩).2
        | exact (inside.2.1 t ht (nbe.View.val.phys_kept t _ _ _ seen ht
            (nbe.Engine.view.phys_kept t en view observe ht h)).2 ⟨front.1 t ht h, trivial⟩).2,
      fun ctx ht hk h => (inside.2.2.1 ctx ht hk ⟨front.2.1 ctx ht hk h, trivial⟩).2,
      (inside.2.2.2 _ ⟨front.2.2, trivial⟩).2⟩
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  obtain ⟨decr, _, ret⟩ := bind_eq_ok ret
  obtain ⟨failed, _, ret⟩ := bind_eq_ok ret))

set_option hygiene false in
local macro "worker_binder_tail " step:term : tactic => `(tactic| (
  worker_binder_enter $step
  worker_binder_restore))

private theorem Worker.Engine.fields_are_proofs (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.fields_are_proofs.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.fields_are_proofs.index x)
      (members Engine.fields_are_proofs.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.fields_are_proofs own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, ty⟩
  rw [show members Engine.fields_are_proofs.index = Engine.fields_are_proofs.member from member_eq% Engine.fields_are_proofs.index] at run
  unfold Engine.fields_are_proofs.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg isPi).symm.trans run)
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    repeat' split at ret
    all_goals
      cases Result.ok_injective ret
      exact kept
  replace run := (evalWith_dite_pos isPi).symm.trans run
  iterate 2 worker_frame_child (exact kept)
  rename_i equal _
  by_cases yes : equal = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
    exact kept
  worker_binder_tail ((evalWith_dite_pos yes).symm.trans run)

private theorem Worker.Engine.conv_eta (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_eta.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_eta.index x)
      (members Engine.conv_eta.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_eta own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.conv_eta.index = Engine.conv_eta.member from member_eq% Engine.conv_eta.index] at run
  unfold Engine.conv_eta.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  iterate 2 worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg isPi).symm.trans run)).1
    exact kept
  replace run := (evalWith_dite_pos isPi).symm.trans run
  iterate 3 worker_frame_child (exact kept)
  rename_i equal _
  by_cases yes : equal = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
    exact kept
  worker_binder_tail ((evalWith_dite_pos yes).symm.trans run)

worker_member Engine.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFail.call_once
    (capture, en, arg) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨trivial, (post.2.1 t ht h.1).2⟩,
      fun ctx ht hk h => ⟨trivial, (post.2.2.1 ctx ht hk h.1).2⟩, fun k h => post.2.2.2 k h.1⟩
  obtain ⟨_, cut⟩ := step.1
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨post.1.2, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h.1).2,
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h.1).2,
    fun k h => tail.2.2.2 k (post.2.2.2 k h.1).2⟩

private theorem worker_spine_stop (x : In Engine.conv_spines_loop.index)
    (r : core.result.Result Bool nbe.Fail) (next : nbe.Engine) (iter : core.ops.range.Range Usize)
    (kept : WorkerKept x.2.1 next) :
    let out : Out Engine.conv_spines_loop.index := .inr (r, next, iter, fun i => i)
    workerPhys Engine.conv_spines_loop.index x out ∧ workerNames Engine.conv_spines_loop.index x out ∧
      workerKey Engine.conv_spines_loop.index x out := by
  cases r <;>
    exact ⟨fun t ht h _ _ => ⟨trivial, kept.1 t ht h, trivial, trivial⟩,
      fun ctx ht hk h _ _ _ _ => ⟨trivial, kept.2.1 ctx ht hk h, trivial, trivial⟩,
      fun k h _ _ _ _ => ⟨trivial, kept.2.2.trans h, trivial, trivial⟩⟩

private theorem worker_spine_next (x : In Engine.conv_spines_loop.index)
    (next : nbe.Engine) (iter : core.ops.range.Range Usize) (out : Out Engine.conv_spines_loop.index)
    (kept : WorkerKept x.2.1 next)
    (tail : workerPhys Engine.conv_spines_loop.index (iter, next, x.2.2) out ∧
      workerNames Engine.conv_spines_loop.index (iter, next, x.2.2) out ∧
      workerKey Engine.conv_spines_loop.index (iter, next, x.2.2) out) :
    workerPhys Engine.conv_spines_loop.index x out ∧ workerNames Engine.conv_spines_loop.index x out ∧
      workerKey Engine.conv_spines_loop.index x out :=
  ⟨fun t ht h => tail.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2 k (kept.2.2.trans h)⟩

worker_member Engine.conv_spines_loop (iter, en, args) ih legal ready run =>
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ _ => h, fun _ _ _ h _ _ _ _ => h, fun _ h _ _ _ _ => h⟩
  obtain ⟨route, skip, run⟩ := bind_lift_ok run
  cases route
  case inr =>
    split at skip
    case isFalse => cases Result.ok_injective skip
    iterate 2 obtain ⟨_, _, skip⟩ := bind_eq_ok skip
    split at skip <;> cases Result.ok_injective skip
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
    exact worker_spine_next (iter, en, args) en _ _ (WorkerKept.refl en) tail.2
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨different, _, run⟩ := bind_lift_ok run
  obtain ⟨branch, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  by_cases ne : different = true
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg ne).symm.trans step)
    cases Result.ok_injective ret
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok finish)).2 legal ready
    exact worker_spine_next (iter, en, args) en _ _ (WorkerKept.refl en) tail.2
  obtain ⟨⟨r, first⟩, _, call, step⟩ := bind_call_ok ((evalWith_dite_pos ne).symm.trans step)
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready.2.1, trivial, trivial⟩
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
  cases r
  case Err =>
    cases Result.ok_injective ret
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective done
    exact worker_spine_stop (iter, en, args) _ _ _ kept
  rename_i equal
  cases equal
  case false =>
    cases Result.ok_injective ret
    obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
    cases Result.ok_injective done
    exact worker_spine_stop (iter, en, args) _ _ _ kept
  cases Result.ok_injective ret
  obtain ⟨_, cut⟩ := (ih _ _ _ _ _ call).1
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok finish)).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, post.1.2, ready.2.2⟩
  exact worker_spine_next (iter, en, args) first _ _ kept tail.2

worker_member Engine.structure_eta_loop (iter, en, induct, major, args) ih legal ready run =>
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => ⟨h, trivial⟩, fun _ _ _ h _ => ⟨h, trivial⟩, fun _ h => ⟨h, trivial⟩⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h hn => post.2.2.1 ctx ht hk h hn,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := step.1
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, post.1.2, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
    fun ctx ht hk h hn => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h hn).2 hn,
    fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩

worker_member Engine.major_premise (en, n, levels, args) ih legal ready run =>
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := step.1
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨res, _, loop, run⟩ := bind_call_ok run
  have tail := (ih _ _ _ _ _ loop).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, trivial, post.1.2, trivial, trivial, trivial⟩
  cases res <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1 <;>
    exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2,
      fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩

private theorem Worker.Engine.major_premise_loop (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.major_premise_loop.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.major_premise_loop.index x)
      (members Engine.major_premise_loop.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.major_premise_loop own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨args, iter, en, n, ls, ty⟩
  rw [show members Engine.major_premise_loop.index = Engine.major_premise_loop.member from member_eq% Engine.major_premise_loop.index] at run
  unfold Engine.major_premise_loop.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  have kept := WorkerKept.refl en
  have fixed := ready.2.2.1
  cases item
  all_goals
    worker_frame_child (exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h⟩,
      fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩)
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨pi, _, run⟩ := bind_lift_ok run
    by_cases isPi : pi = true
    case neg =>
      replace run := (evalWith_dite_neg isPi).symm.trans run
      try obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨⟨_, _⟩, _, diag, run⟩ := bind_body_ok run
      have src := Ext.major_function_expected_src (evalTransferWF_of_teuc hst fixed) legal diag
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h => ⟨trivial, (nbe.Engine.major_function_expected.phys_kept t _ _ _ _ _ src ht
          (kept.1 t ht h)).2⟩,
        fun ctx ht hk h hn => ⟨trivial, (nbe.Engine.major_function_expected.names_kept ctx _ _ _ _ _ src ht hk
          (kept.2.1 ctx ht hk h) hn).2⟩,
        fun k h => ⟨trivial, (nbe.Engine.major_function_expected.key_kept k _ _ _ _ _ src (kept.2.2.trans h)).2⟩⟩
    replace run := (evalWith_dite_pos isPi).symm.trans run
  · obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht (kept.1 t ht h),
      fun ctx ht hk h _ => post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
      fun k h => post.2.2.2 k (kept.2.2.trans h)⟩
  · worker_frame_child (exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h⟩,
      fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩)
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal
      ⟨trivial, trivial, fixed, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
      fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩

worker_member Engine.ty_pi (en, ty) ih legal ready run =>
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have early : route.elim (fun t => t = ty) (fun out =>
      workerPhys Engine.ty_pi.index (en, ty) out ∧ workerNames Engine.ty_pi.index (en, ty) out ∧
      workerKey Engine.ty_pi.index (en, ty) out) := by
    cases ty
    case Value =>
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      rfl
    obtain ⟨view, observe, step⟩ := bind_lift_ok step
    obtain ⟨p, _, read, step⟩ := bind_body_ok step
    obtain ⟨pk, kind, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok step).1
    obtain ⟨pi, test, ret⟩ := bind_eq_ok ret
    by_cases yes : pi = true
    case neg =>
      rw [ite_eq_right yes] at ret
      cases Result.ok_injective ret
      rfl
    rw [ite_eq_left yes] at ret
    obtain ⟨⟨dom, body⟩, binary, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    refine ⟨?_, fun _ _ _ h => ⟨fun _ _ => trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
    intro t ht h _
    have hv := nbe.Engine.view.phys_kept t en view observe ht h
    have src := Leap.Host.Transfer.nbe.View.impl.packed_src (hv.1 ▸ ht.store.terms.store.packed) legal read
    have hp := view_packed_fact t src hv ht
    have isPi : pk = .Pi := by
      subst pi
      cases pk <;> first | rfl | cases Result.ok_injective test
    subst pk
    exact ⟨fun _ eq => by cases eq; exact worker_binder_bounds kind rfl binary t hp.2, h⟩
  cases route
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact early
  change _ = ty at early
  subst ty
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ step
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have valid := allReplies_suffix (cut ▸ legal)
  have post := child.2 valid ⟨ready.1, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h hp => post.2.1 t ht h hp, fun ctx ht hk h => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := child.1
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have tail := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ valid)) ⟨post.1.2, trivial⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact ⟨fun t ht h hp => tail.2.1 t ht (post.2.1 t ht h hp).2,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2,
      fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩
  obtain ⟨view, observe, ret⟩ := bind_eq_ok ret
  obtain ⟨node, read, ret⟩ := bind_eq_ok ret
  cases node <;> cases Result.ok_injective ret
  all_goals
    refine ⟨?_, fun ctx ht hk h => ⟨fun _ _ => trivial, (tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2).2⟩,
      fun k h => ⟨trivial, (tail.2.2.2 k (post.2.2.2 k h).2).2⟩⟩
    intro t ht h hp
    have frame := (tail.2.1 t ht (post.2.1 t ht h hp).2).2
    refine ⟨?_, frame⟩
    intro _ eq
    cases eq
  all_goals
    first | exact trivial | exact (nbe.View.val.phys_kept t _ _ _ read ht (nbe.Engine.view.phys_kept t last view observe ht frame)).2

set_option hygiene false in
local macro "worker_congruent_guard" : tactic => `(tactic| (
  obtain ⟨eq, _, run⟩ := bind_lift_ok run
  by_cases same : eq = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos same).symm.trans run)).1
    exact WorkerKept.refl en
  replace run := (evalWith_dite_neg same).symm.trans run
  by_cases zero : budget = 0#u32
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans run)).1
    exact WorkerKept.refl en
  replace run := (evalWith_dite_neg zero).symm.trans run))

set_option hygiene false in
local macro "worker_same_closure" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, _, step, run⟩ := bind_body_ok run
  have src := Ext.same_closure_src (evalTransferWF_of_teuc hst ready.1) legal step
  have kept : WorkerKept en next :=
    ⟨fun t ht h => (nbe.Engine.same_closure.phys_kept t _ _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.same_closure.names_kept ctx _ _ _ _ src ht hk h).2,
      (nbe.Engine.same_closure.key_kept _ _ _ _ _ src rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kept
  rename_i equal
  by_cases yes : equal = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans run)).1
    exact kept
  replace run := (evalWith_dite_neg yes).symm.trans run
  obtain ⟨_, cut⟩ := body_prefix _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := (WF.nbe.Engine.same_closure.teuc_wf t ev c _ _ _ _ ready.1 src).2))

private theorem Worker.Engine.congruent_body (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.congruent_body.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.congruent_body.index x)
      (members Engine.congruent_body.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.congruent_body own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, a, b, budget⟩
  rw [show members Engine.congruent_body.index = Engine.congruent_body.member from member_eq% Engine.congruent_body.index] at run
  unfold Engine.congruent_body.member at run
  suffices kept : WorkerKept en out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, kept.1 t ht h, trivial⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, kept.2.1 ctx ht hk h, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h, trivial⟩⟩
  worker_congruent_guard
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  worker_same_closure
  have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
  exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2.1, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1,
    (post.2.2.2 _ rfl).2.1⟩


private theorem Worker.Engine.congruent (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.congruent.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.congruent.index x)
      (members Engine.congruent.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.congruent own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, a, b, budget⟩
  rw [show members Engine.congruent.index = Engine.congruent.member from member_eq% Engine.congruent.index] at run
  unfold Engine.congruent.member at run
  suffices kept : WorkerKept en out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, kept.1 t ht h, trivial⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, kept.2.1 ctx ht hk h, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h, trivial⟩⟩
  worker_congruent_guard
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  by_cases cached : hit = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos cached).symm.trans run)).1
    exact WorkerKept.refl en
  replace run := (evalWith_dite_neg cached).symm.trans run
  worker_same_closure
  obtain ⟨miss, _, run⟩ := bind_lift_ok run
  by_cases rejected : miss = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos rejected).symm.trans run)).1
    exact kept
  obtain ⟨⟨r, last, _⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_neg rejected).symm.trans run)
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial⟩
  have done : WorkerKept en last := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2.1, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1,
      (post.2.2.2 _ rfl).2.1⟩
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact done
  obtain ⟨_, write, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact done.trans ⟨fun t ht h => nbe.region.Engine.record_congruence_region.phys_kept t _ _ _ _ _ _ write ht h,
      fun ctx ht hk h => nbe.region.Engine.record_congruence_region.names_kept ctx _ _ _ _ _ _ write ht hk h,
      nbe.region.Engine.record_congruence_region.key_kept _ _ _ _ _ _ _ write rfl⟩

private theorem worker_congruent_next (x : In Engine.congruent_step_loop.index)
    (next : nbe.Engine) (iter : core.ops.range.Range Usize) (budget : U32)
    (out : Out Engine.congruent_step_loop.index)
    (kept : WorkerKept x.2.1 next)
    (tail : workerPhys Engine.congruent_step_loop.index (iter, next, x.2.2.1, x.2.2.2.1, budget, x.2.2.2.2.2) out ∧
      workerNames Engine.congruent_step_loop.index (iter, next, x.2.2.1, x.2.2.2.1, budget, x.2.2.2.2.2) out ∧
      workerKey Engine.congruent_step_loop.index (iter, next, x.2.2.1, x.2.2.2.1, budget, x.2.2.2.2.2) out) :
    workerPhys Engine.congruent_step_loop.index x out ∧ workerNames Engine.congruent_step_loop.index x out ∧
      workerKey Engine.congruent_step_loop.index x out :=
  ⟨fun t ht h => tail.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2 k (kept.2.2.trans h)⟩

worker_member Engine.congruent_step_loop (iter, en, x, y, budget, args) ih legal ready run =>
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ _ => ⟨h, trivial⟩, fun _ _ _ h => by intros; exact ⟨h, trivial⟩,
      fun _ h _ _ _ _ => ⟨h, trivial⟩⟩
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next, remaining⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial, trivial, trivial⟩
  have kept : WorkerKept en next :=
    ⟨fun t ht h => (post.2.1 t ht h).2.1, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1,
      (post.2.2.2 _ rfl).2.1⟩
  obtain ⟨s, branch, run⟩ := bind_lift_ok run
  cases r
  case' Ok val =>
    cases val
    case true =>
      cases Result.ok_injective branch
      obtain ⟨_, cut⟩ := step.1
      have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
        ⟨trivial, post.1.2.1, trivial, trivial, trivial, ready.2.2.2.2.2⟩
      exact worker_congruent_next (iter, en, x, y, budget, args) next _ remaining _ kept tail.2
  all_goals
    cases Result.ok_injective branch
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ _ => post.2.1 t ht h, fun ctx ht hk h => by intros; exact post.2.2.1 ctx ht hk h,
      fun k h _ _ _ _ => post.2.2.2 k h⟩

private theorem Worker.Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index x)
      (members Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨⟨flag, left, right, depth⟩, en, arg⟩
  rw [show members Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index = Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member from member_eq% Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index] at run
  unfold Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member at run
  suffices kept : WorkerKept en out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, kept.1 t ht h.1, trivial⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, kept.2.1 ctx ht hk h.1, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h.1, trivial⟩⟩
  have fixed := ready.2.1
  have kept := WorkerKept.refl en
  obtain ⟨s, _, pair, finish⟩ := MBody.evalWith_bind_ok run
  by_cases kind : flag = true
  case' pos => have run := (evalWith_dite_pos kind).symm.trans pair
  case' neg => have run := (evalWith_dite_neg kind).symm.trans pair
  all_goals
    iterate 2 worker_frame_child (cases Result.ok_injective (MBody.evalWith_lift_ok finish).1; exact kept)
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective ret
    first
    | replace finish := (evalWith_dite_pos kind).symm.trans finish
    | replace finish := (evalWith_dite_neg kind).symm.trans finish
    obtain ⟨⟨_, last, _⟩, _, call, finish⟩ := bind_call_ok finish
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2.1, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1,
      (post.2.2.2 _ rfl).2.1⟩

private theorem Worker.Engine.under01Boolcongruent_stepclosure (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.under01Boolcongruent_stepclosure.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.under01Boolcongruent_stepclosure.index x)
      (members Engine.under01Boolcongruent_stepclosure.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.under01Boolcongruent_stepclosure own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, dom, flag, left, right, depth⟩
  rw [show members Engine.under01Boolcongruent_stepclosure.index = Engine.under01Boolcongruent_stepclosure.member from member_eq% Engine.under01Boolcongruent_stepclosure.index] at run
  unfold Engine.under01Boolcongruent_stepclosure.member at run
  suffices kept : WorkerKept en out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, kept.1 t ht h, trivial⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, kept.2.1 ctx ht hk h, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h, trivial⟩⟩
  have kept := WorkerKept.refl en
  have fixed := ready.1
  obtain ⟨⟨arg, fresh⟩, make, run⟩ := bind_lift_ok run
  have freshReady := (WF.nbe.Engine.fresh.teuc_wf t ev c _ _ _ _ fixed make).2
  have front : WorkerKept en fresh := kept.trans
    ⟨fun t ht h => (nbe.Engine.fresh.phys_kept t _ _ _ _ make ht h).2,
      fun ctx ht hk h => (nbe.Engine.fresh.names_kept ctx _ _ _ _ make ht hk h).2,
      (nbe.Engine.fresh.key_kept _ _ _ _ _ make rfl).2⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, inner, cap⟩, _, call, run⟩ := bind_call_ok run
  have inside := (ih _ _ _ _ _ call).2 legal ⟨trivial, freshReady, trivial⟩
  have frames : WorkerKept en inner := front.trans
    ⟨fun t ht h => (inside.2.1 t ht ⟨h, trivial⟩).2.1,
      fun ctx ht hk h => (inside.2.2.1 ctx ht hk ⟨h, trivial⟩).2.1,
      (inside.2.2.2 _ ⟨rfl, trivial⟩).2.1⟩
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  obtain ⟨decr, _, ret⟩ := bind_eq_ok ret
  obtain ⟨failed, _, ret⟩ := bind_eq_ok ret
  rcases cap with ⟨_, _, _, _⟩
  worker_binder_restore

private theorem Worker.Engine.observe_whnf (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.observe_whnf.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.observe_whnf.index x)
      (members Engine.observe_whnf.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.observe_whnf own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v, n, start⟩
  rw [show members Engine.observe_whnf.index = Engine.observe_whnf.member from member_eq% Engine.observe_whnf.index] at run
  unfold Engine.observe_whnf.member at run
  worker_result_frame en out
  obtain ⟨same, _, run⟩ := bind_lift_ok run
  obtain ⟨s, mid, branch, tail⟩ := MBody.evalWith_bind_ok run
  have walk : s = .inl () → mid = q → WorkerKept en out.2 := by
    rintro rfl eq
    subst mid
    obtain ⟨⟨r, next⟩, cursor, step, tail⟩ := bind_call_ok tail
    obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok tail
    have post := (ih _ _ _ _ _ step).2 legal ⟨ready.1, trivial, trivial⟩
    have kept : WorkerKept en next :=
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
    split at finish <;> cases Result.ok_injective finish <;> exact kept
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
    have skip : s₂ = .inl () → mid = q → WorkerKept en out.2 := by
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
    have post := (ih _ _ _ _ _ step).2 legal ⟨ready.1, trivial⟩
    exact ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩

set_option hygiene false in
local macro "worker_trial_commit" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, finish⟩ := bind_eq_ok finish
  obtain ⟨_, loop, finish⟩ := bind_eq_ok finish
  cases Result.ok_injective finish
  refine ⟨?_, ?_, kept.2.2⟩
  · intro t ht h
    have old := kept.1 t ht h
    exact ⟨old.1, nbe.reduction.Engine.scoped_whnf_loop.phys_kept t _ _ _ loop ht old.2.1, old.2.2⟩
  · intro ctx ht hk h
    obtain ⟨ht', env, packed, extra, store, fail⟩ := kept.2.1 ctx ht hk h
    exact ⟨ht', env, packed, extra, nbe.reduction.Engine.scoped_whnf_loop.names_kept ctx _ _ _ loop ht hk store, fail⟩))

private theorem Worker.reduction.Engine.scoped_whnf (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In reduction.Engine.scoped_whnf.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c reduction.Engine.scoped_whnf.index x)
      (members reduction.Engine.scoped_whnf.index x) := by
  apply worker_step (ArbL014.Teuc.reduction.Engine.scoped_whnf own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v⟩
  rw [show members reduction.Engine.scoped_whnf.index = reduction.Engine.scoped_whnf.member from member_eq% reduction.Engine.scoped_whnf.index] at run
  unfold reduction.Engine.scoped_whnf.member at run
  worker_result_frame en out
  obtain ⟨checkpoint, capture, run⟩ := bind_lift_ok run
  obtain ⟨first, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨trial, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next⟩, mid, step, run⟩ := bind_call_ok run
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok run
  have post := (ih _ _ _ _ _ step).2 legal ⟨ready.1, trivial, trivial⟩
  have kept : WorkerKept en next :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨_, _, finish⟩ := bind_eq_ok finish
  obtain ⟨admission, _, finish⟩ := bind_eq_ok finish
  obtain ⟨s, branch, finish⟩ := bind_eq_ok finish
  cases r with
  | Err _ =>
    cases Result.ok_injective branch
    worker_trial_commit
  | Ok val =>
    obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    obtain ⟨choice, selected, branch⟩ := bind_eq_ok branch
    have keep : choice = .inl next.s → WorkerKept en out.2 := by
      rintro rfl
      cases Result.ok_injective branch
      worker_trial_commit
    split at selected
    · dsimp only at selected
      split at selected
      · obtain ⟨cleared, _, selected⟩ := bind_eq_ok selected
        obtain ⟨restored, restore, selected⟩ := bind_eq_ok selected
        cases Result.ok_injective selected
        cases Result.ok_injective branch
        cases Result.ok_injective finish
        exact ⟨fun t ht h => nbe.reduction.ReductionCheckpoint.restore.phys_kept t _ _ _ _ _ restore ht
            (nbe.reduction.ReductionCheckpoint.new.phys_kept t _ _ capture ht h) (kept.1 t ht h),
          fun ctx ht hk h => nbe.reduction.ReductionCheckpoint.restore.names_kept ctx _ _ _ _ _ restore ht hk
            (nbe.reduction.ReductionCheckpoint.new.names_kept ctx _ _ capture ht hk h) (kept.2.1 ctx ht hk h),
          nbe.reduction.ReductionCheckpoint.restore.key_kept _ _ _ _ _ _ restore kept.2.2⟩
      · exact keep (Result.ok_injective selected).symm
    · exact keep (Result.ok_injective selected).symm

private theorem Worker.reduction.Engine.scoped_eval (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In reduction.Engine.scoped_eval.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c reduction.Engine.scoped_eval.index x)
      (members reduction.Engine.scoped_eval.index x) := by
  apply worker_step (ArbL014.Teuc.reduction.Engine.scoped_eval own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, env₁, e, p⟩
  rw [show members reduction.Engine.scoped_eval.index = reduction.Engine.scoped_eval.member from member_eq% reduction.Engine.scoped_eval.index] at run
  unfold reduction.Engine.scoped_eval.member at run
  iterate 6 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨same, _, run⟩ := bind_lift_ok run
  obtain ⟨s, branch, tail⟩ := bind_lift_ok run
  have miss : s = .inl () → workerPhys reduction.Engine.scoped_eval.index (en, env₁, e, p) out ∧
      workerNames reduction.Engine.scoped_eval.index (en, env₁, e, p) out ∧
      workerKey reduction.Engine.scoped_eval.index (en, env₁, e, p) out := by
    rintro rfl
    obtain ⟨⟨r, next⟩, mid, guardRun, run⟩ := MBody.evalWith_bind_ok tail
    have post : workerPhys reduction.Engine.scoped_eval.index (en, env₁, e, p) (r, next) ∧
        workerNames reduction.Engine.scoped_eval.index (en, env₁, e, p) (r, next) ∧
        workerKey reduction.Engine.scoped_eval.index (en, env₁, e, p) (r, next) := by worker_memo_guard
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Ok => obtain ⟨_, _, ret⟩ := bind_eq_ok ret; cases Result.ok_injective ret; exact post
    cases Result.ok_injective ret
    exact post
  cases same
  case false => exact miss (Result.ok_injective branch).symm
  rw [ite_eq_left rfl] at branch
  split at branch
  · cases Result.ok_injective branch
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    exact ⟨fun _ _ h _ => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h => ⟨trivial, h⟩⟩
  exact miss (Result.ok_injective branch).symm

private theorem worker_probe_kept {en next : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    {q rest : Cursor pureSignature}
    (run : (Engine.charge_probe en).eval (Engine.charge_probe en).entry q = .ok ((r, next), rest)) :
    WorkerKept en next := by
  rw [Engine.charge_probe.eq_body] at run
  obtain ⟨⟨beat, live⟩, _, step, run⟩ := body_bind_ok run
  have kept := worker_heartbeat_kept step
  obtain ⟨ret, _⟩ := body_lift_ok run
  cases beat
  case Err =>
    cases Result.ok_injective ret
    exact kept
  simp only [Aeneas.Std.uncurry_apply_pair] at ret
  cases h : live.probe with
  | none =>
    simp only [h] at ret
    cases Result.ok_injective ret
    exact kept
  | some left =>
    simp only [h] at ret
    split at ret
    · obtain ⟨d, msg, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, last⟩, failRun, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      refine kept.trans ⟨?_, ?_, (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩
      · intro t ht h
        refine (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h ?_).2
        intro f conv
        cases Result.ok_injective conv
        exact diagnostic_str_fact t msg
      intro ctx ht hk h
      refine (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h ?_).2
      exact fun _ conv => names_from_error conv
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact kept

private theorem worker_fail_unsupported_kept {e0 e1 : nbe.Engine} {d : error.Diagnostic}
    {f : nbe.Fail} {s : Str}
    (msg : core.convert.IntoFrom.into error.Diagnostic.Insts.CoreConvertFromShared0Str s = .ok d)
    (failRun : nbe.Engine.fail (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromErrorDiagnostic)
      e0 (error_ast.Error.Unsupported d) = .ok (f, e1)) :
    WorkerKept e0 e1 :=
  ⟨fun t ht h => (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h
      (fun _ conv => by cases Result.ok_injective conv; exact diagnostic_str_fact t msg)).2,
    fun ctx ht hk h => (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h
      (fun _ conv => names_from_error conv)).2,
    (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩

private theorem worker_checkpoint {t : term.Terms} {ev : env.Environment} {c : synthetic.Context}
    {en dst : nbe.Engine} {roots : Slice nbe.V} {moved : alloc.vec.Vec nbe.V}
    (fixed : TEUCFrame.holds t ev c en)
    (copy : nbe.region.Engine.checkpoint_region en roots = .ok (moved, dst)) :
    WorkerKept en dst ∧ TEUCFrame.holds t ev c dst :=
  ⟨⟨fun t ht h => (nbe.region.Engine.checkpoint_region.phys_kept t _ _ _ copy ht h).2,
    fun ctx ht hk h => (nbe.region.Engine.checkpoint_region.names_kept ctx _ _ _ copy ht hk h).2,
    (nbe.region.Engine.checkpoint_region.key_kept _ _ _ _ copy rfl).2⟩,
    (WF.nbe.region.Engine.checkpoint_region.teuc_wf _ _ _ _ _ _ fixed copy).2⟩

private theorem worker_admission {t : term.Terms} {ev : env.Environment} {c : synthetic.Context}
    {en dst : nbe.Engine} {entry : Usize} {opened : Bool}
    (fixed : TEUCFrame.holds t ev c en)
    (start : nbe.region.Engine.maybe_open_region en entry = .ok (opened, dst)) :
    WorkerKept en dst ∧ TEUCFrame.holds t ev c dst :=
  ⟨⟨fun t ht h => (nbe.region.Engine.maybe_open_region.phys_kept t _ _ _ start ht h).2,
    fun ctx ht hk h => (nbe.region.Engine.maybe_open_region.names_kept ctx _ _ _ start ht hk h).2,
    (nbe.region.Engine.maybe_open_region.key_kept _ _ _ _ start rfl).2⟩,
    (WF.nbe.region.Engine.maybe_open_region.teuc_wf _ _ _ _ _ _ fixed start).2⟩

set_option hygiene false in
local macro "resume_whnf_worker" : tactic => `(tactic| (
    have child := (ih _ _ _ _ _ (MBody.evalWith_call_ok tailRun)).2 valid ⟨trivial, fixed, ready.2.2⟩
    exact kept.trans ⟨fun t ht h => (child.2.1 t ht h).2.1,
      fun ctx ht hk h => (child.2.2.1 ctx ht hk h (by rw [ready.2.2.2.2.2.2.2.2.2.2.1, ← fixed.2.1]; exact h.2.1)).2.1,
      (child.2.2.2 _ rfl (ready.2.2.2.2.2.2.2.2.2.2.1.trans fixed.2.1.symm)
        (ready.2.2.2.2.2.2.2.2.2.2.2.trans fixed.2.2.1.symm)).2.1⟩))

private theorem worker_scan (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.whnf_walk_inner_loop0.index) :
    MBodySpec (workerSpec own t ev c)
      (fun _ s2 _ => s2 = .inl x.2.1.known ∨ ∃ next p, s2 = .inr p ∧ WorkerKept x.2.1 next ∧
        (p = (.Ok x.1, next, x.2.2.2.2.1, x.2.2.2.2.2.1) ∨ ∃ f, p = (.Err f, next, x.2.2.2.2.1, x.2.2.2.2.2.1)))
      (workerScan x) := by
  intro calls ih q s2 qg gate
  rcases x with ⟨cur, en, v, b, owned, trail, entry, tort, power, steps, env₁, ctx⟩
  unfold workerScan at gate
  cases b with
  | false =>
    obtain ⟨gv, -⟩ := MBody.evalWith_lift_ok
      ((evalWith_dite_neg (p := (false = true)) (by decide)).symm.trans gate)
    exact .inl (Result.ok_injective gv).symm
  | true =>
    replace gate := (evalWith_dite_pos (p := (true = true)) rfl).symm.trans gate
    obtain ⟨_, -, gate⟩ := bind_lift_ok gate
    obtain ⟨v3, -, gate⟩ := bind_lift_ok gate
    have leaf : ∀ {x calls q},
        (MBody.lift (In := In) (Out := Out) (Result.ok (Sum.inl x))).evalWith calls
        (MBody.lift (In := In) (Out := Out) (Result.ok (Sum.inl x))).entry q = .ok (s2, qg) →
        s2 = .inl x := fun g => by
      obtain ⟨gv, -⟩ := MBody.evalWith_lift_ok g
      exact (Result.ok_injective gv).symm
    rcases v3 with ⟨hd3, sp3⟩ | _ | _ | _ | _ | _ | _ | _
    rotate_left
    all_goals try exact .inl (leaf gate)
    rcases hd3 with _ | _ | _ | _ | _ | ⟨n3, l3, c3⟩
    rotate_left 5
    all_goals try exact .inl (leaf gate)
    cases c3
    all_goals try exact .inl (leaf gate)
    obtain ⟨bs, -, gate⟩ := bind_lift_ok gate
    obtain ⟨s3, q3, g3, gate⟩ := MBody.evalWith_bind_ok gate
    obtain ⟨gv, -⟩ := MBody.evalWith_lift_ok gate
    by_cases hsucc : bs = true
    case neg =>
      obtain ⟨g3v, -⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hsucc).symm.trans g3)
      cases Result.ok_injective g3v
      exact .inl (Result.ok_injective gv).symm
    replace g3 := (evalWith_dite_pos hsucc).symm.trans g3
    obtain ⟨_, -, g3⟩ := bind_lift_ok g3
    obtain ⟨len, -, g3⟩ := bind_lift_ok g3
    by_cases hlen : len = 1#u32
    case neg =>
      obtain ⟨g3v, -⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hlen).symm.trans g3)
      cases Result.ok_injective g3v
      exact .inl (Result.ok_injective gv).symm
    replace g3 := (evalWith_dite_pos hlen).symm.trans g3
    obtain ⟨_, -, g3⟩ := bind_lift_ok g3
    obtain ⟨s4, -, g3⟩ := bind_lift_ok g3
    by_cases hred : s4.red = nbe.NONE
    case neg =>
      obtain ⟨g3v, -⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg hred).symm.trans g3)
      cases Result.ok_injective g3v
      exact .inr ⟨en, _, (Result.ok_injective gv).symm, WorkerKept.refl en, .inl rfl⟩
    obtain ⟨⟨rp, en1⟩, qp, hcp, g3⟩ := bind_body_ok ((evalWith_dite_pos hred).symm.trans g3)
    have kp := worker_probe_kept hcp
    obtain ⟨g3v, -⟩ := MBody.evalWith_lift_ok g3
    cases rp with
    | Ok _ =>
      cases Result.ok_injective g3v
      exact .inr ⟨en1, _, (Result.ok_injective gv).symm, kp, .inl rfl⟩
    | Err e2 =>
      cases Result.ok_injective g3v
      exact .inr ⟨en1, _, (Result.ok_injective gv).symm, kp, .inr ⟨e2, rfl⟩⟩

private theorem worker_walk_stop {en next : nbe.Engine} {scan owned : Bool} {v cur : nbe.V}
    {path : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V} {out : Out Engine.whnf_walk_inner_loop0.index}
    (kept : WorkerKept en next)
    (ret : (if scan = true then Result.ok (core.result.Result.Ok v, next, owned, path)
      else do
        let trail ← smallvec.SmallVec.push (ArrayT8.Insts.SmallvecArray nbe.V) path cur
        Result.ok (core.result.Result.Ok v, next, owned, trail)) = Result.ok out) :
    WorkerKept en out.2.1 := by
  split at ret <;> [skip; obtain ⟨_, _, ret⟩ := bind_eq_ok ret] <;> cases Result.ok_injective ret <;> exact kept

private theorem Worker.Engine.whnf_walk_inner_loop0 (own : Option InputId) (t : term.Terms)
    (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev)
    (x : In Engine.whnf_walk_inner_loop0.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.whnf_walk_inner_loop0.index x)
      (members Engine.whnf_walk_inner_loop0.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.whnf_walk_inner_loop0 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨cur, en, v, b, owned, trail, entry, tort, power, steps, env₁, ctx⟩
  member_entry ready
  rw [show members Engine.whnf_walk_inner_loop0.index = Engine.whnf_walk_inner_loop0.member from
    member_eq% Engine.whnf_walk_inner_loop0.index] at run
  unfold Engine.whnf_walk_inner_loop0.member at run
  suffices kept : WorkerKept en out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> trivial, kept.1 t ht h, trivial, trivial⟩,
      fun ctx ht hk h _ => ⟨by cases out.1 <;> trivial, kept.2.1 ctx ht hk h, trivial, trivial⟩,
      fun _ h _ _ => ⟨trivial, kept.2.2.trans h, trivial, trivial⟩⟩
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .refl _
  obtain ⟨s2, qg, gate, walk⟩ := MBody.evalWith_bind_ok run
  clear run
  have hgate := worker_scan own t ev c (cur, en, v, b, owned, trail, entry, tort, power, steps, env₁, ctx)
    calls ih q s2 qg gate
  rcases hgate with rfl | ⟨next, p, rfl, kept, hp⟩
  rotate_left
  · obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok walk
    rcases hp with rfl | ⟨_, rfl⟩ <;> cases Result.ok_injective finish <;> exact kept
  obtain ⟨_, hu⟩ := member_prefix (fun i x q w mid h => (ih i x q w mid h).1) _ _ gate
  clear gate
  replace legal := allReplies_suffix (hu ▸ legal)
  obtain ⟨⟨engine, path, here, slow⟩, prepare, walk⟩ := bind_lift_ok walk
  have prepared : WorkerKept en engine ∧ TEUCFrame.holds t ev c engine := by
    split at prepare
    · obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
      split at prepare
      · iterate 3 obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        obtain ⟨⟨filtered, _⟩, keep, prepare⟩ := bind_eq_ok prepare
        have same := (Region.trail_filter (P := fun _ => True) _ _ _ _ keep
          (fun _ _ => trivial) (fun _ _ _ => trivial)).1
        subst filtered
        obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        obtain ⟨⟨_, after⟩, copy, prepare⟩ := bind_eq_ok prepare
        iterate 2 obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        cases Result.ok_injective prepare
        exact worker_checkpoint ready.2.1 copy
      cases Result.ok_injective prepare
      exact ⟨.refl _, ready.2.1⟩
    cases Result.ok_injective prepare
    exact ⟨.refl _, ready.2.1⟩
  obtain ⟨⟨r, next⟩, mid, step, selected⟩ := bind_call_ok walk
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨prepared.2, trivial, trivial⟩
  have kept : WorkerKept en next := prepared.1.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok selected).1
    exact kept
  | Ok value =>
    obtain ⟨_, cut⟩ := child.1
    have valid := allReplies_suffix (cut ▸ legal)
    have fixed : TEUCFrame.holds t ev c next := post.1.2
    cases value with
    | none =>
      have ret := (MBody.evalWith_lift_ok selected).1
      exact worker_walk_stop kept ret
    | some val =>
      obtain ⟨_, _, selected⟩ := bind_lift_ok selected
      obtain ⟨_, _, selected⟩ := bind_lift_ok selected
      obtain ⟨isNeuB, _, selected⟩ := bind_lift_ok selected
      by_cases isNeu : isNeuB = true
      · replace selected := (evalWith_dite_pos isNeu).symm.trans selected
        obtain ⟨eqTort, _, selected⟩ := bind_lift_ok selected
        by_cases cyc : eqTort = true
        · replace selected := (evalWith_dite_pos cyc).symm.trans selected
          have hcyc : ∃ f last, out = (.Err f, last, owned, path) ∧ WorkerKept en last := by
            by_cases probing : core.option.Option.is_some next.probe = true
            · obtain ⟨selVal, -⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos probing).symm.trans selected)
              obtain ⟨_, msg, selVal⟩ := bind_eq_ok selVal
              obtain ⟨⟨f, last⟩, failRun, selVal⟩ := bind_eq_ok selVal
              have keptAb : WorkerKept en { next with aborted := true } := kept
              exact ⟨f, last, (Result.ok_injective selVal).symm, keptAb.trans (worker_fail_unsupported_kept msg failRun)⟩
            · replace selected := (evalWith_dite_neg probing).symm.trans selected
              obtain ⟨lim, _, selected⟩ := bind_lift_ok selected
              by_cases isLim : lim = true
              · replace selected := (evalWith_dite_pos isLim).symm.trans selected
                obtain ⟨b4, _, selected⟩ := bind_lift_ok selected
                obtain ⟨⟨r2, nextH⟩, _, beat, selected⟩ := bind_body_ok selected
                have keptB : WorkerKept en { next with budget := b4 } := kept
                have keptH := keptB.trans (worker_heartbeat_kept (en := { next with budget := b4 }) beat)
                obtain ⟨selVal, -⟩ := MBody.evalWith_lift_ok selected
                cases r2 with
                | Ok _ =>
                  obtain ⟨_, msg, selVal⟩ := bind_eq_ok selVal
                  obtain ⟨⟨f, last⟩, failRun, selVal⟩ := bind_eq_ok selVal
                  exact ⟨f, last, (Result.ok_injective selVal).symm, keptH.trans (worker_fail_unsupported_kept msg failRun)⟩
                | Err e2 =>
                  exact ⟨e2, nextH, (Result.ok_injective selVal).symm, keptH⟩
              · obtain ⟨selVal, -⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg isLim).symm.trans selected)
                obtain ⟨_, msg, selVal⟩ := bind_eq_ok selVal
                obtain ⟨⟨f, last⟩, failRun, selVal⟩ := bind_eq_ok selVal
                exact ⟨f, last, (Result.ok_injective selVal).symm, kept.trans (worker_fail_unsupported_kept msg failRun)⟩
          obtain ⟨f, last, rfl, keptL⟩ := hcyc
          exact keptL
        · replace selected := (evalWith_dite_neg cyc).symm.trans selected
          iterate 3 obtain ⟨_, _, selected⟩ := bind_lift_ok selected
          by_cases scan : b = true
          · have tailRun := (evalWith_dite_pos scan).symm.trans selected
            resume_whnf_worker
          replace selected := (evalWith_dite_neg scan).symm.trans selected
          by_cases threshold : alloc.vec.Vec.len next.s.vals ≥ next.region_at
          case neg =>
            have tailRun := (evalWith_dite_neg threshold).symm.trans selected
            resume_whnf_worker
          replace selected := (evalWith_dite_pos threshold).symm.trans selected
          by_cases empty : core.option.Option.is_none next.region = true
          case neg =>
            have tailRun := (evalWith_dite_neg empty).symm.trans selected
            resume_whnf_worker
          obtain ⟨⟨opened, current⟩, start, selected⟩ := bind_lift_ok ((evalWith_dite_pos empty).symm.trans selected)
          have started := worker_admission fixed start
          have kept := kept.trans started.1
          have fixed := started.2
          by_cases admitted : opened = true
          · have tailRun := (evalWith_dite_pos admitted).symm.trans selected
            resume_whnf_worker
          have tailRun := (evalWith_dite_neg admitted).symm.trans selected
          resume_whnf_worker
      · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_neg isNeu).symm.trans selected)).1
        exact worker_walk_stop kept ret

private theorem Worker.Engine.step (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.step.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.step.index x)
      (members Engine.step.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.step own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v, whnf⟩
  rw [show members Engine.step.index = Engine.step.member from member_eq% Engine.step.index] at run
  unfold Engine.step.member at run
  worker_result_frame en out
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨value, read, run⟩ := bind_lift_ok run
  cases value
  case Neutral hd sp =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨slot, _, run⟩ := bind_lift_ok run
    dsimp only at run
    by_cases uncached : slot.red.bv = 4294967295#32
    case neg =>
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg uncached).symm.trans run)
      split at ret
      · simp only [eq_rec_constant] at ret
        cases Result.ok_injective ret
        exact .refl en
      cases Result.ok_injective ret
      exact .refl en
    obtain ⟨⟨charge, live⟩, _, step, run⟩ := bind_body_ok ((evalWith_dite_pos uncached).symm.trans run)
    have front := worker_probe_kept step
    cases charge
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact front
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    obtain ⟨ht, he, hc, hs, _⟩ := Rec.charge_probe_run_frame step
    have fixed : TEUCFrame.holds t ev c live :=
      ⟨ht.trans ready.1.1, he.trans ready.1.2.1, hc.trans ready.1.2.2.1,
        hs ▸ ready.1.2.2.2.1, hs ▸ ready.1.2.2.2.2⟩
    obtain ⟨⟨r, next⟩, _, guardRun, run⟩ := MBody.evalWith_bind_ok run
    have kept : WorkerKept en next := by
      obtain ⟨depth, _, guardRun⟩ := bind_lift_ok guardRun
      by_cases over : depth > live.depth_limit
      · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans guardRun)).1
        obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        exact front.trans ⟨fun t ht h => (nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h).2,
          fun ctx ht hk h => (nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h).2,
          (nbe.Engine.fail_depth_limit.key_kept _ _ _ failRun rfl).2⟩
      obtain ⟨⟨_, _⟩, _, call, guardRun⟩ := bind_call_ok ((evalWith_dite_neg over).symm.trans guardRun)
      have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ⟨trivial, fixed⟩
      obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok guardRun).1
      cases Result.ok_injective ret
      exact ⟨fun t ht h => (post.2.1 t ht (front.1 t ht h)).2,
        fun ctx ht hk h => (post.2.2.1 ctx ht hk
          (view_names_val_fact ctx read (nbe.Engine.view.names_kept ctx en view observe ht hk h))
          (front.2.1 ctx ht hk h)).2, (post.2.2.2 _ front.2.2).2⟩
    obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact kept
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨_, write, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact kept.trans ⟨fun t ht h => nbe.region.Engine.set_red.phys_kept t _ _ _ _ write ht h,
        fun ctx ht hk h => nbe.region.Engine.set_red.names_kept ctx _ _ _ _ write ht hk h,
        nbe.region.Engine.set_red.key_kept _ _ _ _ _ write rfl⟩
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .refl en

private theorem worker_step_proj (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (n idx : U32) (obj : nbe.V) (sp : U32) (v : nbe.V) (whnf : Bool) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index ((nbe.Head.Proj n idx obj, sp, v, whnf), en))
      (members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index ((nbe.Head.Proj n idx obj, sp, v, whnf), en)) := by
  apply worker_step (ArbL014.Teuc.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once own t ev c hst ((nbe.Head.Proj n idx obj, sp, v, whnf), en))
  intro calls ih q out rest run legal ready
  rw [show members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member from member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
  unfold Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member at run
  have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨ready.2, trivial, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk _ h => post.2.2.1 ctx ht hk h,
    fun k h => post.2.2.2 k h⟩

private theorem worker_step_const (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (n : U32) (ls : nbe.List) (cls : nbe.Class) (sp : U32) (v : nbe.V) (whnf : Bool) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index ((nbe.Head.Const n ls cls, sp, v, whnf), en))
      (members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index ((nbe.Head.Const n ls cls, sp, v, whnf), en)) := by
  apply worker_step (ArbL014.Teuc.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once own t ev c hst ((nbe.Head.Const n ls cls, sp, v, whnf), en))
  intro calls ih q out rest run legal ready
  rw [show members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member from member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
  unfold Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member at run

  have fixed := ready.2
  rcases out with ⟨result, final⟩
  cases cls
  case Definition | Recursor | QuotLift | QuotInd =>
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal
        (by repeat' first | exact fixed | exact trivial | constructor)
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk hh h => by
          first | exact post.2.2.1 ctx ht hk h | exact post.2.2.1 ctx ht hk h hh,
        fun k h => post.2.2.2 k h⟩
  case Constructor =>
    suffices frame : WorkerKept en final by
      exact ⟨fun t ht h => ⟨by cases result <;> first | exact trivial | exact fun _ _ => trivial, frame.1 t ht h⟩,
        fun ctx ht hk _ h => ⟨by cases result <;> first | exact trivial | exact fun _ _ => trivial,
          frame.2.1 ctx ht hk h⟩,
        fun k h => ⟨trivial, frame.2.2.trans h⟩⟩
    obtain ⟨b1, _, run⟩ := bind_lift_ok run
    by_cases yes : b1 = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
      exact WorkerKept.refl en
    replace run := (evalWith_dite_pos yes).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨len, _, run⟩ := bind_lift_ok run
    by_cases one : len = 1#u32
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg one).symm.trans run)).1
      exact WorkerKept.refl en
    replace run := (evalWith_dite_pos one).symm.trans run
    worker_decl_read fixed with (exact found)
    have kept := found
    obtain ⟨⟨en1, b2⟩, hpair, run1⟩ := bind_lift_ok run
    have hen1 : en1 = first := by
      cases hk : d.kind <;> simp only [hk] at hpair
      case Constructor =>
        obtain ⟨b3, _, hpair⟩ := bind_eq_ok hpair
        split at hpair <;> exact (Prod.mk.inj (Result.ok_injective hpair)).1.symm
      all_goals exact (Prod.mk.inj (Result.ok_injective hpair)).1.symm
    subst hen1
    dsimp only at run1
    by_cases okNat : b2 = true
    case neg =>
      replace run1 := (evalWith_dite_neg okNat).symm.trans run1
      cases Result.ok_injective (MBody.evalWith_lift_ok run1).1
      exact kept
    replace run1 := (evalWith_dite_pos okNat).symm.trans run1
    obtain ⟨⟨r, next⟩, _, call, run1⟩ := bind_call_ok run1
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
    have kept : WorkerKept en next := kept.trans
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    cases r with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run1).1
      exact kept
    | Ok opt =>
      cases opt with
      | none =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run1).1
        exact kept
      | some num =>
        obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run1).1
        cases Result.ok_injective ret
        exact kept.trans ⟨fun t ht h => (nbe.Engine.nat.phys_kept t _ _ _ mk ht h).2,
          fun ctx ht hk h => (nbe.Engine.nat.names_kept ctx _ _ _ mk ht hk h).2,
          (nbe.Engine.nat.key_kept _ _ _ _ mk rfl).2⟩
  all_goals
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun _ _ h => ⟨fun _ _ => trivial, h⟩, fun _ _ _ _ h => ⟨fun _ _ => trivial, h⟩,
        fun _ h => ⟨trivial, h⟩⟩

private theorem Worker.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index x)
      (members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index x) := by
  rcases x with ⟨⟨head, sp, v, whnf⟩, en⟩
  cases head with
  | Proj n idx obj => exact worker_step_proj own t ev c hst n idx obj sp v whnf en
  | Const n ls cls => exact worker_step_const own t ev c hst n ls cls sp v whnf en
  | Stuck _ =>
    apply worker_step (ArbL014.Teuc.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once own t ev c hst _)
    intro calls ih q out rest run legal ready
    rw [show members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member from member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
    unfold Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member at run
    rcases out with ⟨result, final⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => ⟨fun _ _ => trivial, h⟩, fun _ _ _ _ h => ⟨fun _ _ => trivial, h⟩,
      fun _ h => ⟨trivial, h⟩⟩
  | Var a b =>
    apply worker_step (ArbL014.Teuc.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once own t ev c hst _)
    intro calls ih q out rest run legal ready
    rw [show members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member from member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
    unfold Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member at run

    rcases out with ⟨result, final⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h => ⟨fun _ _ => trivial, h⟩, fun _ _ _ _ h => ⟨fun _ _ => trivial, h⟩,
      fun _ h => ⟨trivial, h⟩⟩
  | Let val0 _ =>
    apply worker_step (ArbL014.Teuc.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once own t ev c hst _)
    intro calls ih q out rest run legal ready
    rw [show members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member from member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
    unfold Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member at run
    have fixed := ready.2
    have kept := WorkerKept.refl en
    rcases out with ⟨result, final⟩
    suffices frame : WorkerKept en final by
      exact ⟨fun t ht h => ⟨by cases result <;> first | exact trivial | exact fun _ _ => trivial, frame.1 t ht h⟩,
        fun ctx ht hk _ h => ⟨by cases result <;> first | exact trivial | exact fun _ _ => trivial, frame.2.1 ctx ht hk h⟩,
        fun k h => ⟨trivial, frame.2.2.trans h⟩⟩
    obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
    obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  | Local a =>
    apply worker_step (ArbL014.Teuc.Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once own t ev c hst _)
    intro calls ih q out rest run legal ready
    rw [show members Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index = Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member from member_eq% Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.index] at run
    unfold Engine.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut6EngineResultOptionVFail.call_once.member at run

    have fixed := ready.2
    have kept := WorkerKept.refl en
    rcases out with ⟨result, final⟩
    suffices frame : WorkerKept en final by
      exact ⟨fun t ht h => ⟨by cases result <;> first | exact trivial | exact fun _ _ => trivial, frame.1 t ht h⟩,
        fun ctx ht hk _ h => ⟨by cases result <;> first | exact trivial | exact fun _ _ => trivial, frame.2.1 ctx ht hk h⟩,
        fun k h => ⟨trivial, frame.2.2.trans h⟩⟩
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨li, _, run⟩ := bind_lift_ok run
    cases h : li.value with
    | none =>
      dsimp only at run
      rw [h] at run
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact kept
    | some expr =>
      dsimp only at run
      rw [h] at run
      worker_frame_child (exact kept)
      obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
      have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
      obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective ret
      exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩

set_option hygiene false in
local macro "worker_app_buffer " input:term " with " children:num " then " writes:num : tactic => `(tactic| (
  let en := $input
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  have fixed := ready.1
  have kept := WorkerKept.refl en
  iterate $children worker_frame_child (exact ⟨fun t ht h => by intros; exact ⟨trivial, kept.1 t ht h⟩,
    fun ctx ht hk h => by intros; exact ⟨trivial, kept.2.1 ctx ht hk h⟩,
    fun k h => by intros; exact ⟨trivial, kept.2.2.trans h⟩⟩)
  iterate $writes obtain ⟨_, _, run⟩ := bind_lift_ok run
  have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, ready.2⟩
  exact ⟨fun t ht h => post.2.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => post.2.2.2 k (kept.2.2.trans h)⟩))

set_option hygiene false in
local macro "worker_buffer_slice " writes:num " reads " reads:num : tactic => `(tactic| (
  by_cases more : i > 0#usize
  · as_aux_lemma =>
    replace run := (evalWith_dite_pos more).symm.trans run
    worker_app_buffer en with 1 then $writes
  as_aux_lemma =>
    have ret := (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1
    iterate $reads obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, head, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ _ _ _ => ⟨trivial, (nbe.Engine.neutral_apply_slice.phys_kept t _ _ _ _ _ head ht h).2⟩,
      fun c ht hk h _ _ _ hh _ _ _ _ => ⟨trivial, (nbe.Engine.neutral_apply_slice.names_kept c _ _ _ _ _ head ht hk h hh).2⟩,
      fun k h _ _ _ _ => ⟨trivial, (nbe.Engine.neutral_apply_slice.key_kept k _ _ _ _ _ head h).2⟩⟩))

worker_member Engine.eval_app_loop3_loop0
    (en, env1, firstF, firstA, fp, f2, a2, hd, hp, args, f, i, tail) ih legal ready run =>
  worker_buffer_slice 2 reads 1

worker_member Engine.eval_app_loop3_loop1
    (en, env1, firstF, firstA, fp, f2, a2, hd, hp, args, f, i, tail) ih legal ready run =>
  worker_buffer_slice 2 reads 1

worker_member Engine.eval_app_loop3_loop2
    (en, env1, firstF, firstA, fp, f2, a2, hd, hp, args, f, i, tail) ih legal ready run =>
  worker_buffer_slice 1 reads 0

private theorem Worker.Engine.definition (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.definition.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.definition.index x)
      (members Engine.definition.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.definition own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, n, ls⟩
  rw [show members Engine.definition.index = Engine.definition.member from member_eq% Engine.definition.index] at run
  unfold Engine.definition.member at run
  worker_result_frame en out
  obtain ⟨hidden, _, run⟩ := bind_lift_ok run
  by_cases hide : hidden = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos hide).symm.trans run)).1
    exact .refl en
  replace run := (evalWith_dite_neg hide).symm.trans run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  cases hit
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .refl en
  worker_decl_read ready.1 with (exact found)
  have wf := evalTransferWF_of_teuc hst fixed
  dsimp only at run
  cases hk : d.kind <;> rw [hk] at run
  case Definition =>
    by_cases unsafeDecl : d.unsafe_ = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos unsafeDecl).symm.trans run)).1
      exact found
    replace run := (evalWith_dite_neg unsafeDecl).symm.trans run
    by_cases partialDecl : d.partial = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos partialDecl).symm.trans run)).1
      exact found
    replace run := (evalWith_dite_neg partialDecl).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨levels, _, run⟩ := bind_lift_ok run
    by_cases mismatch : (d.params.len != levels.len) = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos mismatch).symm.trans run)).1
      exact found
    replace run := (evalWith_dite_neg mismatch).symm.trans run
    obtain ⟨⟨r, next⟩, _, sub, run⟩ := bind_body_ok run
    have root := Ext.subst_root_src wf legal sub
    have front := found.trans (d := next)
      ⟨fun t ht h => (nbe.Engine.subst_root.phys_kept t _ _ _ _ root ht h).2,
        fun ctx ht hk h => (nbe.Engine.subst_root.names_kept ctx _ _ _ _ root ht hk h).2,
        (nbe.Engine.subst_root.key_kept _ _ _ _ _ root rfl).2⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact front
    obtain ⟨_, cut⟩ := body_prefix _ _ sub
    have legal := allReplies_suffix (cut ▸ legal)
    have ready := (WF.nbe.Engine.subst_root.teuc_wf t ev c _ _ _ _ fixed root).2
    obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready, trivial, trivial⟩
    have done := front.trans (d := last)
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    have ret := (MBody.evalWith_lift_ok run).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact done
    obtain ⟨_, write, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact done.trans ⟨fun t ht h => nbe.region.Engine.insert_unfolded.phys_kept t _ _ _ _ write ht h ⟨trivial, trivial⟩,
        fun ctx ht hk h => nbe.region.Engine.insert_unfolded.names_kept ctx _ _ _ _ write ht hk h ⟨trivial, trivial⟩,
        nbe.region.Engine.insert_unfolded.key_kept _ _ _ _ _ write rfl ⟨trivial, trivial⟩⟩
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact found

worker_member Engine.unfold (en, n, ls, sp, whnf) ih legal ready run =>
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h, fun k h => post.2.2.2 k h⟩
  rename_i val
  cases val
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h, fun k h => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := step.1
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨post.1.2, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2,
    fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩

worker_member Engine.unfold_body (en, n, ls, sp) ih legal ready run =>
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h, fun k h => post.2.2.2 k h⟩
  rename_i val
  cases val
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => post.2.1 t ht h, fun ctx ht hk h => post.2.2.1 ctx ht hk h, fun k h => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := step.1
  obtain ⟨⟨_, _⟩, _, applyRun, run⟩ := bind_call_ok run
  have tail := (ih _ _ _ _ _ applyRun).2 (allReplies_suffix (cut ▸ legal)) ⟨post.1.2, trivial, trivial⟩
  obtain ⟨mapped, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact ⟨fun t ht h => ⟨by cases mapped <;> first | exact trivial | exact fun _ _ => trivial, (tail.2.1 t ht (post.2.1 t ht h).2).2⟩,
    fun ctx ht hk h => ⟨by cases mapped <;> first | exact trivial | exact fun _ _ => trivial, (tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2).2⟩,
    fun k h => ⟨trivial, (tail.2.2.2 k (post.2.2.2 k h).2).2⟩⟩

set_option hygiene false in
local macro "worker_string_parts" : tactic => `(tactic| (
  obtain ⟨⟨r, parts⟩, _, step, run⟩ := bind_body_ok run
  have src := Ext.string_parts_src (evalTransferWF_of_teuc hst fixed) legal step
  have names := fun ctx ht hk h => nbe.Engine.string_parts.names_kept ctx _ _ src ht hk (kept.2.1 ctx ht hk h)
  have kept : WorkerKept en parts :=
    ⟨fun t ht h => (nbe.Engine.string_parts.phys_kept t _ _ src ht (kept.1 t ht h)).2,
      fun ctx ht hk h => (names ctx ht hk h).1.2, (nbe.Engine.string_parts.key_kept _ _ _ src kept.2.2).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kept
  obtain ⟨_, cut⟩ := body_prefix _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := (WF.nbe.Engine.string_parts.teuc_wf _ _ _ _ _ fixed src).2))

set_option hygiene false in
local macro "worker_string_named " bound:term : tactic => `(tactic| (
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨_, next⟩, _, step, run⟩ := bind_body_ok run
  have src := Ext.named_src (evalTransferWF_of_teuc hst fixed) legal step
  have kept : WorkerKept en next :=
    ⟨fun t ht h => (nbe.Engine.named.phys_kept t _ _ _ _ src ht (kept.1 t ht h)).2,
      fun ctx ht hk h => (nbe.Engine.named.names_kept ctx _ _ _ _ src ht hk (kept.2.1 ctx ht hk h)
        (let bounds := (names ctx ht hk h).2; $bound)).2, (nbe.Engine.named.key_kept _ _ _ _ _ src kept.2.2).2⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := (WF.nbe.Engine.named.teuc_wf _ _ _ _ _ _ _ fixed src).2))

private theorem Worker.Engine.string_constructor (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.string_constructor.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.string_constructor.index x)
      (members Engine.string_constructor.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.string_constructor own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, s⟩
  rw [show members Engine.string_constructor.index = Engine.string_constructor.member from member_eq% Engine.string_constructor.index] at run
  unfold Engine.string_constructor.member at run
  worker_result_frame en out
  obtain ⟨⟨supported, first⟩, _, step, run⟩ := bind_body_ok run
  have src := Ext.string_expansion_supported_src (evalTransferWF_of_teuc hst ready.1) legal step
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (nbe.Engine.impl.string_expansion_supported.phys_kept t _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.impl.string_expansion_supported.names_kept ctx _ _ src ht hk h).2,
      (nbe.Engine.impl.string_expansion_supported.key_kept _ _ _ src rfl).2⟩
  by_cases allowed : supported = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg allowed).symm.trans run)).1
    exact kept
  replace run := (evalWith_dite_pos allowed).symm.trans run
  obtain ⟨_, cut⟩ := body_prefix _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := (WF.nbe.Engine.impl.string_expansion_supported.teuc_wf _ _ _ _ _ ready.1 src).2
  worker_frame_child (exact kept)
  worker_string_parts
  worker_string_named bounds.2.2.2.2
  obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩

private theorem Worker.Engine.string_list (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.string_list.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.string_list.index x)
      (members Engine.string_list.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.string_list own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, s⟩
  rw [show members Engine.string_list.index = Engine.string_list.member from member_eq% Engine.string_list.index] at run
  unfold Engine.string_list.member at run
  worker_result_frame en out
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, _, run⟩ := bind_lift_ok run
  cases v <;> try exact (vis_not_ok (MBody.evalWith_lift_ok run).1).elim
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  have fixed := ready.1
  have kept := WorkerKept.refl en
  worker_string_parts
  worker_string_named bounds.1
  worker_string_named bounds.2.1
  worker_string_named bounds.2.2.1
  worker_string_named bounds.2.2.2.1
  iterate 2 worker_frame_child (exact kept)
  obtain ⟨route, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial, trivial, trivial⟩
  rcases route with ⟨_, _⟩ | ⟨_, _⟩ <;>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1 <;>
    exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩

worker_member Engine.eval_let_loop (value, en, env₁, body) ih legal ready run =>
  have fixed := ready.2.1
  have kept := WorkerKept.refl en
  worker_frame_child (exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h⟩,
    fun ctx ht hk h => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨isLet, _, run⟩ := bind_lift_ok run
  by_cases nested : isLet = true
  · replace run := (evalWith_dite_pos nested).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, read, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ read
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, extended⟩, extend, run⟩ := bind_lift_ok run
    have fixed := (WF.nbe.Engine.extend.teuc_wf _ _ _ _ _ _ _ fixed extend).2
    have added := kept.trans (d := extended)
      ⟨fun t ht h => (nbe.Engine.extend.phys_kept t _ _ _ _ extend ht h).2,
        fun ctx ht hk h => (nbe.Engine.extend.names_kept ctx _ _ _ _ extend ht hk h).2,
        (nbe.Engine.extend.key_kept _ _ _ _ _ extend rfl).2⟩
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
      ⟨trivial, fixed, trivial, trivial⟩
    exact ⟨fun t ht h => tail.2.1 t ht (added.1 t ht h),
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (added.2.1 ctx ht hk h),
      fun k h => tail.2.2.2 k (added.2.2.trans h)⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_neg nested).symm.trans run)
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
  exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩

set_option hygiene false in
local macro "worker_family_exit" : tactic => `(tactic| (
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact kept))

set_option hygiene false in
local macro "worker_family_levels" : tactic => `(tactic| (
  obtain ⟨⟨equal, first⟩, _, levelsRun, run⟩ := bind_body_ok run
  have src := Ext.levels_eq_src (evalTransferWF_of_teuc hst fixed) legal levelsRun
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (nbe.Engine.levels_eq.phys_kept t _ _ _ _ src ht (kept.1 t ht h)).2,
      fun ctx ht hk h => (nbe.Engine.levels_eq.names_kept ctx _ _ _ _ src ht hk (kept.2.1 ctx ht hk h)).2,
      (nbe.Engine.levels_eq.key_kept _ _ _ _ _ src kept.2.2).2⟩
  have fixed := (WF.nbe.Engine.levels_eq.teuc_wf _ _ _ _ _ _ _ fixed src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ levelsRun
  have legal := allReplies_suffix (cut ▸ legal)
  by_cases sameLevels : equal = true
  case neg =>
    replace run := (evalWith_dite_neg sameLevels).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_pos sameLevels).symm.trans run))

set_option hygiene false in
local macro "worker_family_finish" : tactic => `(tactic| (
  obtain ⟨res, _, loop, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ loop).2 legal ⟨trivial, fixed, trivial, trivial⟩
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
  cases res
  · cases Result.ok_injective ret
    exact kept.trans ⟨post.2.1, post.2.2.1, post.2.2.2 _ rfl⟩
  · cases Result.ok_injective ret
    exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2.1,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1, (post.2.2.2 _ rfl).2.1⟩))

private theorem Worker.Engine.constructor_of_family (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.constructor_of_family.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.constructor_of_family.index x)
      (members Engine.constructor_of_family.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.constructor_of_family own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, induct, levels, sp, params, expected⟩
  rw [show members Engine.constructor_of_family.index = Engine.constructor_of_family.member from member_eq% Engine.constructor_of_family.index] at run
  unfold Engine.constructor_of_family.member at run
  worker_result_frame en out
  have kept := WorkerKept.refl en
  have fixed := ready.1
  worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, read, run⟩ := bind_lift_ok run
  clear read
  cases v
  case Neutral h esp =>
    cases h
    case Const n ls cls =>
      by_cases wrong : (n != induct) = true
      · replace run := (evalWith_dite_pos wrong).symm.trans run
        worker_family_exit
      replace run := (evalWith_dite_neg wrong).symm.trans run
      iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨size, _, run⟩ := bind_lift_ok run
      by_cases small : size < params
      · replace run := (evalWith_dite_pos small).symm.trans run
        worker_family_exit
      replace run := (evalWith_dite_neg small).symm.trans run
      worker_family_levels
      iterate 6 obtain ⟨_, _, run⟩ := bind_lift_ok run
      worker_family_finish
    all_goals worker_family_exit
  all_goals worker_family_exit

private theorem Worker.Engine.same_family_instance (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.same_family_instance.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.same_family_instance.index x)
      (members Engine.same_family_instance.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.same_family_instance own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, actual, expected⟩
  rw [show members Engine.same_family_instance.index = Engine.same_family_instance.member from member_eq% Engine.same_family_instance.index] at run
  unfold Engine.same_family_instance.member at run
  worker_result_frame en out
  have kept := WorkerKept.refl en
  have fixed := ready.1
  iterate 2 worker_frame_child (exact kept)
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
            worker_family_exit
          replace run := (evalWith_dite_neg wrong).symm.trans run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨i, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨j, _, run⟩ := bind_lift_ok run
          by_cases mismatch : (i != j) = true
          · replace run := (evalWith_dite_pos mismatch).symm.trans run
            worker_family_exit
          replace run := (evalWith_dite_neg mismatch).symm.trans run
          worker_family_levels
          iterate 9 obtain ⟨_, _, run⟩ := bind_lift_ok run
          worker_family_finish
        | _ => worker_family_exit
      | _ => worker_family_exit
    | _ => worker_family_exit
  | _ => worker_family_exit

private theorem Worker.Engine.static_proof (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.static_proof.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.static_proof.index x)
      (members Engine.static_proof.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.static_proof own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, v⟩
  rw [show members Engine.static_proof.index = Engine.static_proof.member from member_eq% Engine.static_proof.index] at run
  unfold Engine.static_proof.member at run
  worker_result_frame en out
  have kept := WorkerKept.refl en
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    cases h
    case Var =>
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
      split at ret
      · iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        split at ret <;> cases Result.ok_injective ret <;> exact kept
      cases Result.ok_injective ret
      exact kept
    case Const =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨k, _, run⟩ := bind_lift_ok run
      by_cases over : k ≥ 64#u32
      · replace run := (evalWith_dite_pos over).symm.trans run
        worker_family_exit
      obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_neg over).symm.trans run)
      have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
      have kept : WorkerKept en first :=
        ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
          (post.2.2.2 _ rfl).2⟩
      obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok run
      cases r
      case Err =>
        cases Result.ok_injective ret
        exact kept
      iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact kept
    case Let =>
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
      split at ret
      · iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        split at ret <;> cases Result.ok_injective ret <;> exact kept
      cases Result.ok_injective ret
      exact kept
    all_goals
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
      split at ret <;> (cases Result.ok_injective ret; exact kept)
  all_goals worker_family_exit

private theorem WorkerKept.clearFailure {en first : nbe.Engine} (kept : WorkerKept en first) :
    WorkerKept en { first with failure := none } := by
  refine ⟨?_, ?_, kept.2.2⟩
  · intro t ht h
    obtain ⟨same, store, locals, packed, extra, _⟩ := kept.1 t ht h
    exact ⟨same, store, locals, packed, extra, fun _ h => nomatch h⟩
  intro ctx ht hk h
  obtain ⟨same, env, packed, extra, store, _⟩ := kept.2.1 ctx ht hk h
  exact ⟨same, env, packed, extra, store, fun _ h => nomatch h⟩

private theorem Worker.Engine.signature (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.signature.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.signature.index x)
      (members Engine.signature.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.signature own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, n⟩
  rw [show members Engine.signature.index = Engine.signature.member from member_eq% Engine.signature.index] at run
  unfold Engine.signature.member at run
  worker_result_frame en out
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached
  case some =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .refl _
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial⟩
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2
  cases r
  case' Err =>
    by_cases abort : first.aborted = true
    · replace run := (evalWith_dite_pos abort).symm.trans run
      worker_family_exit
    obtain ⟨spent, _, run⟩ := bind_lift_ok ((evalWith_dite_neg abort).symm.trans run)
    by_cases exhausted : spent = true
    · replace run := (evalWith_dite_pos exhausted).symm.trans run
      worker_family_exit
    obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_neg exhausted).symm.trans run)
    have fixed : TEUCFrame.holds t ev c { first with failure := none } := fixed
    have kept := kept.clearFailure
  all_goals
    obtain ⟨⟨_, last⟩, _, absent, run⟩ := bind_body_ok run
    have src := Ext.absent_arguments_src (evalTransferWF_of_teuc hst fixed) legal absent
    obtain ⟨⟨_, _⟩, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact ⟨fun t ht h => (nbe.Engine.absent_arguments.phys_kept t _ _ _ src ht (kept.1 t ht h)).2,
      fun ctx ht hk h => (nbe.Engine.absent_arguments.names_kept ctx _ _ _ src ht hk (kept.2.1 ctx ht hk h)).2,
      (nbe.Engine.absent_arguments.key_kept _ _ _ _ src kept.2.2).2⟩

private theorem Worker.Engine.declared_signature (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.declared_signature.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.declared_signature.index x)
      (members Engine.declared_signature.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.declared_signature own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, n⟩
  rw [show members Engine.declared_signature.index = Engine.declared_signature.member from member_eq% Engine.declared_signature.index] at run
  unfold Engine.declared_signature.member at run
  worker_result_frame en out
  worker_decl_read ready.1 with (exact found)
  have wf := evalTransferWF_of_teuc hst fixed
  obtain ⟨⟨levels, u⟩, _, params, run⟩ := bind_body_ok run
  have ps := Ext.universes_param_levels_src wf legal params
  obtain ⟨_, cut⟩ := body_prefix _ _ params
  have legal := allReplies_suffix (cut ▸ legal)
  let seeded := { first with s := { first.s with u } }
  have front : WorkerKept en seeded := by
    refine ⟨found.1, ?_, found.2.2⟩
    intro ctx ht hk h
    obtain ⟨decl, same, env, packed, extra, ⟨old, slots⟩, fail⟩ := nbe.Engine.decl.names_kept ctx _ _ _ src ht hk h
    have hu := term.Universes.param_levels.names_kept ctx _ _ _ ps ht hk old
      (by simpa [SliceIn, alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using decl.2.1)
    exact ⟨same, env, packed, extra, ⟨hu.2, slots⟩, fail⟩
  obtain ⟨⟨_, listed⟩, step, run⟩ := bind_lift_ok run
  have kept : WorkerKept en listed :=
    ⟨fun t ht h => (nbe.Engine.list.phys_kept t _ _ _ step ht (front.1 t ht h)).2,
      fun ctx ht hk h => (nbe.Engine.list.names_kept ctx _ _ _ step ht hk (front.2.1 ctx ht hk h)).2,
      (nbe.Engine.list.key_kept _ _ _ _ step front.2.2).2⟩
  have fixed : TEUCFrame.holds t ev c seeded :=
    ⟨fixed.1, fixed.2.1, fixed.2.2.1, Ext.universes_param_levels_wf wf.storeLevelsWF wf.storeLevelMapFlat ps⟩
  have fixed := (WF.nbe.Engine.list.teuc_wf t ev c seeded _ _ fixed step).2
  worker_frame_child (exact kept)
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial⟩
  exact kept.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
    fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩

set_option hygiene false in
local macro "worker_stop_if_true" : tactic => `(tactic| (
  obtain ⟨stop, _, run⟩ := bind_lift_ok run
  by_cases yes : stop = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_neg yes).symm.trans run))

private theorem Worker.Engine.proof_irrelevant (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.proof_irrelevant.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.proof_irrelevant.index x)
      (members Engine.proof_irrelevant.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.proof_irrelevant own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.proof_irrelevant.index = Engine.proof_irrelevant.member from member_eq% Engine.proof_irrelevant.index] at run
  unfold Engine.proof_irrelevant.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  iterate 2
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    worker_stop_if_true
  iterate 2
    worker_frame_child (exact kept)
    worker_stop_if_true
  iterate 2 worker_frame_child (exact kept)
  rename_i isProp _
  by_cases yes : isProp = true
  case neg =>
    replace run := (evalWith_dite_neg yes).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_pos yes).symm.trans run
  worker_frame_child (exact kept)
  obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩

set_option hygiene false in
local macro "worker_level_eq" : tactic => `(tactic| (
  obtain ⟨⟨zero, first⟩, _, eq, run⟩ := bind_body_ok run
  have src := Ext.level_eq_src (evalTransferWF_of_teuc hst fixed) legal eq
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (nbe.Engine.level_eq.phys_kept t _ _ _ _ src ht (kept.1 t ht h)).2,
      fun ctx ht hk h => (nbe.Engine.level_eq.names_kept ctx _ _ _ _ src ht hk (kept.2.1 ctx ht hk h)).2,
      (nbe.Engine.level_eq.key_kept _ _ _ _ _ src kept.2.2).2⟩
  have fixed := (WF.nbe.Engine.level_eq.teuc_wf _ _ _ _ _ _ _ fixed src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ eq
  have legal := allReplies_suffix (cut ▸ legal)))

private theorem Worker.Engine.telescope_signature (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.telescope_signature.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.telescope_signature.index x)
      (members Engine.telescope_signature.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.telescope_signature own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, ty, k⟩
  rw [show members Engine.telescope_signature.index = Engine.telescope_signature.member from member_eq% Engine.telescope_signature.index] at run
  unfold Engine.telescope_signature.member at run
  worker_result_frame en out
  have kept := WorkerKept.refl en
  have fixed := ready.1
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  by_cases full : k ≥ 64#u32
  · replace run := (evalWith_dite_pos full).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_neg full).symm.trans run
  worker_frame_child (exact kept)
  worker_level_eq
  obtain ⟨⟨marked, sig⟩, pos, mark, run⟩ := MBody.evalWith_bind_ok run
  have same : marked = first := by
    by_cases yes : zero = true
    · obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans mark)
      iterate 4 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      rfl
    obtain ⟨_, _, _, mark⟩ := bind_body_ok ((evalWith_dite_neg yes).symm.trans mark)
    obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok mark).1
    cases Result.ok_injective ret
    rfl
  subst marked
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ mark
  have legal := allReplies_suffix (cut ▸ legal)
  worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases isPi : pi = true
  case neg =>
    replace run := (evalWith_dite_neg isPi).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_pos isPi).symm.trans run
  iterate 2 worker_frame_child (exact kept)
  worker_level_eq
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨res, final⟩, _, under, run⟩ := MBody.evalWith_bind_ok run
  have back : WorkerKept en final := by
    worker_binder_tail under
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  cases res
  case Err =>
    cases Result.ok_injective ret
    exact back
  iterate 3 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact back

private theorem Worker.Engine.conv_unit (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_unit.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_unit.index x)
      (members Engine.conv_unit.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_unit own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.conv_unit.index = Engine.conv_unit.member from member_eq% Engine.conv_unit.index] at run
  unfold Engine.conv_unit.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  iterate 2
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    worker_stop_if_true
  iterate 2 worker_frame_child (exact kept)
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
        obtain ⟨_, cut⟩ := body_prefix _ _ test
        have legal := allReplies_suffix (cut ▸ legal)
        by_cases structureOK : structureTest = true
        case neg =>
          replace run := (evalWith_dite_neg structureOK).symm.trans run
          worker_family_exit
        replace run := (evalWith_dite_pos structureOK).symm.trans run
        worker_decl_read fixed with (exact kept.trans found)
        have kept := kept.trans found
        dsimp only at run
        cases kind : d.kind <;> rw [kind] at run
        case Inductive params indices ctors b b1 ix v result last =>
          iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨size, _, run⟩ := bind_lift_ok run
          by_cases wrong : (size != params) = true
          · replace run := (evalWith_dite_pos wrong).symm.trans run
            worker_family_exit
          replace run := (evalWith_dite_neg wrong).symm.trans run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          worker_decl_read fixed with (exact kept.trans found)
          have kept := kept.trans found
          obtain ⟨empty, _, run⟩ := bind_lift_ok run
          by_cases unit : empty = true
          case neg =>
            replace run := (evalWith_dite_neg unit).symm.trans run
            worker_family_exit
          replace run := (evalWith_dite_pos unit).symm.trans run
          worker_frame_child (exact kept)
          have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial⟩
          exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2,
            fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
        all_goals worker_family_exit
      all_goals worker_family_exit
    all_goals worker_family_exit
  all_goals worker_family_exit

private theorem Worker.Engine.conv_structure_eta (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_structure_eta.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_structure_eta.index x)
      (members Engine.conv_structure_eta.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_structure_eta own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.conv_structure_eta.index = Engine.conv_structure_eta.member from member_eq% Engine.conv_structure_eta.index] at run
  unfold Engine.conv_structure_eta.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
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
        worker_decl_read fixed with (exact found)
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact found
      replace run := (evalWith_dite_neg opq).symm.trans run
      obtain ⟨notCtor, _, run⟩ := bind_lift_ok run
      by_cases nc : notCtor = true
      · replace run := (evalWith_dite_pos nc).symm.trans run
        worker_family_exit
      replace run := (evalWith_dite_neg nc).symm.trans run
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      worker_stop_if_true
      worker_decl_read fixed with (exact found)
      have kept := found
      dsimp only at run
      cases kind : d.kind <;> rw [kind] at run
      case Constructor induct params fields =>
        obtain ⟨arity, _, run⟩ := bind_lift_ok run
        iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨applied, _, run⟩ := bind_lift_ok run
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨structureTest, _, test, run⟩ := bind_body_ok run
        obtain ⟨_, cut⟩ := body_prefix _ _ test
        have legal := allReplies_suffix (cut ▸ legal)
        by_cases structureOK : structureTest = true
        case neg =>
          replace run := (evalWith_dite_neg structureOK).symm.trans run
          worker_family_exit
        replace run := (evalWith_dite_pos structureOK).symm.trans run
        by_cases over : applied > arity
        · replace run := (evalWith_dite_pos over).symm.trans run
          worker_family_exit
        replace run := (evalWith_dite_neg over).symm.trans run
        iterate 3 worker_frame_child (exact kept)
        rename_i equal _
        by_cases yes : equal = true
        case neg =>
          replace run := (evalWith_dite_neg yes).symm.trans run
          worker_family_exit
        replace run := (evalWith_dite_pos yes).symm.trans run
        obtain ⟨⟨res, c2, back⟩, _, call, run⟩ := bind_call_ok run
        have post := (ih _ _ _ _ _ call).2 legal (by
          repeat' first | exact fixed | exact trivial | constructor)
        have parent := fun ctx ht hk h => by
          have names := (nbe.Engine.decl.names_kept ctx _ _ _ src ht hk h).1.2.2
          rw [kind] at names
          exact names
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        refine ⟨fun t ht h => ?_, fun ctx ht hk h => ?_, ?_⟩
        · have p := post.2.1 t ht (kept.1 t ht h)
          exact p.2.2 c2 p.2.1
        · have p := post.2.2.1 ctx ht hk ⟨kept.2.1 ctx ht hk h, parent ctx ht hk h⟩
          exact (p.2.2 c2 p.2.1).1
        · have p := post.2.2.2 _ kept.2.2
          exact p.2.2 c2 p.2.1
      all_goals worker_family_exit
    all_goals worker_family_exit
  all_goals worker_family_exit

local macro "worker_argument_exit " kept:ident : tactic =>
  `(tactic| exact ⟨fun t ht h _ _ _ => ⟨trivial, ($kept).1 t ht h⟩,
      fun ctx ht hk h => ⟨trivial, ($kept).2.1 ctx ht hk h⟩, fun k h => ⟨trivial, ($kept).2.2.trans h⟩⟩)

worker_member Engine.check_argument (en, e, env₁, a, dom, fnTy, remaining) ih legal ready run =>
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.1, trivial, trivial, trivial⟩
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨⟨live, verdict⟩, _, compareRun, tail⟩ := MBody.evalWith_bind_ok run
  cases r
  case Err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok compareRun).1)
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    worker_argument_exit kept
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, next⟩, _, call, compareRun⟩ := bind_call_ok compareRun
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok compareRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨post.1.2, trivial, trivial⟩
  have kept : WorkerKept en next := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case' Ok =>
    rename_i same _
    cases same
  all_goals try
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    worker_argument_exit kept
  obtain ⟨_, cut⟩ := step.1
  obtain ⟨⟨r, last⟩, _, retry, tail⟩ := bind_call_ok tail
  have post := (ih _ _ _ _ _ retry).2 (allReplies_suffix (cut ▸ legal)) ⟨post.1.2, trivial, trivial, trivial⟩
  have kept : WorkerKept en last := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok tail
  cases r
  case Err =>
    cases Result.ok_injective finish
    worker_argument_exit kept
  obtain ⟨⟨_, _⟩, diag, finish⟩ := bind_eq_ok finish
  cases Result.ok_injective finish
  exact ⟨fun t ht h _ he ha => ⟨trivial,
      (nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ diag ht (kept.1 t ht h) ⟨he, ha⟩).2⟩,
    fun ctx ht hk h => ⟨trivial,
      (nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ diag ht hk (kept.2.1 ctx ht hk h) trivial).2⟩,
    fun k h => ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.key_kept k _ _ _ diag (kept.2.2.trans h)).2⟩⟩

set_option hygiene false in
local macro "worker_spine_seed" : tactic => `(tactic| (
  have post : route.elim (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1)
      (fun p => WorkerKept en p.2) := by
    cases node
    case Neutral =>
      rename_i head _
      cases head
      case Const =>
        obtain ⟨⟨r, first⟩, _, call, step⟩ := bind_call_ok step
        have child := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
        have kept : WorkerKept en first :=
          ⟨fun t ht h => (child.2.1 t ht h).2, fun ctx ht hk h => (child.2.2.1 ctx ht hk h).2,
            (child.2.2.2 _ rfl).2⟩
        obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
        cases r
        case Err =>
          cases Result.ok_injective ret
          exact kept
        obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        exact ⟨kept, child.1.2⟩
      all_goals
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        exact ⟨kept, fixed⟩
    all_goals
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      exact ⟨kept, fixed⟩
  cases route
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact post
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ step
  obtain ⟨kept, fixed⟩ := post
  obtain ⟨res, _, loop, run⟩ := bind_call_ok run))

set_option hygiene false in
local macro "worker_spine_start" : tactic => `(tactic| (
  have fixed := ready.1
  have kept := WorkerKept.refl en
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨right, _, run⟩ := bind_lift_ok run
  by_cases same : left.2 = right.2
  · replace run := (evalWith_dite_pos same).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_neg same).symm.trans run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len', _, run⟩ := bind_lift_ok run
  by_cases mismatch : (len != len') = true
  · replace run := (evalWith_dite_pos mismatch).symm.trans run
    worker_family_exit
  replace run := (evalWith_dite_neg mismatch).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  worker_spine_seed))

set_option hygiene false in
local macro "worker_spine_frames" : tactic => `(tactic| (
  have phys := fun t ht h =>
    let h1 := kept.1 t ht h
    tail.2.1 t ht h1 h1.2.2.2.1 h1.2.2.2.2.1
  have names := fun ctx ht hk h =>
    let h1 := kept.2.1 ctx ht hk h
    tail.2.2.1 ctx ht hk h1 h.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.1
  have key := tail.2.2.2 _ kept.2.2 rfl rfl (congrArg Prod.fst kept.2.2)
    (congrArg (fun x => x.2.2.1) kept.2.2)))

private theorem Worker.Engine.conv_spines (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_spines.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_spines.index x)
      (members Engine.conv_spines.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_spines own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.conv_spines.index = Engine.conv_spines.member from member_eq% Engine.conv_spines.index] at run
  unfold Engine.conv_spines.member at run
  worker_result_frame en out
  worker_spine_start
  have tail := (ih _ _ _ _ _ loop).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, fixed, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ready.1.2.1, ready.1.2.2.1, trivial, trivial, trivial, fixed.2.1, fixed.2.2.1⟩
  worker_spine_frames
  cases res
  case inl =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨phys, names, key⟩
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact ⟨fun t ht h => (phys t ht h).2.1, fun ctx ht hk h => (names ctx ht hk h).2.1, key.2.1⟩

private theorem Worker.Engine.probe_spines (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.probe_spines.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.probe_spines.index x)
      (members Engine.probe_spines.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.probe_spines own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y⟩
  rw [show members Engine.probe_spines.index = Engine.probe_spines.member from member_eq% Engine.probe_spines.index] at run
  unfold Engine.probe_spines.member at run
  worker_result_frame en out
  by_cases probing : core.option.Option.is_some en.probe = true
  · replace run := (evalWith_dite_pos probing).symm.trans run
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready
    exact ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  replace run := (evalWith_dite_neg probing).symm.trans run
  worker_spine_start
  have tail := (ih _ _ _ _ _ loop).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, fixed, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, ready.1.2.1, ready.1.2.2.1, trivial, trivial, trivial, fixed.2.1, fixed.2.2.1⟩
  worker_spine_frames
  cases res
  case inl =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => (phys t ht h).2, fun ctx ht hk h => (names ctx ht hk h).2, key.2⟩
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  refine ⟨?_, ?_, key⟩
  · intro t ht h
    obtain ⟨_, same, packed, extra, _, _, _, store, _, locals, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, fail, _⟩ := phys t ht h
    exact ⟨same, store, locals, packed, extra, fail⟩
  intro ctx ht hk h
  obtain ⟨_, same, packed, extra, _, env, _, store, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, fail, _⟩ := names ctx ht hk h
  exact ⟨same, env, packed, extra, store, fail⟩

private theorem worker_probe_next {own : Option InputId} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} (input : In Engine.probe_spines_loop.index)
    {q rest : Cursor pureSignature} {out : Out Engine.probe_spines_loop.index}
    {next : nbe.Engine} {iter : core.ops.range.Range Usize} {bit : Bool}
    (kept : WorkerKept input.2.1 next) (fixed : TEUCFrame.holds t e c next)
    (ready : L014InTEUC t e c Engine.probe_spines_loop.index input)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (step : workerSpec own t e c Engine.probe_spines_loop.index
      (let (_, _, x, y, sx, sy, ax, lenx, ay, leny, ignorable, _, args) := input
       (iter, next, x, y, sx, sy, ax, lenx, ay, leny, ignorable, bit, args)) q out rest) :
    workerPhys Engine.probe_spines_loop.index input out ∧
    workerNames Engine.probe_spines_loop.index input out ∧
    workerKey Engine.probe_spines_loop.index input out := by
  rcases input with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have tail := step.2 legal ⟨trivial, fixed, ready.2.2⟩
  exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
    fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩

private theorem worker_probe_stop (x : In Engine.probe_spines_loop.index)
    (first : nbe.Engine) (r : core.result.Result Bool nbe.Fail)
    (iter : core.ops.range.Range Usize) (kept : WorkerKept x.2.1 first) :
    let out : Out Engine.probe_spines_loop.index := .inr
      (r, first.t, first.packed, first.extra, first.decl_meta, first.env, first.context, first.s,
        first.params, first.locals, first.local_binders, first.local_infer, first.local_eval,
        first.local_values, first.scope, first.unsafe_, first.known, first.config, first.string_expansion_supported,
        first.eager, first.native, first.wanted, first.d, first.depth, first.depth_limit, first.budget,
        first.admission, first.in_whnf, first.first_trial_env, first.trial_evals, first.region_at,
        first.region, first.dropped_whnf_fps, first.region_subst_keys, first.closures, false, first.failure,
        iter, fun r => r)
    workerPhys Engine.probe_spines_loop.index x out ∧ workerNames Engine.probe_spines_loop.index x out ∧
      workerKey Engine.probe_spines_loop.index x out := by
  dsimp only
  exact ⟨fun t ht h _ _ => by
      obtain ⟨same, store, locals, packed, extra, fail⟩ := kept.1 t ht h
      exact ⟨by cases r <;> exact trivial, same, packed, extra, trivial, trivial, trivial, store,
        trivial, locals, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, fun _ _ => trivial, trivial, trivial, fun _ _ => trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial,
        fun _ _ => trivial, trivial, trivial, trivial, trivial, fail, trivial,
        trivial⟩,
    fun ctx ht hk h _ _ _ _ => by
      obtain ⟨same, env, packed, extra, store, fail⟩ := kept.2.1 ctx ht hk h
      exact ⟨by cases r <;> exact trivial, same, packed, extra, trivial, env, trivial, store,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, fun _ _ => trivial, trivial, trivial, fun _ _ => trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial,
        fun _ _ => trivial, trivial, trivial, trivial, trivial, fail, trivial,
        trivial⟩,
    fun _ h _ _ _ _ => kept.2.2.trans h⟩

private theorem worker_probe_dispatch {α β γ : Type} {P : Prop}
    {b : Bool} {r : core.result.Result Bool nbe.Fail}
    {p1 : Bool → α} {p2 : Bool → β} {p3 : Bool → γ} {path : Sum α (Sum β γ)}
    (finish : (do
      let (b2, b3) ← core.mem.take Bool.Insts.CoreDefaultDefault b
      if b2 = true then Result.ok (Sum.inl (p1 b3))
      else match r with
        | .Ok val => if val = true then Result.ok (Sum.inr (Sum.inl (p2 b3)))
                     else Result.ok (Sum.inr (Sum.inr (p3 b3)))
        | .Err _ => Result.ok (Sum.inr (Sum.inr (p3 b3)))) = Result.ok path)
    (habort : path = Sum.inl (p1 false) → P)
    (hok : path = Sum.inr (Sum.inl (p2 false)) → P)
    (hstop : path = Sum.inr (Sum.inr (p3 false)) → P) : P := by
  obtain ⟨⟨b2, b3⟩, take_eq, finish⟩ := bind_eq_ok finish
  simp only [core.mem.take, core.default.DefaultBool.default, bind_ok] at take_eq
  cases Result.ok_injective take_eq
  cases b
  case true => exact habort (Result.ok_injective finish).symm
  case false =>
    cases r with
    | Ok val =>
      cases val with
      | true => exact hok (Result.ok_injective finish).symm
      | false => exact hstop (Result.ok_injective finish).symm
    | Err _ => exact hstop (Result.ok_injective finish).symm

private theorem Worker.Engine.probe_spines_loop (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.probe_spines_loop.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.probe_spines_loop.index x)
      (members Engine.probe_spines_loop.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.probe_spines_loop own t ev c hst x)
  intro calls ih q out rest run legal ready
  have recur := ih Engine.probe_spines_loop.index
  rw [show members Engine.probe_spines_loop.index = Engine.probe_spines_loop.member from member_eq% Engine.probe_spines_loop.index] at run
  unfold Engine.probe_spines_loop.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun _ _ h _ _ => ⟨trivial, h⟩, fun _ _ _ h _ _ _ _ => ⟨trivial, h⟩,
      fun _ h _ _ _ _ => ⟨trivial, h⟩⟩
  obtain ⟨route, skip, run⟩ := bind_lift_ok run
  obtain ⟨path, mid, step, run⟩ := MBody.evalWith_bind_ok run
  cases route
  case inr =>
    split at skip
    case isFalse => cases Result.ok_injective skip
    iterate 2 obtain ⟨_, _, skip⟩ := bind_eq_ok skip
    split at skip <;> cases Result.ok_injective skip
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
    cases Result.ok_injective ret
    exact ((recur _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready).2
  iterate 4 obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨same, _, step⟩ := bind_lift_ok step
  by_cases equal : same = true
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos equal).symm.trans step)
    cases Result.ok_injective ret
    exact ((recur _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ready).2
  obtain ⟨⟨r, first⟩, _, call, step⟩ := bind_call_ok ((evalWith_dite_neg equal).symm.trans step)
  obtain ⟨finish, rfl⟩ := MBody.evalWith_lift_ok step
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨ready.2.1, trivial, trivial⟩
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have kept : WorkerKept x.2.1 first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  clear step call child cut equal skip
  refine worker_probe_dispatch finish (fun h => ?_) (fun h => ?_) (fun h => ?_)
  · cases h
    have kept := kept.clearFailure
    exact worker_probe_next (next := { first with probe := none, aborted := false, failure := none })
      x kept post.1.2 ready legal (recur _ _ _ _ (MBody.evalWith_call_ok run))
  · cases h
    exact worker_probe_next (next := { first with probe := none, aborted := false })
      x kept post.1.2 ready legal (recur _ _ _ _ (MBody.evalWith_call_ok run))
  · cases h
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact worker_probe_stop x first _ _ kept

set_option hygiene false in
local macro "worker_cold_continue" : tactic => `(tactic| (
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact ⟨kept, fixed⟩))

set_option hygiene false in
local macro "worker_cold_map" : tactic => `(tactic| (
  obtain ⟨⟨_, last⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
  have kept : WorkerKept en last := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact kept))

set_option hygiene false in
local macro "worker_cold_eta" : tactic => `(tactic| (
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨fixed, trivial, trivial⟩
  have kept : WorkerKept en last := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kept
  rename_i matched
  by_cases yes : matched = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans run)).1
    exact kept
  replace run := (evalWith_dite_neg yes).symm.trans run
  have fixed := post.1.2
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  worker_cold_map))

set_option hygiene false in
local macro "worker_cold_nat" : tactic => `(tactic| (
  obtain ⟨⟨r, last⟩, _, mk, run⟩ := bind_body_ok run
  have src := Ext.nat_constructor_src (evalTransferWF_of_teuc hst fixed) legal mk
  have kept : WorkerKept en last := kept.trans
    ⟨fun t ht h => (nbe.Engine.nat_constructor.phys_kept t _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.nat_constructor.names_kept ctx _ _ _ src ht hk h).2,
      (nbe.Engine.nat_constructor.key_kept _ _ _ _ src rfl).2⟩
  cases r <;> worker_family_exit))

set_option hygiene false in
local macro "worker_cold_string" : tactic => `(tactic| (
  worker_frame_child (exact kept)
  rename_i expanded _
  cases expanded
  case none => worker_cold_continue
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
  have kept : WorkerKept en last := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r <;> worker_family_exit))

private noncomputable def workerColdRoute := worker_branch_body cold

private theorem worker_cold_route (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_cold.index)
    (a : core.result.Result (Option Bool) nbe.Fail × nbe.Engine) (left right : nbe.Val) :
    MBodySpec (workerSpec own t ev c)
      (fun q route _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c a.2 →
        WorkerKept x.1 a.2 →
        route.elim (fun p => WorkerKept x.1 p ∧ TEUCFrame.holds t ev c p)
          (fun p => WorkerKept x.1 p.2))
      (workerColdRoute x a left right) := by
  intro calls ih q route pos run legal fixed kept
  unfold workerColdRoute at run
  let en := x.1
  cases left
  case Neutral =>
    cases right
    case Lam => worker_cold_eta
    case Nat => worker_cold_nat
    case Str => worker_cold_string
    all_goals worker_cold_continue
  case Lam =>
    cases right
    case Neutral => worker_cold_eta
    case Lam => worker_cold_map
    all_goals worker_cold_continue
  case Nat =>
    cases right
    case Neutral => worker_cold_nat
    all_goals worker_cold_continue
  case Str =>
    cases right
    case Neutral => worker_cold_string
    all_goals worker_cold_continue
  all_goals worker_cold_continue

set_option hygiene false in
local macro "worker_cold_cpo" : tactic => `(tactic| (
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b_cpo, _, run⟩ := bind_lift_ok run
  obtain ⟨s_cpo, _, cpoBranch, run⟩ := MBody.evalWith_bind_ok run
  have hCpo : s_cpo.elim (fun p => WorkerKept en p ∧ TEUCFrame.holds t ev c p)
      (fun p => WorkerKept en p.2) := by
    clear run
    by_cases hbc : b_cpo = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hbc).symm.trans cpoBranch)).1
      exact ⟨kept, fixed⟩
    replace cpoBranch := (evalWith_dite_pos hbc).symm.trans cpoBranch
    obtain ⟨⟨r_cpo, e_cpo⟩, _, cpoCall, cpoBranch⟩ := bind_body_ok cpoBranch
    have cpoSrc := Ext.check_proj_opaque_src (evalTransferWF_of_teuc hst fixed) legal cpoCall
    have kept' : WorkerKept en e_cpo := kept.trans
      ⟨fun t ht h => (nbe.Engine.check_proj_opaque.phys_kept t _ _ _ cpoSrc ht h).2,
        fun ctx ht hk h => (nbe.Engine.check_proj_opaque.names_kept ctx _ _ _ cpoSrc ht hk h).2,
        (nbe.Engine.check_proj_opaque.key_kept _ _ _ _ cpoSrc rfl).2⟩
    have fixed' := (WF.nbe.Engine.check_proj_opaque.teuc_wf t ev c _ _ _ fixed cpoSrc).2
    cases r_cpo <;> cases Result.ok_injective (MBody.evalWith_lift_ok cpoBranch).1
    · exact ⟨kept', fixed'⟩
    · exact kept'
  rcases s_cpo with next_cpo | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact hCpo
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ cpoBranch
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨kept, fixed⟩ := hCpo))

private noncomputable def workerColdStuck := worker_branch_body coldStuck

private theorem worker_cold_stuck (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.conv_cold.index) (next : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q route _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c next →
        WorkerKept x.1 next →
        route.elim (fun p => WorkerKept x.1 p ∧ TEUCFrame.holds t ev c p)
          (fun p => WorkerKept x.1 p.2))
      (workerColdStuck x next) := by
  intro calls ih q route pos b2 legal fixed kept
  unfold workerColdStuck at b2
  let en := x.1
  by_cases hu : x.2.2.2 = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hu).symm.trans b2)).1
    exact ⟨kept, fixed⟩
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
            cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hlen).symm.trans run)).1
            exact ⟨kept, fixed⟩
          replace run := (evalWith_dite_pos hlen).symm.trans run
          obtain ⟨⟨rEq, nextEq⟩, _, eqCall, run⟩ := bind_call_ok run
          have eqStep := ih _ _ _ _ _ eqCall
          have eqPost := eqStep.2 legal ⟨fixed, trivial, trivial⟩
          have kept : WorkerKept en nextEq := kept.trans
            ⟨fun t ht h => (eqPost.2.1 t ht h).2, fun ctx ht hk h => (eqPost.2.2.1 ctx ht hk h).2,
              (eqPost.2.2.2 _ rfl).2⟩
          cases rEq with
          | Err _ =>
            cases Result.ok_injective (MBody.evalWith_lift_ok run).1
            exact kept
          | Ok bEq =>
            obtain ⟨_, eqCut⟩ := eqStep.1
            have legal := allReplies_suffix (eqCut ▸ legal)
            have fixed := eqPost.1.2
            by_cases hEq : bEq = true
            case neg =>
              cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hEq).symm.trans run)).1
              exact ⟨kept, fixed⟩
            replace run := (evalWith_dite_pos hEq).symm.trans run
            obtain ⟨⟨rSp, nextSp⟩, _, spCall, run⟩ := bind_call_ok run
            have spStep := ih _ _ _ _ _ spCall
            have spPost := spStep.2 legal ⟨fixed, trivial, trivial⟩
            have kept : WorkerKept en nextSp := kept.trans
              ⟨fun t ht h => (spPost.2.1 t ht h).2, fun ctx ht hk h => (spPost.2.2.1 ctx ht hk h).2,
                (spPost.2.2.2 _ rfl).2⟩
            cases rSp with
            | Err _ =>
              cases Result.ok_injective (MBody.evalWith_lift_ok run).1
              exact kept
            | Ok bSp =>
              have fixed := spPost.1.2
              obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
              cases bSp with
              | true => cases Result.ok_injective ret; exact kept
              | false => cases Result.ok_injective ret; exact ⟨kept, fixed⟩
        | _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨kept, fixed⟩
      | _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨kept, fixed⟩
    | _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨kept, fixed⟩
  | _ => cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact ⟨kept, fixed⟩

private noncomputable def workerColdInfer := worker_branch_body coldInfer

private theorem worker_cold_infer (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.conv_cold.index) (next : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q route _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c next →
        WorkerKept x.1 next →
        route.elim (fun p => WorkerKept x.1 p ∧ TEUCFrame.holds t ev c p)
          (fun p => WorkerKept x.1 p.2))
      (workerColdInfer x next) := by
  intro calls ih q route pos b3 legal fixed kept
  unfold workerColdInfer at b3
  let en := x.1
  by_cases hu : x.2.2.2 = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos hu).symm.trans b3)).1
    exact ⟨kept, fixed⟩
  have run := (evalWith_dite_neg hu).symm.trans b3
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨bSt, _, run⟩ := bind_lift_ok run
  by_cases hSt : bSt = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hSt).symm.trans run)).1
    exact ⟨kept, fixed⟩
  replace run := (evalWith_dite_pos hSt).symm.trans run
  worker_frame_child (exact kept)
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact ⟨kept, fixed⟩

private theorem Worker.Engine.conv_cold (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_cold.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_cold.index x)
      (members Engine.conv_cold.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_cold own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, x, y, unfolded⟩
  rw [show members Engine.conv_cold.index = Engine.conv_cold.member from member_eq% Engine.conv_cold.index] at run
  unfold Engine.conv_cold.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  worker_cold_cpo
  worker_cold_cpo
  obtain ⟨s2, _, b2, run⟩ := MBody.evalWith_bind_ok run
  have hS2 := worker_cold_stuck own t ev c (en, x, y, unfolded) next_cpo calls ih _ s2 _ b2 legal fixed kept
  rcases s2 with next2 | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact hS2
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ b2
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨kept, fixed⟩ := hS2
  obtain ⟨s3, _, b3, run⟩ := MBody.evalWith_bind_ok run
  have hS3 := worker_cold_infer own t ev c (en, x, y, unfolded) next2 calls ih _ s3 _ b3 legal fixed kept
  rcases s3 with next3 | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact hS3
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ b3
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨kept, fixed⟩ := hS3
  worker_frame_child (exact kept)
  rename_i decision _
  cases decision
  case some => worker_family_exit
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, read, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨right, read', run⟩ := bind_lift_ok run
  clear read read'
  obtain ⟨route, pos, branch, finish⟩ := MBody.evalWith_bind_ok run
  have post := worker_cold_route own t ev c hst (en, x, y, unfolded) (.Ok none, next) left right
    calls ih _ route pos branch legal fixed kept
  cases route
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact post
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ branch
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨kept, fixed⟩ := post
  have run := finish
  iterate 2
    worker_frame_child (exact kept)
    rename_i equal _
    by_cases yes : equal = true
    · replace run := (evalWith_dite_pos yes).symm.trans run
      worker_family_exit
    replace run := (evalWith_dite_neg yes).symm.trans run
  worker_cold_map

private theorem Worker.Engine.eval_lam_args_loop0 (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.eval_lam_args_loop0.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_lam_args_loop0.index x)
      (members Engine.eval_lam_args_loop0.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_lam_args_loop0 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨args, en, env₁, i, lenv, first, body, pushed, n, v, ev₁, c₁⟩
  rw [show members Engine.eval_lam_args_loop0.index = Engine.eval_lam_args_loop0.member from member_eq% Engine.eval_lam_args_loop0.index] at run
  unfold Engine.eval_lam_args_loop0.member at run
  obtain ⟨route, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  have stop (same : route = .inl ()) (legal : AllReplies (LegalReply pureClosures own) mid) :
      workerPhys Engine.eval_lam_args_loop0.index (args, en, env₁, i, lenv, first, body, pushed, n, v, ev₁, c₁) out ∧
      workerNames Engine.eval_lam_args_loop0.index (args, en, env₁, i, lenv, first, body, pushed, n, v, ev₁, c₁) out ∧
      workerKey Engine.eval_lam_args_loop0.index (args, en, env₁, i, lenv, first, body, pushed, n, v, ev₁, c₁) out := by
    subst route
    obtain ⟨_, _, finish⟩ := bind_lift_ok finish
    obtain ⟨⟨r, _⟩, _, call, finish⟩ := bind_call_ok finish
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.2.1, trivial, trivial, trivial⟩
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    cases r <;> cases Result.ok_injective ret
    all_goals
      exact ⟨fun t ht h => ⟨by first | exact trivial | exact ⟨trivial, trivial⟩, (post.2.1 t ht h).2⟩,
        fun ctx ht hk h _ => ⟨by first | exact trivial | exact ⟨trivial, trivial⟩, (post.2.2.1 ctx ht hk h).2⟩,
        fun k h _ _ => ⟨trivial, (post.2.2.2 k h).2⟩⟩
  by_cases more : i > 0#usize
  case neg =>
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans step)
    exact stop (Result.ok_injective ret).symm legal
  obtain ⟨vw, hvw, step⟩ := bind_lift_ok ((evalWith_dite_pos more).symm.trans step)
  obtain ⟨_, _, packed, step⟩ := bind_body_ok step
  obtain ⟨_, cut⟩ := body_prefix _ _ packed
  have legal0 := legal
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨done, _, step⟩ := bind_lift_ok step
  by_cases doneHere : done = true
  · obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos doneHere).symm.trans step)
    exact stop (Result.ok_injective ret).symm legal
  replace step := (evalWith_dite_neg doneHere).symm.trans step
  iterate 3 obtain ⟨_, _, step⟩ := bind_lift_ok step
  obtain ⟨⟨r, next⟩, _, call, step⟩ := bind_call_ok step
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨ready.2.1, trivial, trivial⟩
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok step
  cases r
  case Err =>
    cases Result.ok_injective ret
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact ⟨fun t ht h => post.2.1 t ht h,
      fun ctx ht hk h _ => post.2.2.1 ctx ht hk h, fun k h _ _ => post.2.2.2 k h⟩
  obtain ⟨_, cut⟩ := child.1
  obtain ⟨⟨last, inner, count⟩, roll, ret⟩ := bind_eq_ok ret
  iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  have recur := (ih _ _ _ _ _ (MBody.evalWith_call_ok finish)).2 (allReplies_suffix (cut ▸ legal))
  have envOK := ready.2.2.2.2.2.2.2.2.2.2.1
  have ctxOK := ready.2.2.2.2.2.2.2.2.2.2.2
  split at roll
  rotate_left
  · cases Result.ok_injective roll
    have tail := recur ⟨trivial, post.1.2, ready.2.2⟩
    exact ⟨fun t ht h => tail.2.1 t ht (post.2.1 t ht h).2,
      fun ctx ht hk h => tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2,
      fun k h => tail.2.2.2 k (post.2.2.2 k h).2⟩
  obtain ⟨_, _, roll⟩ := bind_eq_ok roll
  obtain ⟨⟨_, _⟩, scan, roll⟩ := bind_eq_ok roll
  cases Result.ok_injective roll
  have fixed := (WF.nbe.Engine.eval_lam_args_loop0_loop0.teuc_wf t ev c
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post.1.2 envOK ctxOK
    ready.2.1.2.1 ready.2.1.2.2.1 scan).1
  have tail := recur ⟨trivial, fixed, ready.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht h
    have hv := nbe.Engine.view.phys_kept t en vw hvw ht h
    have hsrc := Leap.Host.Transfer.nbe.View.impl.packed_src
      (hv.1 ▸ ht.store.terms.store.packed) legal0 packed
    exact tail.2.1 t ht (nbe.Engine.eval_lam_args_loop0_loop0.phys_kept t
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scan ht
      (post.2.1 t ht h).2 (view_packed_fact t hsrc hv ht).2 h.2.2.2.1 h.2.2.2.2.1).1
  · intro ctx ht hk h he
    have hv := nbe.Engine.view.names_kept ctx en vw hvw ht hk h
    have hsrc := Leap.Host.Transfer.nbe.View.impl.packed_src
      (hv.1 ▸ ht.store.terms.store.packed) legal0 packed
    exact tail.2.2.1 ctx ht hk (nbe.Engine.eval_lam_args_loop0_loop0.names_kept ctx
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scan ht hk
      (post.2.2.1 ctx ht hk h).2 (view_names_packed_fact ctx hsrc hv ht) he h.2.2.1 h.2.2.2.1 h.2.1).1 he
  intro k h he hc
  exact tail.2.2.2 k (nbe.Engine.eval_lam_args_loop0_loop0.key_kept k
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scan
    (post.2.2.2 k h).2 he hc (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)).1 he hc

private theorem Worker.Engine.eval_compound (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.eval_compound.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_compound.index x)
      (members Engine.eval_compound.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_compound own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, env₁, p⟩
  rw [show members Engine.eval_compound.index = Engine.eval_compound.member from
    member_eq% Engine.eval_compound.index] at run
  unfold Engine.eval_compound.member at run
  obtain ⟨pk, kind, run⟩ := bind_lift_ok run
  cases pk <;> dsimp only at run
  case Bound | Free | «Sort» | Const | Nat | Str =>
    obtain ⟨finish, _⟩ := MBody.evalWith_lift_ok run
    change Result.fail Error.panic = Result.ok out at finish
    simp at finish
  case Lam | Pi =>
    have finish := (MBody.evalWith_lift_ok run).1
    obtain ⟨⟨dom, body⟩, binary, finish⟩ := bind_eq_ok finish
    obtain ⟨⟨_, _⟩, push, finish⟩ := bind_eq_ok finish
    cases Result.ok_injective finish
    have bounds := worker_binder_bounds kind rfl binary
    exact ⟨fun t ht h hp => nbe.Engine.push.phys_kept t _ _ _ push ht h (bounds t hp),
      fun ctx ht hk h _ => nbe.Engine.push.names_kept ctx _ _ _ push ht hk h trivial,
      fun k h => nbe.Engine.push.key_kept k _ _ _ push h⟩
  case' App => obtain ⟨⟨_, _⟩, _, run⟩ := bind_lift_ok run
  case' Let =>
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, read, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ read
    have legal := allReplies_suffix (cut ▸ legal)
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  case App | Let =>
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨ready.1, trivial, trivial, trivial⟩
    exact ⟨fun t ht h _ => post.2.1 t ht h, fun ctx ht hk h _ => post.2.2.1 ctx ht hk h,
      fun k h => post.2.2.2 k h⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  have kind := packed_kind_fact t kind
  worker_projection_name ready.1
  have fixed := ready.1
  have kept := WorkerKept.refl en
  worker_frame_child (exact ⟨fun t ht h _ => ⟨trivial, kept.1 t ht h⟩,
    fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩, fun k h => ⟨trivial, kept.2.2.trans h⟩⟩)
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
  exact ⟨fun t ht h _ => tail.2.1 t ht (kept.1 t ht h),
    fun ctx ht hk h hp => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h) (bound ctx ht hk h hp),
    fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩

private theorem worker_value_type_expected {en next : nbe.Engine} {v : nbe.V} {err : nbe.Fail}
    (failRun : nbe.Engine.value_type_expected en v = .ok (err, next)) : WorkerKept en next :=
  ⟨fun t ht h => (nbe.Engine.value_type_expected.phys_kept t _ _ _ failRun ht h).2,
    fun ctx ht hk h => (nbe.Engine.value_type_expected.names_kept ctx _ _ _ failRun ht hk h).2,
    (nbe.Engine.value_type_expected.key_kept _ _ _ _ failRun rfl).2⟩

private theorem Worker.Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once (own : Option InputId)
    (t : term.Terms) (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev)
    (x : In Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x)
      (members Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨v, en⟩
  rw [show members Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index = Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member from
    member_eq% Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index] at run
  unfold Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member at run
  worker_result_frame en out
  have fixed := ready.2
  have kept := WorkerKept.refl en
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, _, run⟩ := bind_lift_ok run
  cases node
  case Neutral =>
    iterate 2 worker_frame_child (exact kept)
    worker_level_eq
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kept
  case «Sort» =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kept
  case Pi | LamType =>
    worker_frame_child (exact kept)
    worker_binder_tail run
  all_goals
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact worker_value_type_expected failRun

private noncomputable def workerTypeBinder := worker_branch_body typeBinder

set_option hygiene false in
local macro "worker_checked_binder" : tactic => `(tactic| (
  obtain ⟨⟨res, final⟩, pos, underRun, run⟩ := MBody.evalWith_bind_ok run
  have ended : WorkerKept en final ∧ TEUCFrame.holds t ev c final := by
    worker_binder_enter underRun
    have live : TEUCFrame.holds t ev c { inner with d := decr } := inside.1.2
    worker_binder_restore
  cases res
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ended.1))

private theorem worker_type_binder (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (en : nbe.Engine) (v : nbe.V) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en → WorkerKept en out.2) (workerTypeBinder (.Ok v, en) v) := by
  intro calls ih q out rest run legal fixed
  unfold workerTypeBinder at run
  have kept := WorkerKept.refl en
  iterate 2 worker_frame_child (exact kept)
  worker_checked_binder
  obtain ⟨_, cut⟩ := member_prefix (fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1) _ _ underRun
  obtain ⟨⟨_, _⟩, _, imaxRun, run⟩ := bind_body_ok run
  have up := Ext.universes_imax_src (evalTransferWF_of_teuc hst ended.2) (allReplies_suffix (cut ▸ legal)) imaxRun
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  refine ⟨ended.1.1, ?_, ended.1.2.2⟩
  intro ctx ht hk h
  obtain ⟨ht', env, packed, extra, ⟨levels, slots⟩, fail⟩ := ended.1.2.1 ctx ht hk h
  exact ⟨ht', env, packed, extra, ⟨(term.Universes.imax.names_kept ctx _ _ _ _ up ht hk levels).2, slots⟩, fail⟩

private theorem Worker.Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once (own : Option InputId)
    (t : term.Terms) (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev)
    (x : In Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index x)
      (members Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨v, en⟩
  rw [show members Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index = Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member from
    member_eq% Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index] at run
  unfold Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at run
  worker_result_frame en out
  have fixed := ready.2
  have kept := WorkerKept.refl en
  worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, _, run⟩ := bind_lift_ok run
  cases node
  case Neutral =>
    worker_frame_child (exact kept)
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial⟩
    exact kept.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
      fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩
  case Pi | LamType =>
    exact kept.trans (worker_type_binder own t ev c hst _ _ calls ih _ _ _ run legal fixed)
  case «Sort» =>
    obtain ⟨⟨_, _⟩, _, succ, run⟩ := bind_body_ok run
    have up := Ext.universes_succ_src (evalTransferWF_of_teuc hst fixed) legal succ
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    refine ⟨kept.1, ?_, kept.2.2⟩
    intro ctx ht hk h
    obtain ⟨ht', env, packed, extra, ⟨levels, slots⟩, fail⟩ := kept.2.1 ctx ht hk h
    exact ⟨ht', env, packed, extra, ⟨(term.Universes.succ.names_kept ctx _ _ _ up ht hk levels).2, slots⟩, fail⟩
  all_goals
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact kept.trans (worker_value_type_expected failRun)

private theorem Worker.Engine.native_operands (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.native_operands.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.native_operands.index x)
      (members Engine.native_operands.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.native_operands own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, op, nativeName, lhs, rhs, whnf⟩
  rw [show members Engine.native_operands.index = Engine.native_operands.member from
    member_eq% Engine.native_operands.index] at run
  unfold Engine.native_operands.member at run
  worker_result_frame en out
  have fixed := ready.1
  have hpre : ∀ i x q w mid, calls i x q = .ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid h => (ih i x q w mid h).1
  obtain ⟨isAdd, _, run⟩ := bind_lift_ok run
  obtain ⟨s, qs, hs, run⟩ := MBody.evalWith_bind_ok run
  have legalS : AllReplies (LegalReply pureClosures own) qs := by
    obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs; exact allReplies_suffix legal
  have hsK : s = .inl () ∨ (∃ p, s = .inr (.inl p) ∧ WorkerKept en p.2) ∨
      (∃ p, s = .inr (.inr p) ∧ WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1) := by
    by_cases add : isAdd = true
    case neg =>
      exact .inl (Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg add).symm.trans hs)).1).symm
    obtain ⟨s1, q1, h1, k1⟩ := MBody.evalWith_bind_ok ((evalWith_dite_pos add).symm.trans hs)
    obtain ⟨k1, -⟩ := MBody.evalWith_lift_ok k1
    by_cases reducing : whnf = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg reducing).symm.trans h1)).1
      exact .inl (Result.ok_injective k1).symm
    obtain ⟨s2, q2, h2, k2⟩ := MBody.evalWith_bind_ok ((evalWith_dite_pos reducing).symm.trans h1)
    obtain ⟨k2, -⟩ := MBody.evalWith_lift_ok k2
    have lift2 : ∀ x, s2 = .inr x → s = .inr x := fun x h => by
      subst h; cases Result.ok_injective k2; exact (Result.ok_injective k1).symm
    by_cases probe : core.option.Option.is_none en.probe = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg probe).symm.trans h2)).1
      cases Result.ok_injective k2
      exact .inl (Result.ok_injective k1).symm
    replace h2 := (evalWith_dite_pos probe).symm.trans h2
    iterate 2 obtain ⟨_, _, h2⟩ := bind_lift_ok h2
    obtain ⟨recursor, _, h2⟩ := bind_lift_ok h2
    by_cases matched : recursor = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg matched).symm.trans h2)).1
      cases Result.ok_injective k2
      exact .inl (Result.ok_injective k1).symm
    obtain ⟨⟨r, next⟩, _, call, h2⟩ := bind_call_ok ((evalWith_dite_pos matched).symm.trans h2)
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial⟩
    have done : WorkerKept en next := ⟨fun t ht h => (post.2.1 t ht h).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
    obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok h2
    cases r with
    | Err e =>
      cases Result.ok_injective ret
      exact .inr (.inl ⟨_, lift2 _ rfl, done⟩)
    | Ok v =>
      cases Result.ok_injective ret
      exact .inr (.inr ⟨_, lift2 _ rfl, done, post.1.2⟩)
  obtain ⟨s1, q1, h1, run⟩ := MBody.evalWith_bind_ok run
  have legal1 : AllReplies (LegalReply pureClosures own) q1 := by
    obtain ⟨u, rfl⟩ := member_prefix hpre _ _ h1; exact allReplies_suffix legalS
  have hs1K : (∃ en1 left, s1 = .inl (en1, left) ∧ WorkerKept en en1 ∧ TEUCFrame.holds t ev c en1) ∨
      (∃ p, s1 = .inr p ∧ WorkerKept en p.2) := by
    rcases hsK with rfl | ⟨p, rfl, kp⟩ | ⟨p, rfl, kp, hp⟩
    · obtain ⟨⟨r, next⟩, _, call, h1⟩ := bind_call_ok h1
      have post := (ih _ _ _ _ _ call).2 legalS ⟨fixed, trivial⟩
      have done : WorkerKept en next := ⟨fun t ht h => (post.2.1 t ht h).2,
        fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok h1
      cases r with
      | Err e =>
        cases Result.ok_injective ret
        exact .inr ⟨_, rfl, done⟩
      | Ok v =>
        cases Result.ok_injective ret
        exact .inl ⟨_, _, rfl, done, post.1.2⟩
    · cases Result.ok_injective (MBody.evalWith_lift_ok h1).1
      exact .inr ⟨_, rfl, kp⟩
    · cases Result.ok_injective (MBody.evalWith_lift_ok h1).1
      exact .inl ⟨_, _, rfl, kp, hp⟩
  rcases hs1K with ⟨en1, left, rfl, k1, hh1⟩ | ⟨p, rfl, kp⟩
  · cases left with
    | none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact k1
    | some a =>
      obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
      have post := (ih _ _ _ _ _ call).2 legal1 ⟨hh1, trivial⟩
      have done : WorkerKept en last := k1.trans ⟨fun t ht h => (post.2.1 t ht h).2,
        fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
      cases r
      case' Ok => obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      all_goals cases Result.ok_injective ret; exact done
  · cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kp

set_option hygiene false in
local macro "resume_conv_worker" : tactic => `(tactic| (
    have child := (ih _ _ _ _ _ (MBody.evalWith_call_ok tailRun)).2 valid ⟨fixed, ready.2⟩
    exact kept.trans ⟨fun t ht h => (child.2.1 t ht h).2.1,
      fun ctx ht hk h => (child.2.2.1 ctx ht hk h (by rw [ready.2.2.2.2.2.2.2.2.1, ← fixed.2.1]; exact h.2.1)).2.1,
      (child.2.2.2 _ rfl (ready.2.2.2.2.2.2.2.2.1.trans fixed.2.1.symm)
        (ready.2.2.2.2.2.2.2.2.2.trans fixed.2.2.1.symm)).2.1⟩))

private theorem Worker.Engine.conv_inner_loop0 (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_inner_loop0.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_inner_loop0.index x)
      (members Engine.conv_inner_loop0.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_inner_loop0 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, a, b, eager, owned, visited, entry, unfolded, env₁, ctx⟩
  rw [show members Engine.conv_inner_loop0.index = Engine.conv_inner_loop0.member from
    member_eq% Engine.conv_inner_loop0.index] at run
  unfold Engine.conv_inner_loop0.member at run
  suffices kept : WorkerKept en out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> trivial, kept.1 t ht h, trivial, trivial⟩,
      fun ctx ht hk h _ => ⟨by cases out.1 <;> trivial, kept.2.1 ctx ht hk h, trivial, trivial⟩,
      fun _ h _ _ => ⟨trivial, kept.2.2.trans h, trivial, trivial⟩⟩
  obtain ⟨equal, _, run⟩ := bind_lift_ok run
  by_cases same : equal = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos same).symm.trans run)).1
    exact WorkerKept.refl en
  have run := (evalWith_dite_neg same).symm.trans run
  worker_same_closure
  obtain ⟨⟨r, live⟩, _, charge, run⟩ := bind_body_ok run
  have front := kept.trans (worker_probe_kept charge)
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front
  obtain ⟨_, cut⟩ := body_prefix _ _ charge
  obtain ⟨ht, he, hc, hs, _⟩ := Rec.charge_probe_run_frame charge
  have paid : TEUCFrame.holds t ev c live :=
    ⟨ht.trans fixed.1, he.trans fixed.2.1, hc.trans fixed.2.2.1,
      hs ▸ fixed.2.2.2.1, hs ▸ fixed.2.2.2.2⟩
  obtain ⟨⟨engine, left, right, path⟩, prepare, run⟩ := bind_lift_ok run
  have prepared : WorkerKept live engine ∧ TEUCFrame.holds t ev c engine := by
    split at prepare
    · obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
      split at prepare
      · iterate 3 obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        obtain ⟨⟨filtered, _⟩, keep, prepare⟩ := bind_eq_ok prepare
        have same := (Region.visited_filter (P := fun _ => True) _ _ _ _ keep
          (fun _ _ => trivial) (fun _ _ _ _ => trivial)).1
        subst filtered
        obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        obtain ⟨⟨_, after⟩, copy, prepare⟩ := bind_eq_ok prepare
        iterate 2 obtain ⟨_, _, prepare⟩ := bind_eq_ok prepare
        cases Result.ok_injective prepare
        exact worker_checkpoint paid copy
      cases Result.ok_injective prepare
      exact ⟨.refl _, paid⟩
    cases Result.ok_injective prepare
    exact ⟨.refl _, paid⟩
  have front := front.trans prepared.1
  have paid := prepared.2
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨hit, _, run⟩ := bind_lift_ok run
  by_cases yes : hit = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans run)).1
    exact front
  obtain ⟨miss, _, run⟩ := bind_lift_ok ((evalWith_dite_neg yes).symm.trans run)
  by_cases no : miss = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos no).symm.trans run)).1
    exact front
  obtain ⟨_, _, selected⟩ := bind_lift_ok ((evalWith_dite_neg no).symm.trans run)
  obtain ⟨_, _, selected⟩ := bind_lift_ok selected
  obtain ⟨⟨r, last⟩, cursor, guardRun, selected⟩ := MBody.evalWith_bind_ok selected
  have guarded : WorkerKept en last ∧ TEUCFrame.holds t ev c last := by
    obtain ⟨depth, _, guardRun⟩ := bind_lift_ok guardRun
    by_cases over : depth > engine.depth_limit
    · have ret := (MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans guardRun)).1
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact ⟨front.trans ⟨fun t ht h => (nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h).2,
        fun ctx ht hk h => (nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h).2,
        (nbe.Engine.fail_depth_limit.key_kept _ _ _ failRun rfl).2⟩,
        (WF.nbe.Engine.fail_depth_limit.teuc_wf t ev c _ _ (by exact paid) failRun).2⟩
    obtain ⟨⟨_, _⟩, _, call, guardRun⟩ := bind_call_ok ((evalWith_dite_neg over).symm.trans guardRun)
    have child := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ⟨trivial, paid⟩
    obtain ⟨_, _, done⟩ := bind_eq_ok (MBody.evalWith_lift_ok guardRun).1
    cases Result.ok_injective done
    exact ⟨front.trans ⟨fun t ht h => (child.2.1 t ht h).2,
      fun ctx ht hk h => (child.2.2.1 ctx ht hk h).2, (child.2.2.2 _ rfl).2⟩, child.1.2⟩
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok selected).1
    exact guarded.1
  | Ok st =>
    obtain ⟨sStep, hsStep, selected1⟩ := bind_lift_ok selected
    have hEqLast : match sStep with
        | .inl t => t.1 = last
        | .inr p => p.2.1 = last := by
      cases st <;> cases Result.ok_injective hsStep <;> rfl
    clear selected
    cases sStep with
    | inr p =>
      cases Result.ok_injective (MBody.evalWith_lift_ok selected1).1
      dsimp only at hEqLast
      exact hEqLast ▸ guarded.1
    | inl t =>
      rcases t with ⟨self5, unfolded1, aNext, bNext⟩
      dsimp only at hEqLast
      rcases hEqLast with rfl
      obtain ⟨_, guardedCut⟩ := member_prefix (fun i x q w mid h => (ih i x q w mid h).1) _ _ guardRun
      have valid := allReplies_suffix (guardedCut ▸ allReplies_suffix (cut ▸ legal))
      have kept := guarded.1
      have fixed := guarded.2
      have resume {args : In Engine.conv_inner_loop0.index}
          (hcall : calls Engine.conv_inner_loop0.index args cursor = .ok (out, rest))
          (hke : WorkerKept en args.1) (hfx : TEUCFrame.holds t ev c args.1)
          (hEnv : args.2.2.2.2.2.2.2.2.1 = ev) (hCtx : args.2.2.2.2.2.2.2.2.2 = c) :
          WorkerKept en out.2.1 := by
        have child := (ih Engine.conv_inner_loop0.index args cursor out rest hcall).2 valid
          ⟨hfx, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hEnv, hCtx⟩
        exact hke.trans ⟨fun t ht h => (child.2.1 t ht h).2.1,
          fun ctx ht hk h => (child.2.2.1 ctx ht hk h (by rw [hEnv, ← hfx.2.1]; exact h.2.1)).2.1,
          (child.2.2.2 _ rfl (hEnv.trans hfx.2.1.symm) (hCtx.trans hfx.2.2.1.symm)).2.1⟩
      by_cases threshold : alloc.vec.Vec.len self5.s.vals ≥ self5.region_at
      case neg =>
        exact resume (MBody.evalWith_call_ok ((evalWith_dite_neg threshold).symm.trans selected1))
          kept fixed ready.2.2.2.2.2.2.2.2.1 ready.2.2.2.2.2.2.2.2.2
      replace selected1 := (evalWith_dite_pos threshold).symm.trans selected1
      by_cases empty : core.option.Option.is_none self5.region = true
      case neg =>
        exact resume (MBody.evalWith_call_ok ((evalWith_dite_neg empty).symm.trans selected1))
          kept fixed ready.2.2.2.2.2.2.2.2.1 ready.2.2.2.2.2.2.2.2.2
      obtain ⟨⟨opened, current⟩, start, selected1⟩ := bind_lift_ok ((evalWith_dite_pos empty).symm.trans selected1)
      have started := worker_admission fixed start
      have kept := kept.trans started.1
      have fixed := started.2
      by_cases admitted : opened = true
      · exact resume (MBody.evalWith_call_ok ((evalWith_dite_pos admitted).symm.trans selected1))
          kept fixed ready.2.2.2.2.2.2.2.2.1 ready.2.2.2.2.2.2.2.2.2
      exact resume (MBody.evalWith_call_ok ((evalWith_dite_neg admitted).symm.trans selected1))
        kept fixed ready.2.2.2.2.2.2.2.2.1 ready.2.2.2.2.2.2.2.2.2

private theorem Worker.Engine.k_constructor (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.k_constructor.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.k_constructor.index x)
      (members Engine.k_constructor.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.k_constructor own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, induct, params, major⟩
  rw [show members Engine.k_constructor.index = Engine.k_constructor.member from
    member_eq% Engine.k_constructor.index] at run
  unfold Engine.k_constructor.member at run
  worker_result_frame en out
  have kept := WorkerKept.refl en
  have fixed := ready.1
  iterate 2 worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral h sp =>
    cases h
    case Const n ls cls =>
      by_cases wrong : (n != induct) = true
      · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos wrong).symm.trans run)).1
        exact kept
      replace run := (evalWith_dite_neg wrong).symm.trans run
      iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨size, _, run⟩ := bind_lift_ok run
      by_cases small : size < params
      · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos small).symm.trans run)).1
        exact kept
      replace run := (evalWith_dite_neg small).symm.trans run
      worker_decl_read fixed with (exact kept.trans found)
      have front := kept.trans found
      dsimp only at run
      cases kind : d.kind <;> rw [kind] at run
      case Inductive =>
        obtain ⟨ctor, read, run⟩ := bind_lift_ok run
        cases ctor
        case none =>
          cases Result.ok_injective (MBody.evalWith_lift_ok run).1
          exact front
        rename_i ctor
        obtain ⟨⟨_, made⟩, _, mk, run⟩ := bind_body_ok run
        have mkSrc := Ext.constant_src (evalTransferWF_of_teuc hst fixed) legal mk
        have kept : WorkerKept en made := by
          refine ⟨fun t ht h => (nbe.Engine.constant.phys_kept t _ _ _ _ mkSrc ht (front.1 t ht h)).2,
            ?_, (nbe.Engine.constant.key_kept _ _ _ _ _ mkSrc front.2.2).2⟩
          intro ctx ht hk h
          have hd : DeclNamesIn ctx.count d :=
            (nbe.Engine.decl.names_kept ctx _ _ _ src ht hk (kept.2.1 ctx ht hk h)).1
          unfold DeclNamesIn at hd
          rw [kind] at hd
          exact (nbe.Engine.constant.names_kept ctx _ _ _ _ mkSrc ht hk (front.2.1 ctx ht hk h)
            (hd.2.2.1 ctor (slice_first_vec_name_mem read))).2
        obtain ⟨_, cut⟩ := body_prefix _ _ mk
        have legal := allReplies_suffix (cut ▸ legal)
        have fixed := (WF.nbe.Engine.constant.teuc_wf t ev c _ _ _ _ fixed mkSrc).2
        iterate 5 obtain ⟨_, _, run⟩ := bind_lift_ok run
        iterate 2 worker_frame_child (exact kept)
        obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
        have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
        have done : WorkerKept en last := kept.trans ⟨fun t ht h => (post.2.1 t ht h).2,
          fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
        obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
        rcases r with (_ | _) | _ <;> cases Result.ok_injective ret <;> exact done
      all_goals cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact front
    all_goals cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact kept
  all_goals cases Result.ok_injective (MBody.evalWith_lift_ok run).1; exact kept

private noncomputable def workerTryProjectResume := worker_branch_body tryProject

private def ProjectKept (n : U32) (en next : nbe.Engine) : Prop :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t next) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → n.val < ctx.count → KeepsNames.keeps ctx next) ∧
  (next.env, next.known, next.context, next.params, next.locals) =
    (en.env, en.known, en.context, en.params, en.locals)

private theorem WorkerKept.project {en next : nbe.Engine} {n : U32} (kept : WorkerKept en next) :
    ProjectKept n en next :=
  ⟨kept.1, fun ctx ht hk h _ => kept.2.1 ctx ht hk h, kept.2.2⟩

private theorem WorkerKept.thenProject {en first last : nbe.Engine} {n : U32} (kept : WorkerKept en first)
    (tail : ProjectKept n first last) : ProjectKept n en last :=
  ⟨fun t ht h => tail.1 t ht (kept.1 t ht h),
    fun ctx ht hk h => tail.2.1 ctx ht hk (kept.2.1 ctx ht hk h), tail.2.2.trans kept.2.2⟩

set_option hygiene false in
local macro "worker_project_stop " frame:term : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  refine WorkerKept.thenProject $frame ?_
  first
  | exact ⟨fun t ht h => (nbe.Engine.neutral_proj.phys_kept t _ _ _ _ _ mk ht h).2,
      fun ctx ht hk h hn => (nbe.Engine.neutral_proj.names_kept ctx _ _ _ _ _ mk ht hk h hn).2,
      (nbe.Engine.neutral_proj.key_kept _ _ _ _ _ _ mk rfl).2⟩
  | exact ⟨fun t ht h => (nbe.Engine.projection_error.phys_kept t _ _ _ _ _ _ mk ht h).2,
      fun ctx ht hk h hn => (nbe.Engine.projection_error.names_kept ctx _ _ _ _ _ _ mk ht hk h hn).2,
      (nbe.Engine.projection_error.key_kept _ _ _ _ _ _ _ mk rfl).2⟩))

private theorem worker_try_project_resume (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.try_project.index)
    (en : nbe.Engine) (v : nbe.V) :
    MBodySpec (workerSpec own t ev c) (fun q out _ => AllReplies (LegalReply pureClosures own) q →
      TEUCFrame.holds t ev c en → WorkerKept en out.2) (workerTryProjectResume x (.inl (en, v))) := by
  intro calls ih q out rest run legal fixed
  unfold workerTryProjectResume at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  cases node
  case Neutral head sp =>
    obtain ⟨s3, _, opStep, run⟩ := MBody.evalWith_bind_ok run
    have hop : s3.elim (fun _ => True) (fun p => WorkerKept en p.2) := by
      by_cases hco : x.2.2.2.2 = true
      case neg =>
        cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hco).symm.trans opStep)).1
        trivial
      have opStep := (evalWith_dite_pos hco).symm.trans opStep
      cases head with
      | Const cn cl cls =>
        obtain ⟨s4, _, clsStep, opStep⟩ := MBody.evalWith_bind_ok opStep
        have hcls : s4.elim (fun _ => True) (fun p => WorkerKept en p.2) := by
          cases cls
          case Opaque =>
            have run := clsStep
            worker_decl_read fixed with (exact found)
            cases Result.ok_injective (MBody.evalWith_lift_ok run).1
            exact found
          all_goals
            cases Result.ok_injective (MBody.evalWith_lift_ok clsStep).1
            trivial
        cases s4 <;> cases Result.ok_injective (MBody.evalWith_lift_ok opStep).1 <;> exact hcls
      | _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok opStep).1
        trivial
    cases s3
    case inr =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact hop
    case inl head1 =>
      obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ opStep
      have legal := allReplies_suffix (cut ▸ legal)
      cases head1
      case Const n ls cls =>
        cases cls
        case Constructor =>
          worker_decl_read fixed with (exact found)
          dsimp only at run
          cases kind : d.kind <;> rw [kind] at run
          case Constructor induct params fields =>
            by_cases family : induct = x.2.2.1
            case neg =>
              cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg family).symm.trans run)).1
              exact found
            have hIndBound : ∀ ctx : NamesFrameContext, TermsPhysOK ctx.t →
                NamesKeyOK ctx.rows ctx.t ctx.key → KeepsNames.keeps ctx en →
                x.2.2.1.val < ctx.count := fun ctx ht hk h => by
              have hd : DeclNamesIn ctx.count d := (nbe.Engine.decl.names_kept ctx _ _ _ src ht hk h).1
              unfold DeclNamesIn at hd
              rw [kind] at hd
              exact family ▸ hd.2.2
            obtain ⟨i, _, run⟩ := bind_lift_ok ((evalWith_dite_pos family).symm.trans run)
            by_cases field : i < fields
            case neg =>
              cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg field).symm.trans run)).1
              exact found
            replace run := (evalWith_dite_pos field).symm.trans run
            iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
            obtain ⟨len, _, run⟩ := bind_lift_ok run
            obtain ⟨arity, _, run⟩ := bind_lift_ok run
            by_cases full : len = arity
            case neg =>
              cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg full).symm.trans run)).1
              exact found
            obtain ⟨⟨r, fresh⟩, _, nz, run⟩ := bind_body_ok ((evalWith_dite_pos full).symm.trans run)
            have source := Ext.never_zero_src (evalTransferWF_of_teuc hst fixed) legal nz
            have kept : WorkerKept en fresh := found.trans
              ⟨fun t ht h => (nbe.Engine.never_zero.phys_kept t _ _ _ source ht h).2,
                fun ctx ht hk h => (nbe.Engine.never_zero.names_kept ctx _ _ _ source ht hk h).2,
                (nbe.Engine.never_zero.key_kept _ _ _ _ source rfl).2⟩
            cases r
            case Err =>
              cases Result.ok_injective (MBody.evalWith_lift_ok run).1
              exact kept
            rename_i b
            obtain ⟨_, cut⟩ := body_prefix _ _ nz
            have legal := allReplies_suffix (cut ▸ legal)
            have fixed := (WF.nbe.Engine.never_zero.teuc_wf t ev c _ _ _ fixed source).2
            by_cases skip : b = true
            · obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos skip).symm.trans run)
              iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
              cases Result.ok_injective ret
              exact kept
            replace run := (evalWith_dite_neg skip).symm.trans run
            worker_frame_child (exact kept)
            obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
            have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial, trivial, trivial⟩
            have done : WorkerKept en last :=
              ⟨fun t ht h => (post.2.1 t ht (kept.1 t ht h)).2,
                fun ctx ht hk h => (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h) (hIndBound ctx ht hk h)).2,
                (post.2.2.2 _ kept.2.2).2⟩
            obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
            cases r
            case' Ok => iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
            all_goals cases Result.ok_injective ret; exact done
          all_goals
            cases Result.ok_injective (MBody.evalWith_lift_ok run).1
            exact found
        all_goals
          cases Result.ok_injective (MBody.evalWith_lift_ok run).1
          exact WorkerKept.refl en
      all_goals
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact WorkerKept.refl en
  all_goals
    obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨v5, _, ret⟩ := bind_eq_ok ret
    cases v5
    case LamType | Unused =>
      obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact ⟨fun t ht h => (nbe.Engine.fail_str.phys_kept t _ _ _ mk ht h).2,
        fun ctx ht hk h => (nbe.Engine.fail_str.names_kept ctx _ _ _ mk ht hk h).2,
        (nbe.Engine.fail_str.key_kept _ _ _ _ mk rfl).2⟩
    all_goals
      cases Result.ok_injective ret
      exact WorkerKept.refl en

set_option hygiene false in
local macro "worker_projection_frame" : tactic => `(tactic| (
  suffices kept : ProjectKept n en out.2 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> first | exact trivial | exact fun _ _ => trivial, kept.1 t ht h⟩,
      fun ctx ht hk h hn => ⟨by cases out.1 <;> first | exact trivial | exact fun _ _ => trivial, kept.2.1 ctx ht hk h hn⟩,
      fun k h => ⟨trivial, kept.2.2.trans h⟩⟩))

private theorem Worker.Engine.try_project (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.try_project.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.try_project.index x)
      (members Engine.try_project.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.try_project own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, s, n, i, checkOpaque⟩
  rw [show members Engine.try_project.index = Engine.try_project.member from member_eq% Engine.try_project.index] at run
  unfold Engine.try_project.member at run
  worker_result_frame en out
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  clear read
  obtain ⟨route, mid, step, finish⟩ := MBody.evalWith_bind_ok run
  have post : route.elim (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1)
      (fun p => WorkerKept en p.2) := by
    cases node
    case Str =>
      obtain ⟨⟨r, first⟩, _, expand, step⟩ := bind_call_ok step
      have child := ih _ _ _ _ _ expand
      have post := child.2 legal ⟨ready.1, trivial⟩
      have front : WorkerKept en first := ⟨fun t ht h => (post.2.1 t ht h).2,
        fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
      rcases r with (_ | _) | _
      case Err =>
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        exact front
      case none =>
        cases Result.ok_injective (MBody.evalWith_lift_ok step).1
        exact front
      obtain ⟨_, cut⟩ := child.1
      obtain ⟨⟨r, last⟩, _, call, step⟩ := bind_call_ok step
      have tail := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ⟨post.1.2, trivial⟩
      have kept : WorkerKept en last := front.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
        fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok step
      cases r <;> cases Result.ok_injective ret
      · exact ⟨kept, tail.1.2⟩
      · exact kept
    all_goals
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      exact ⟨WorkerKept.refl en, ready.1⟩
  cases route
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact post
  case inl p =>
    obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ step
    exact post.1.trans (worker_try_project_resume own t ev c hst (en, s, n, i, checkOpaque) p.1 p.2 calls ih mid out rest
      finish (allReplies_suffix (cut ▸ legal)) post.2)

private theorem Worker.Engine.project (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.project.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.project.index x)
      (members Engine.project.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.project own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, s, n, i⟩
  rw [show members Engine.project.index = Engine.project.member from member_eq% Engine.project.index] at run
  unfold Engine.project.member at run
  worker_projection_frame
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial, trivial, trivial, trivial⟩
  have front : WorkerKept en first :=
    ⟨fun t ht h => (post.2.1 t ht h).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front.project
  | Ok opt =>
    cases opt with
    | some _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact front.project
    | none =>
      obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective ret
      exact ⟨fun t ht h => (nbe.Engine.neutral_proj.phys_kept t _ _ _ _ _ mk ht (front.1 t ht h)).2,
        fun ctx ht hk h hn => (nbe.Engine.neutral_proj.names_kept ctx _ _ _ _ _ mk ht hk (front.2.1 ctx ht hk h) hn).2,
        (nbe.Engine.neutral_proj.key_kept _ _ _ _ _ _ mk front.2.2).2⟩

private theorem Worker.Engine.step_proj (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.step_proj.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.step_proj.index x)
      (members Engine.step_proj.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.step_proj own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, n, i, s, sp⟩
  rw [show members Engine.step_proj.index = Engine.step_proj.member from member_eq% Engine.step_proj.index] at run
  unfold Engine.step_proj.member at run
  worker_result_frame en out
  have fixed := ready.1
  have kept := WorkerKept.refl en
  worker_frame_child (exact kept)
  obtain ⟨same, _, run⟩ := bind_lift_ok run
  obtain ⟨s1, _, opBranch, run⟩ := MBody.evalWith_bind_ok run
  have hs1 : s1.elim (fun p => WorkerKept en p ∧ TEUCFrame.holds t ev c p)
      (fun p => WorkerKept en p.2) := by
    by_cases hsame : same = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg hsame).symm.trans opBranch)).1
      exact ⟨kept, fixed⟩
    have opBranch := (evalWith_dite_pos hsame).symm.trans opBranch
    obtain ⟨_, _, opBranch⟩ := bind_lift_ok opBranch
    obtain ⟨v1, _, opBranch⟩ := bind_lift_ok opBranch
    cases v1 with
    | Str _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok opBranch).1
      exact ⟨kept, fixed⟩
    | Neutral hd _ =>
      cases hd with
      | Const cn _ cls =>
        cases cls with
        | Opaque =>
          have run := opBranch
          worker_decl_read fixed with (exact kept.trans found)
          cases Result.ok_injective (MBody.evalWith_lift_ok run).1
          exact kept.trans found
        | _ =>
          cases Result.ok_injective (MBody.evalWith_lift_ok opBranch).1
          exact kept
      | _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok opBranch).1
        exact kept
    | _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok opBranch).1
      exact kept
  cases s1
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact hs1
  case inl self2 =>
    obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ opBranch
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨kept, fixed⟩ := hs1
    obtain ⟨⟨r1, self3⟩, _, tpCall, run⟩ := bind_call_ok run
    have tpStep := ih _ _ _ _ _ tpCall
    have tpPost := tpStep.2 legal ⟨fixed, trivial, trivial, trivial, trivial⟩
    have front : WorkerKept en self3 := kept.trans
      ⟨fun t ht h => (tpPost.2.1 t ht h).2,
        fun ctx ht hk h => (tpPost.2.2.1 ctx ht hk h).2, (tpPost.2.2.2 _ rfl).2⟩
    cases r1 with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact front
    | Ok opt =>
      cases opt with
      | none =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact front
      | some field =>
        obtain ⟨_, cut⟩ := tpStep.1
        obtain ⟨⟨r2, self4⟩, _, apCall, run⟩ := bind_call_ok run
        have apPost := (ih _ _ _ _ _ apCall).2 (allReplies_suffix (cut ▸ legal)) ⟨tpPost.1.2, trivial, trivial⟩
        obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
        cases Result.ok_injective ret
        exact ⟨fun t ht h => (apPost.2.1 t ht (front.1 t ht h)).2,
          fun ctx ht hk h => (apPost.2.2.1 ctx ht hk (front.2.1 ctx ht hk h)).2,
          (apPost.2.2.2 _ front.2.2).2⟩

set_option hygiene false in
local macro "worker_memo_frame " through:ident : tactic => `(tactic| (
  exact ⟨fun t ht h => (post.2.1 t ht ($through.1 t ht h) (facts.1 t ht h).2).2,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk ($through.2.1 ctx ht hk h) (facts.2 ctx ht hk h)).2,
    (post.2.2.2 _ $through.2.2).2⟩))

private theorem Worker.Engine.eval_under_args_mut (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.eval_under_args_mut.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_under_args_mut.index x)
      (members Engine.eval_under_args_mut.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_under_args_mut own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, env₁, pushed, n, body⟩
  rw [show members Engine.eval_under_args_mut.index = Engine.eval_under_args_mut.member from
    member_eq% Engine.eval_under_args_mut.index] at run
  unfold Engine.eval_under_args_mut.member at run
  suffices kept : WorkerKept en out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> trivial, kept.1 t ht h, trivial, trivial⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> trivial, kept.2.1 ctx ht hk h, trivial, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h, trivial, trivial⟩⟩
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨packed, mid, read, run⟩ := bind_body_ok run
  worker_packed_facts body
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  by_cases bound : b = true
  · have step := (MBody.evalWith_lift_ok ((evalWith_dite_pos bound).symm.trans run)).1
    iterate 2 obtain ⟨_, _, step⟩ := bind_eq_ok step
    split at step
    · iterate 3 obtain ⟨_, _, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      exact WorkerKept.refl en
    iterate 2 obtain ⟨_, _, step⟩ := bind_eq_ok step
    obtain ⟨⟨_, _⟩, lookup, step⟩ := bind_eq_ok step
    cases Result.ok_injective step
    exact ⟨fun t ht h => (nbe.Engine.lookup.phys_kept t _ _ _ _ lookup ht h).2,
      fun ctx ht hk h => (nbe.Engine.lookup.names_kept ctx _ _ _ _ lookup ht hk h).2,
      (nbe.Engine.lookup.key_kept _ _ _ _ _ lookup rfl).2⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_neg bound).symm.trans run)
  obtain ⟨short, _, run⟩ := bind_lift_ok run
  by_cases root : short = 0#u16
  · replace run := (evalWith_dite_pos root).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    have post := (ih _ _ _ _ _ call).2 valid ⟨ready.1, trivial, trivial⟩
    exact ⟨fun t ht h => (post.2.1 t ht h).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
  obtain ⟨free, _, run⟩ := bind_lift_ok ((evalWith_dite_neg root).symm.trans run)
  obtain ⟨s, after, selectRun, finish⟩ := MBody.evalWith_bind_ok run
  have selected : s.elim (fun p => p = (en.t, en.s, env₁)) (fun p => WorkerKept en p.2.1) := by
    by_cases hasFree : free = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos hasFree).symm.trans selectRun)).1
      rfl
    obtain ⟨o, _, selectRun⟩ := bind_lift_ok ((evalWith_dite_neg hasFree).symm.trans selectRun)
    obtain ⟨⟨terms, mask⟩, pos, maskRun, selectRun⟩ := MBody.evalWith_bind_ok selectRun
    have same : terms = en.t := by
      cases o
      case some =>
        obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok maskRun).1
        exact (Prod.mk.inj (Result.ok_injective ret)).1.symm
      obtain ⟨allShort, _, maskRun⟩ := bind_lift_ok maskRun
      by_cases all : allShort = true
      · exact (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos all).symm.trans maskRun)).1)).1.symm
      obtain ⟨_, _, _, maskRun⟩ := bind_body_ok ((evalWith_dite_neg all).symm.trans maskRun)
      exact (Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok maskRun).1)).1.symm
    subst terms
    obtain ⟨_, maskCut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ maskRun
    obtain ⟨s₁, _, step, done⟩ := MBody.evalWith_bind_ok selectRun
    obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok done
    by_cases prune : (mask != scope_backend.ALL_VARIABLES) = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg prune).symm.trans step)).1
      cases Result.ok_injective ret
      rfl
    replace step := (evalWith_dite_pos prune).symm.trans step
    iterate 2 obtain ⟨_, _, step⟩ := bind_lift_ok step
    obtain ⟨hit, _, step⟩ := bind_lift_ok step
    by_cases cached : hit = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos cached).symm.trans step)).1
      cases Result.ok_injective ret
      rfl
    obtain ⟨slice, _, step⟩ := bind_lift_ok ((evalWith_dite_neg cached).symm.trans step)
    obtain ⟨⟨r, next⟩, pruned, step⟩ := bind_lift_ok step
    have front : WorkerKept en next :=
      ⟨fun t ht h => (nbe.Engine.prune_pushed.phys_kept t _ _ _ _ _ pruned ht h).2,
        fun ctx ht hk h => (nbe.Engine.prune_pushed.names_kept ctx _ _ _ _ _ pruned ht hk h).2,
        (nbe.Engine.prune_pushed.key_kept _ _ _ _ _ _ pruned rfl).2⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      cases Result.ok_injective ret
      exact front
    obtain ⟨⟨_, _⟩, _, call, step⟩ := bind_call_ok step
    cases Result.ok_injective (MBody.evalWith_lift_ok step).1
    cases Result.ok_injective ret
    have fixed := (WF.nbe.Engine.prune_pushed.teuc_wf t ev c _ _ _ _ _ ready.1 pruned).2
    have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (maskCut ▸ valid)) ⟨fixed, trivial, trivial, trivial⟩
    worker_memo_frame front
  cases s
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact selected
  case inl p =>
    change p = (en.t, en.s, env₁) at selected
    subst p
    obtain ⟨_, more⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ selectRun
    iterate 2 obtain ⟨_, _, finish⟩ := bind_lift_ok finish
    obtain ⟨⟨e, _⟩, loop, finish⟩ := bind_lift_ok finish
    have front : WorkerKept en e :=
      ⟨fun t ht h => (nbe.Engine.eval_under_args_mut_loop.phys_kept t _ _ _ _ loop ht h).1,
        fun ctx ht hk h => (nbe.Engine.eval_under_args_mut_loop.names_kept ctx _ _ _ _ loop ht hk h).1,
        (nbe.Engine.eval_under_args_mut_loop.key_kept _ _ _ _ _ loop rfl).1⟩
    obtain ⟨⟨_, _⟩, _, call, finish⟩ := bind_call_ok finish
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    have fixed := (WF.nbe.Engine.eval_under_args_mut_loop.teuc_wf t ev c _ _ _ _ ready.1 loop).1
    have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (more ▸ valid)) ⟨fixed, trivial, trivial, trivial⟩
    worker_memo_frame front

private theorem Worker.Engine.apply_many_loop0 (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.apply_many_loop0.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.apply_many_loop0.index x)
      (members Engine.apply_many_loop0.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.apply_many_loop0 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨args, en, f, i, e, cc⟩
  rw [show members Engine.apply_many_loop0.index = Engine.apply_many_loop0.member from
    member_eq% Engine.apply_many_loop0.index] at run
  unfold Engine.apply_many_loop0.member at run
  by_cases more : i < args.len
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1
    exact ⟨fun _ _ h => ⟨trivial, h⟩, fun _ _ _ h _ => ⟨trivial, h⟩, fun _ h _ _ => ⟨trivial, h⟩⟩
  obtain ⟨view, observe, run⟩ := bind_lift_ok ((evalWith_dite_pos more).symm.trans run)
  obtain ⟨v, read, run⟩ := bind_lift_ok run
  have fixedEn := ready.2.1
  have he : e = ev := ready.2.2.2.2.1
  have hc : cc = c := ready.2.2.2.2.2
  cases v with
  | Neutral h sp =>
    have ret := (MBody.evalWith_lift_ok run).1
    obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, step, done⟩ := bind_eq_ok ret
    cases Result.ok_injective done
    have kept := worker_neutral_kept observe read step
    exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h⟩,
      fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩,
      fun k h _ _ => ⟨trivial, kept.2.2.trans h⟩⟩
  | Lam _ _ _ =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨next, _, _⟩, _, scan, run⟩ := bind_body_ok run
    have src := Ext.apply_many_loop0_loop0_src (evalTransferWF_of_teuc hst fixedEn) legal scan
    have fixed := (WF.nbe.Engine.apply_many_loop0_loop0.teuc_wf t ev c
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ fixedEn he hc src).1
    have envEq : e = en.env := he.trans fixedEn.2.1.symm
    have ctxEq : cc = en.context := hc.trans fixedEn.2.2.1.symm
    have front : WorkerKept en next :=
      ⟨fun t ht h => (nbe.Engine.apply_many_loop0_loop0.phys_kept t
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ src ht h).1,
        fun ctx ht hk h => (nbe.Engine.apply_many_loop0_loop0.names_kept ctx
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ src ht hk h (envEq.trans h.2.1)).1,
        (nbe.Engine.apply_many_loop0_loop0.key_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src rfl envEq ctxEq).1⟩
    obtain ⟨_, cut⟩ := body_prefix _ _ scan
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
    have step := ih _ _ _ _ _ call
    have child := step.2 legal ⟨fixed, trivial, trivial, trivial⟩
    have kept : WorkerKept en last := front.trans ⟨fun t ht h => (child.2.1 t ht h).2,
      fun ctx ht hk h => (child.2.2.1 ctx ht hk h).2, (child.2.2.2 _ rfl).2⟩
    cases r with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun t ht h => ⟨trivial, kept.1 t ht h⟩,
        fun ctx ht hk h _ => ⟨trivial, kept.2.1 ctx ht hk h⟩,
        fun k h _ _ => ⟨trivial, kept.2.2.trans h⟩⟩
    | Ok _ =>
      obtain ⟨_, cut⟩ := step.1
      have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
        ⟨trivial, child.1.2, ready.2.2⟩
      exact ⟨fun t ht h => tail.2.1 t ht (kept.1 t ht h),
        fun ctx ht hk h => tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h),
        fun k h => tail.2.2.2 k (kept.2.2.trans h)⟩
  | _ =>
    obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => ⟨by cases out.1 <;> trivial, (nbe.Engine.apply_stuck.phys_kept t _ _ _ _ ret ht h).2⟩,
      fun ctx ht hk h _ => ⟨by cases out.1 <;> trivial, (nbe.Engine.apply_stuck.names_kept ctx _ _ _ _ ret ht hk h).2⟩,
      fun k h _ _ => ⟨trivial, (nbe.Engine.apply_stuck.key_kept _ _ _ _ _ ret rfl).2.trans h⟩⟩

local macro "worker_infer_loop_stop " kept:ident : tactic => `(tactic| (
  exact ⟨fun t ht h _ _ _ => ⟨⟨by trivial, ($kept).1 t ht h⟩, trivial⟩,
    fun ctx ht hk h _ _ _ => ⟨by trivial, ($kept).2.1 ctx ht hk h⟩,
    fun k h _ _ => ⟨trivial, ($kept).2.2.trans h⟩⟩))

private noncomputable def workerInferStop := worker_branch_body inferStop

private theorem worker_infer_stop (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.infer_compound_loop0.index) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        workerPhys Engine.infer_compound_loop0.index x out ∧
        workerNames Engine.infer_compound_loop0.index x out ∧ workerKey Engine.infer_compound_loop0.index x out)
      (workerInferStop x ()) := by
  intro calls ih q out rest tail valid fixed
  unfold workerInferStop at tail
  obtain ⟨_, slice, tail⟩ := bind_lift_ok tail
  obtain ⟨empty, _, tail⟩ := bind_lift_ok tail
  cases empty
  case true =>
    obtain ⟨⟨r, next⟩, _, step, tail⟩ := bind_call_ok tail
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    have post := (ih _ _ _ _ _ step).2 valid ⟨fixed, trivial, trivial, trivial⟩
    exact ⟨fun t ht h _ _ _ => ⟨post.2.1 t ht h, trivial⟩,
      fun ctx ht hk h _ _ _ => post.2.2.1 ctx ht hk h, fun k h _ _ => post.2.2.2 k h⟩
  cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
  exact ⟨fun t _ h _ hp hs => ⟨⟨h, trivial, hp, trivial, trivial, trivial⟩, slice_prefix_in_fact t slice hs⟩,
    fun _ _ _ h _ hp _ => ⟨h, trivial, hp, trivial, trivial, trivial⟩,
    fun _ h _ _ => ⟨h, trivial, trivial, trivial, trivial, trivial⟩⟩

private theorem Worker.Engine.infer_compound_loop0 (own : Option InputId) (t : term.Terms)
    (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev)
    (x : In Engine.infer_compound_loop0.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.infer_compound_loop0.index x)
      (members Engine.infer_compound_loop0.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.infer_compound_loop0 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.infer_compound_loop0.index = Engine.infer_compound_loop0.member from
    member_eq% Engine.infer_compound_loop0.index] at run
  rcases x with ⟨en, ck, env₁, e, p, f, a, head, hp, args, current, len, i, env₂, ctx⟩
  unfold Engine.infer_compound_loop0.member at run
  obtain ⟨s, last, branch, tail⟩ := MBody.evalWith_bind_ok run
  have stop (same : s = .inl ()) (valid : AllReplies (LegalReply pureClosures own) last) :
      workerPhys Engine.infer_compound_loop0.index (en, ck, env₁, e, p, f, a, head, hp, args, current, len, i, env₂, ctx) out ∧
      workerNames Engine.infer_compound_loop0.index (en, ck, env₁, e, p, f, a, head, hp, args, current, len, i, env₂, ctx) out ∧
      workerKey Engine.infer_compound_loop0.index (en, ck, env₁, e, p, f, a, head, hp, args, current, len, i, env₂, ctx) out := by
    subst s
    exact worker_infer_stop own t ev c (en, ck, env₁, e, p, f, a, head, hp, args, current, len, i, env₂, ctx)
      calls ih _ _ _ tail valid ready.1
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ branch
  have valid := allReplies_suffix (cut ▸ legal)
  by_cases positive : len > 0#usize
  case neg =>
    exact stop (Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg positive).symm.trans branch)).1).symm valid
  obtain ⟨_, _, branch⟩ := bind_lift_ok ((evalWith_dite_pos positive).symm.trans branch)
  obtain ⟨different, _, branch⟩ := bind_lift_ok branch
  cases different
  case true => exact stop (Result.ok_injective (MBody.evalWith_lift_ok branch).1).symm valid
  obtain ⟨⟨dom, body⟩, _, branch⟩ := bind_lift_ok branch
  iterate 2 obtain ⟨_, _, branch⟩ := bind_lift_ok branch
  obtain ⟨⟨r, next⟩, mid, step, branch⟩ := bind_call_ok branch
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨ready.1, trivial, trivial⟩
  have kept : WorkerKept en next := ⟨fun t ht h => (post.2.1 t ht h).2,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
  obtain ⟨_, _, inner, wrap⟩ := MBody.evalWith_bind_ok branch
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok inner).1
    cases Result.ok_injective (MBody.evalWith_lift_ok wrap).1
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    worker_infer_loop_stop kept
  obtain ⟨_, cut⟩ := child.1
  obtain ⟨_, _, inner⟩ := bind_lift_ok inner
  obtain ⟨_, _, mask, inner⟩ := bind_body_ok inner
  obtain ⟨_, maskCut⟩ := body_prefix _ _ mask
  obtain ⟨bit, _, inner⟩ := bind_lift_ok inner
  obtain ⟨choice, _, choose, inner⟩ := MBody.evalWith_bind_ok inner
  have legal := allReplies_suffix (maskCut ▸ allReplies_suffix (cut ▸ legal))
  have argPost : choice.elim (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1)
      (fun p => WorkerKept en p.2) := by
    by_cases needed : (bit != 0#u64) = true
    · obtain ⟨⟨r₂, next₂⟩, _, call, finish⟩ := bind_call_ok ((evalWith_dite_pos needed).symm.trans choose)
      have arg := (ih _ _ _ _ _ call).2 legal ⟨post.1.2, trivial, trivial⟩
      have done := kept.trans (d := next₂) ⟨fun t ht h => (arg.2.1 t ht h).2,
        fun ctx ht hk h => (arg.2.2.1 ctx ht hk h).2, (arg.2.2.2 _ rfl).2⟩
      cases r₂ <;> cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
      · exact ⟨done, arg.1.2⟩
      · exact done
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg needed).symm.trans choose)).1
    exact ⟨kept, post.1.2⟩
  obtain ⟨_, more⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ choose
  rcases choice with ⟨live, av⟩ | ⟨err, stopped⟩
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok inner).1
    cases Result.ok_injective (MBody.evalWith_lift_ok wrap).1
    cases Result.ok_injective (MBody.evalWith_lift_ok tail).1
    cases err <;> worker_infer_loop_stop argPost
  obtain ⟨⟨_, extended⟩, ext, inner⟩ := bind_lift_ok inner
  have fixed := (WF.nbe.Engine.extend.teuc_wf t ev c _ _ _ _ argPost.2 ext).2
  have front := argPost.1.trans (d := extended)
    ⟨fun t ht h => (nbe.Engine.extend.phys_kept t _ _ _ _ ext ht h).2,
      fun ctx ht hk h => (nbe.Engine.extend.names_kept ctx _ _ _ _ ext ht hk h).2,
      (nbe.Engine.extend.key_kept _ _ _ _ _ ext rfl).2⟩
  obtain ⟨view, observe, inner⟩ := bind_lift_ok inner
  obtain ⟨packed, _, read, inner⟩ := bind_body_ok inner
  have facts : WorkerPacked extended body packed := by
    have legal := allReplies_suffix (more ▸ legal)
    let en := extended
    worker_packed_facts body
    exact facts
  obtain ⟨_, _, finish⟩ := bind_eq_ok (MBody.evalWith_lift_ok inner).1
  cases Result.ok_injective finish
  cases Result.ok_injective (MBody.evalWith_lift_ok wrap).1
  have recPost := (ih _ _ _ _ _ (MBody.evalWith_call_ok tail)).2 valid ⟨fixed, ready.2⟩
  exact ⟨fun t ht h hp _ hs =>
      let h' := front.1 t ht h
      recPost.2.1 t ht h' hp (facts.1 t ht h').2 hs,
    fun ctx ht hk h hp _ he =>
      let h' := front.2.1 ctx ht hk h
      recPost.2.2.1 ctx ht hk h' hp (facts.2 ctx ht hk h') he,
    fun k h => recPost.2.2.2 k (front.2.2.trans h)⟩

private noncomputable def workerProjectionParameters := worker_branch_body parameters

private theorem worker_projection_parameters (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.projection_type_loop0.index) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → L014InTEUC t ev c Engine.projection_type_loop0.index x →
        workerPhys Engine.projection_type_loop0.index x out ∧
        workerNames Engine.projection_type_loop0.index x out ∧ workerKey Engine.projection_type_loop0.index x out)
      (workerProjectionParameters x) := by
  intro calls ih q out rest run legal ready
  unfold workerProjectionParameters at run
  obtain ⟨s, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal (by
    refine ⟨trivial, ready.2.1, ?_⟩
    have h := ready.2.2
    iterate 49 (refine ⟨h.1, ?_⟩; have h := h.2)
    exact ⟨h, trivial, trivial, trivial, ready.2.1.2.1, ready.2.1.2.2.1⟩)
  have ret := (MBody.evalWith_lift_ok run).1
  have same : s = out := by cases s <;> exact Result.ok_injective ret
  subst out
  exact ⟨fun t ht h ident ty a b c d e f g i =>
      post.2.1 t ht h ident ty a b c d e f g i h.2.2.2.1 h.2.2.2.2.1,
    fun ctx ht hk h ident a b c d e f g i j l m o hn =>
      post.2.2.1 ctx ht hk h ident a b c d e f g i j l m o h.2.2.1 h.2.2.2.1 h.2.1 hn,
    fun k h a b c d e f g i => post.2.2.2 k h a b c d e f g i
      (congrArg Prod.fst h) (congrArg (fun x => x.2.2.1) h)⟩

private theorem Worker.Engine.projection_type_loop0 (own : Option InputId) (t : term.Terms)
    (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev)
    (x : In Engine.projection_type_loop0.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.projection_type_loop0.index x)
      (members Engine.projection_type_loop0.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.projection_type_loop0 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨iter, en, tail⟩
  rw [show members Engine.projection_type_loop0.index = Engine.projection_type_loop0.member from
    member_eq% Engine.projection_type_loop0.index] at run
  unfold Engine.projection_type_loop0.member at run
  obtain ⟨⟨item, _⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    exact worker_projection_parameters own t ev c (iter, en, tail) calls ih _ _ _ run legal ready
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨ready.2.1, trivial⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ ty _ _ _ _ _ _ _ _ => ⟨trivial, (post.2.1 t ht h ty).2⟩,
      fun ctx ht hk h _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨trivial, (post.2.2.1 ctx ht hk h).2⟩,
      fun k h _ _ _ _ _ _ _ _ => ⟨trivial, (post.2.2.2 k h).2⟩⟩
  rename_i piOpt
  cases piOpt
  case none =>
    obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact ⟨fun t ht h _ ty _ _ _ _ _ _ _ _ =>
        ⟨trivial, (nbe.Engine.projection_error.phys_kept t _ _ _ _ _ _ mk ht (post.2.1 t ht h ty).2).2⟩,
      fun ctx ht hk h _ _ _ _ _ _ _ _ _ _ _ _ _ hn =>
        ⟨trivial, (nbe.Engine.projection_error.names_kept ctx _ _ _ _ _ _ mk ht hk (post.2.2.1 ctx ht hk h).2 hn).2⟩,
      fun k h _ _ _ _ _ _ _ _ =>
        ⟨trivial, (nbe.Engine.projection_error.key_kept k _ _ _ _ _ _ mk (post.2.2.2 k h).2).2⟩⟩
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have body := step.2 legal ⟨post.1.2, trivial, trivial⟩
  have phys := fun t ht h ty =>
    let p := post.2.1 t ht h ty
    body.2.1 t ht p.2 (p.1 _ rfl)
  have names := fun ctx ht hk h => body.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2
  have key := fun k h => body.2.2.2 k (post.2.2.2 k h).2
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h _ ty _ _ _ _ _ _ _ _ => ⟨trivial, (phys t ht h ty).2⟩,
      fun ctx ht hk h _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨trivial, (names ctx ht hk h).2⟩,
      fun k h _ _ _ _ _ _ _ _ => ⟨trivial, (key k h).2⟩⟩
  obtain ⟨_, more⟩ := step.1
  have recPost := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (more ▸ legal))
    ⟨trivial, body.1.2, ready.2.2⟩
  exact ⟨fun t ht h ident ty => recPost.2.1 t ht (phys t ht h ty).2 ident (phys t ht h ty).1,
    fun ctx ht hk h => recPost.2.2.1 ctx ht hk (names ctx ht hk h).2,
    fun k h => recPost.2.2.2 k (key k h).2⟩

private noncomputable def workerFields := worker_branch_body fields
private noncomputable def workerFieldEnd := worker_branch_body fieldEnd

private abbrev FieldInput := In Engine.projection_type_loop0_loop0.index

private def fieldName (x : FieldInput) : U32 := x.2.2.2.2.1
private def fieldProp (x : FieldInput) : Bool := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def FieldKept (pi : nbe.Pi) (n : U32) (en next : nbe.Engine) : Prop :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t pi → KeepsPhys.keeps t next) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → n.val < ctx.count → KeepsNames.keeps ctx next) ∧
  (next.env, next.known, next.context, next.params, next.locals) =
    (en.env, en.known, en.context, en.params, en.locals)

private theorem FieldKept.trans {pi : nbe.Pi} {n : U32} {en first last : nbe.Engine}
    (a : FieldKept pi n en first) (b : ProjectKept n first last) : FieldKept pi n en last :=
  ⟨fun t ht h hp => b.1 t ht (a.1 t ht h hp),
    fun ctx ht hk h hn => b.2.1 ctx ht hk (a.2.1 ctx ht hk h hn) hn, b.2.2.trans a.2.2⟩

private theorem FieldKept.refl (pi : nbe.Pi) (n : U32) (en : nbe.Engine) : FieldKept pi n en en :=
  ⟨fun _ _ h _ => h, fun _ _ _ h _ => h, rfl⟩

private def FieldRoute {α : Type} (pi : nbe.Pi) (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (n : U32) (en : nbe.Engine) (route : (nbe.Engine × α) ⊕ WorkerInferAnswer) : Prop :=
  route.elim (fun p => FieldKept pi n en p.1 ∧ TEUCFrame.holds t ev c p.1)
    (fun p => FieldKept pi n en p.2)

set_option hygiene false in
local macro "worker_field_prop" : tactic => `(tactic| (
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
  have done := kept.trans (last := last)
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h _ => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  have ret := (MBody.evalWith_lift_ok run).1
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact done
  rename_i b
  cases b
  · obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact done.trans
      ⟨fun t ht h => (nbe.Engine.projection_error.phys_kept t _ _ _ _ _ _ mk ht h).2,
        fun ctx ht hk h hn => (nbe.Engine.projection_error.names_kept ctx _ _ _ _ _ _ mk ht hk h hn).2,
        (nbe.Engine.projection_error.key_kept _ _ _ _ _ _ _ mk rfl).2⟩
  cases Result.ok_injective ret
  exact ⟨done, post.1.2⟩))

private theorem worker_field_end (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : FieldInput) (pi : nbe.Pi) (v : nbe.V) (en : nbe.Engine) (fixed : TEUCFrame.holds t ev c en) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        FieldKept pi (fieldName x) en (out.elim Prod.snd Prod.snd))
      (workerFieldEnd x (.Ok v, en)) := by
  intro calls ih q out rest run legal
  unfold workerFieldEnd at run
  obtain ⟨choice, _, step, finish⟩ := MBody.evalWith_bind_ok run
  have post : FieldRoute pi t ev c (fieldName x) en choice := by
    have kept := FieldKept.refl pi (fieldName x) en
    by_cases prop : fieldProp x = true
    · have run := (evalWith_dite_pos prop).symm.trans step
      worker_field_prop
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg prop).symm.trans step)).1
    exact ⟨kept, fixed⟩
  have ret := (MBody.evalWith_lift_ok finish).1
  cases choice <;> cases Result.ok_injective ret
  · exact post.1
  · exact post

private theorem worker_fields (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : FieldInput) (iter : core.ops.range.Range U32) (f : U32)
    (pi : nbe.Pi) (uses : Bool) (en : nbe.Engine) (fixed : TEUCFrame.holds t ev c en) :
    MBodySpec (workerSpec own t ev c)
      (fun q route _ => AllReplies (LegalReply pureClosures own) q →
        route.elim (fun p => FieldKept pi (fieldName x) en p.1 ∧ TEUCFrame.holds t ev c p.1)
          (fun p => FieldKept pi (fieldName x) en p.2))
      (workerFields x (some f, iter) f pi (uses, en)) := by
  intro calls ih q route rest run legal
  unfold workerFields at run
  by_cases needed : uses = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg needed).symm.trans run)).1
    exact ⟨FieldKept.refl pi _ en, fixed⟩
  obtain ⟨choice, _, check, run⟩ := MBody.evalWith_bind_ok ((evalWith_dite_pos needed).symm.trans run)
  have post : FieldRoute pi t ev c (fieldName x) en choice := by
    by_cases prop : fieldProp x = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg prop).symm.trans check)).1
      exact ⟨FieldKept.refl pi _ en, fixed⟩
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_pos prop).symm.trans check)
    have step := ih _ _ _ _ _ call
    have post := step.2 legal ⟨fixed, trivial⟩
    have kept : FieldKept pi (fieldName x) en next := ⟨fun t ht h hp => (post.2.1 t ht h hp).2,
      fun ctx ht hk h _ => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact kept
    obtain ⟨_, cut⟩ := step.1
    have legal := allReplies_suffix (cut ▸ legal)
    have fixed := post.1.2
    worker_field_prop
  obtain ⟨res, _, proj, done⟩ := MBody.evalWith_bind_ok run
  have ret := (MBody.evalWith_lift_ok done).1
  cases choice
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok proj).1
    cases Result.ok_injective ret
    exact post
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ check
  obtain ⟨⟨r, last⟩, _, call, proj⟩ := bind_call_ok proj
  have final := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ⟨post.2, trivial, trivial, trivial⟩
  have kept : FieldKept pi (fieldName x) en last := post.1.trans
    ⟨fun t ht h => (final.2.1 t ht h).2, fun ctx ht hk h hn => (final.2.2.1 ctx ht hk h hn).2,
      (final.2.2.2 _ rfl).2⟩
  cases r <;> cases Result.ok_injective (MBody.evalWith_lift_ok proj).1 <;> cases Result.ok_injective ret
  · exact ⟨kept, final.1.2⟩
  · exact kept

set_option hygiene false in
local macro "return_field_frame" : tactic => `(tactic| (
  exact ⟨fun t ht h _ ty _ _ _ _ _ _ _ _ _ _ => ⟨trivial, phys t ht h ty⟩,
    fun ctx ht hk h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn => ⟨trivial, names ctx ht hk h hn⟩,
    fun k h _ _ _ _ _ _ _ _ _ _ => ⟨trivial, key k h⟩⟩))

set_option hygiene false in
local macro "field_pi_enter" : tactic => `(tactic| (
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨ready.2.1, trivial⟩
  have phys := fun t ht h ty => (post.2.1 t ht h ty).2
  have names := fun ctx ht hk h (_ : (fieldName x).val < ctx.count) => (post.2.2.1 ctx ht hk h).2
  have key := fun k h => (post.2.2.2 k h).2
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    return_field_frame
  rename_i opt
  cases opt
  case none =>
    obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    have phys := fun t ht h ty => (nbe.Engine.projection_error.phys_kept t _ _ _ _ _ _ mk ht (phys t ht h ty)).2
    have names := fun ctx ht hk h hn => (nbe.Engine.projection_error.names_kept ctx _ _ _ _ _ _ mk ht hk
      (names ctx ht hk h hn) hn).2
    have key := fun k h => (nbe.Engine.projection_error.key_kept k _ _ _ _ _ _ mk (key k h)).2
    return_field_frame
  rename_i pi
  have bound := fun t ht h ty => (post.2.1 t ht h ty).1 pi rfl
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2))

private noncomputable def workerFieldLast := worker_branch_body fieldLast

private theorem worker_field_last (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : FieldInput) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.projection_type_loop0_loop0.index x →
        workerPhys Engine.projection_type_loop0_loop0.index x out ∧
        workerNames Engine.projection_type_loop0_loop0.index x out ∧ workerKey Engine.projection_type_loop0_loop0.index x out)
      (workerFieldLast x) := by
  intro calls ih q out rest run legal ready
  unfold workerFieldLast at run
  field_pi_enter
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have domain := step.2 legal ⟨fixed, trivial⟩
  have phys := fun t ht h ty => (domain.2.1 t ht (phys t ht h ty) (bound t ht h ty)).2
  have names := fun ctx ht hk h hn => (domain.2.2.1 ctx ht hk (names ctx ht hk h hn)).2
  have key := fun k h => (domain.2.2.2 k (key k h)).2
  obtain ⟨res, _, route, run⟩ := MBody.evalWith_bind_ok run
  have ret := (MBody.evalWith_lift_ok run).1
  have same : res = out := by cases res <;> exact Result.ok_injective ret
  subst out
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok route).1
    return_field_frame
  rename_i v
  obtain ⟨_, cut⟩ := step.1
  have final := worker_field_end own t ev c x pi v next domain.1.2 calls ih _ _ _ route
    (allReplies_suffix (cut ▸ legal))
  have phys := fun t ht h ty => final.1 t ht (phys t ht h ty) (bound t ht h ty)
  have names := fun ctx ht hk h hn => final.2.1 ctx ht hk (names ctx ht hk h hn) hn
  have key := fun k h => final.2.2.trans (key k h)
  rcases res with ⟨r, _⟩ | _
  · cases r <;> return_field_frame
  · return_field_frame

private noncomputable def workerFieldPi := worker_branch_body fieldPi

private def fieldTy (x : FieldInput) : nbe.Ty := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private noncomputable def workerFieldApply := worker_branch_body fieldApply

private theorem worker_field_apply (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : FieldInput)
    (pi : nbe.Pi) (next : nbe.Engine) (live : nbe.Engine) (iter : core.ops.range.Range U32) (val : nbe.V)
    (guardPost : FieldKept pi (fieldName x) next live ∧ TEUCFrame.holds t ev c live)
    (post : workerPhys Engine.ty_pi.index (x.2.1, fieldTy x) (.Ok (some pi), next) ∧
      workerNames Engine.ty_pi.index (x.2.1, fieldTy x) (.Ok (some pi), next) ∧
      workerKey Engine.ty_pi.index (x.2.1, fieldTy x) (.Ok (some pi), next)) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.projection_type_loop0_loop0.index x →
        workerPhys Engine.projection_type_loop0_loop0.index x out ∧
        workerNames Engine.projection_type_loop0_loop0.index x out ∧ workerKey Engine.projection_type_loop0_loop0.index x out)
      (workerFieldApply x pi (.inl (live, iter, val))) := by
  intro calls ih q out rest run legal ready
  unfold workerFieldApply at run
  have phys := fun t ht h ty => (post.1 t ht h ty).2
  have bound := fun t ht h ty => (post.1 t ht h ty).1 pi rfl
  have names := fun ctx ht hk h (_ : (fieldName x).val < ctx.count) => (post.2.1 ctx ht hk h).2
  have key := fun k h => (post.2.2 k h).2
  obtain ⟨res, _, applyRun, done⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨r, last⟩, _, call, applyRun⟩ := bind_call_ok applyRun
  have step := ih _ _ _ _ _ call
  have body := step.2 legal ⟨guardPost.2, trivial, trivial⟩
  have saved := fun t ht h ty =>
    let hp := bound t ht h ty
    body.2.1 t ht (guardPost.1.1 t ht (phys t ht h ty) hp) hp
  have phys := fun t ht h ty => (saved t ht h ty).2
  have names := fun ctx ht hk h hn =>
    (body.2.2.1 ctx ht hk (guardPost.1.2.1 ctx ht hk (names ctx ht hk h hn) hn)).2
  have key := fun k h => (body.2.2.2 k (guardPost.1.2.2.trans (key k h))).2
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok applyRun
  cases r <;> cases Result.ok_injective ret
  case Err.refl =>
    cases Result.ok_injective (MBody.evalWith_lift_ok done).1
    return_field_frame
  obtain ⟨_, cut⟩ := step.1
  dsimp only at done
  have recPost := (ih _ _ _ _ _ (MBody.evalWith_call_ok done)).2 (allReplies_suffix (cut ▸ legal))
    ⟨trivial, body.1.2, ready.2.2⟩
  exact ⟨fun t ht h ident ty => recPost.2.1 t ht (phys t ht h ty) ident (saved t ht h ty).1,
    fun ctx ht hk h ident a b c d e f g i j l m o p q r hn =>
      recPost.2.2.1 ctx ht hk (names ctx ht hk h hn) ident a b c d e f g i j l m o p q r hn,
    fun k h => recPost.2.2.2 k (key k h)⟩

private theorem worker_field_pi (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : FieldInput)
    (iter : core.ops.range.Range U32) (f : U32) (pi : nbe.Pi) (first : nbe.Engine)
    (post : L014OutTEUC t ev c Engine.ty_pi.index (.Ok (some pi), first) ∧
      workerPhys Engine.ty_pi.index (x.2.1, fieldTy x) (.Ok (some pi), first) ∧
      workerNames Engine.ty_pi.index (x.2.1, fieldTy x) (.Ok (some pi), first) ∧
      workerKey Engine.ty_pi.index (x.2.1, fieldTy x) (.Ok (some pi), first)) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.projection_type_loop0_loop0.index x →
        workerPhys Engine.projection_type_loop0_loop0.index x out ∧
        workerNames Engine.projection_type_loop0_loop0.index x out ∧ workerKey Engine.projection_type_loop0_loop0.index x out)
      (workerFieldPi x (some f, iter) f (.Ok (some pi), first) pi) := by
  intro calls ih q out rest run legal ready
  unfold workerFieldPi at run
  have fixed := post.1.2
  have phys := fun t ht h ty => (post.2.1 t ht h ty).2
  have bound := fun t ht h ty => (post.2.1 t ht h ty).1 pi rfl
  have key := fun k h => (post.2.2.2 k h).2
  obtain ⟨⟨uses, next⟩, _, binder, run⟩ := bind_body_ok run
  have src := Ext.pi_uses_binder_src (evalTransferWF_of_teuc hst fixed) legal binder
  have phys := fun t ht h ty => (nbe.Engine.pi_uses_binder.phys_kept t _ _ _ src ht (phys t ht h ty) (bound t ht h ty)).2
  have key := fun k h => (nbe.Engine.pi_uses_binder.key_kept k _ _ _ src (key k h)).2
  have fixed := (WF.nbe.Engine.pi_uses_binder.teuc_wf t ev c _ _ _ fixed src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ binder
  have legal := allReplies_suffix (cut ▸ legal)
  have names := fun ctx ht hk h (_ : (fieldName x).val < ctx.count) =>
    (nbe.Engine.pi_uses_binder.names_kept ctx _ _ _ src ht hk (post.2.2.1 ctx ht hk h).2).2
  obtain ⟨route, _, guardRun, run⟩ := MBody.evalWith_bind_ok run
  have guardPost := worker_fields own t ev c x iter f pi uses next fixed calls ih _ _ _ guardRun legal
  rcases route with ⟨live, iter₂, val⟩ | ⟨err, stopped⟩
  case inr =>
    obtain ⟨res, _, applyRun, done⟩ := MBody.evalWith_bind_ok run
    cases Result.ok_injective (MBody.evalWith_lift_ok applyRun).1
    cases Result.ok_injective (MBody.evalWith_lift_ok done).1
    have phys := fun t ht h ty => guardPost.1 t ht (phys t ht h ty) (bound t ht h ty)
    have names := fun ctx ht hk h hn => guardPost.2.1 ctx ht hk (names ctx ht hk h hn) hn
    have key := fun k h => guardPost.2.2.trans (key k h)
    cases err <;> return_field_frame
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ guardRun
  have legal := allReplies_suffix (cut ▸ legal)
  exact worker_field_apply own t ev c x pi next live iter₂ val guardPost
    ⟨fun t ht h ty => ⟨(post.2.1 t ht h ty).1, phys t ht h ty⟩,
      fun ctx ht hk h => ⟨(post.2.2.1 ctx ht hk h).1,
        (nbe.Engine.pi_uses_binder.names_kept ctx _ _ _ src ht hk (post.2.2.1 ctx ht hk h).2).2⟩,
      fun k h => ⟨trivial, key k h⟩⟩ calls ih _ _ _ run legal ready

private theorem Worker.Engine.projection_type_loop0_loop0 (own : Option InputId) (t : term.Terms)
    (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : FieldInput) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.projection_type_loop0_loop0.index x)
      (members Engine.projection_type_loop0_loop0.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.projection_type_loop0_loop0 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.projection_type_loop0_loop0.index = Engine.projection_type_loop0_loop0.member from
    member_eq% Engine.projection_type_loop0_loop0.index] at run
  unfold Engine.projection_type_loop0_loop0.member at run
  obtain ⟨⟨item, iter⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none => exact worker_field_last own t ev c x calls ih _ _ _ run legal ready
  rename_i f _
  field_pi_enter
  exact worker_field_pi own t ev c hst x iter f pi first post
    calls ih _ _ _ run legal ready

private noncomputable def workerProjectionResume := worker_branch_body projectionType

private theorem worker_projection_resume (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.projection_type.index)
    (first : nbe.Engine) (val : nbe.V) (sp sn : U32) (ls : nbe.List) (info : nbe.Engine × env.Decl)
    (front : WorkerKept first info.1) (initial : TEUCFrame.holds t ev c first)
    (fixed : TEUCFrame.holds t ev c info.1) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → ProjectKept x.2.2.2.1 first out.2)
      (workerProjectionResume x (.Ok val, first) val sp sn ls (.inl info)) := by
  intro calls ih q out rest run legal
  unfold workerProjectionResume at run
  rcases x with ⟨en, s, st, n, i, ck⟩
  cases kind : info.2.kind <;> dsimp only at run <;> rw [kind] at run
  case Inductive params indices ctors b b1 ix v result last =>
    by_cases indexed : (indices != 0#usize) = true
    · replace run := (evalWith_dite_pos indexed).symm.trans run
      worker_project_stop front
    replace run := (evalWith_dite_neg indexed).symm.trans run
    by_cases many : (ctors.len != 1#usize) = true
    · replace run := (evalWith_dite_pos many).symm.trans run
      worker_project_stop front
    replace run := (evalWith_dite_neg many).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨len, _, run⟩ := bind_lift_ok run
    by_cases bad : (len != params) = true
    · replace run := (evalWith_dite_pos bad).symm.trans run
      worker_project_stop front
    replace run := (evalWith_dite_neg bad).symm.trans run
    obtain ⟨route, mid, guardRun, run⟩ := MBody.evalWith_bind_ok run
    have guardPost : route.elim (fun p => WorkerKept first p.1 ∧ TEUCFrame.holds t ev c p.1)
        (fun p => WorkerKept first p.2) := by
      by_cases check : ck = true
      case neg =>
        cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)).1
        exact ⟨front, fixed⟩
      obtain ⟨zero, _, level, guardRun⟩ := bind_body_ok ((evalWith_dite_pos check).symm.trans guardRun)
      obtain ⟨_, cut⟩ := body_prefix _ _ level
      obtain ⟨choice, _, step, guardRun⟩ := MBody.evalWith_bind_ok guardRun
      have ret := (MBody.evalWith_lift_ok guardRun).1
      have same : choice = route := by cases choice <;> exact Result.ok_injective ret
      subst route
      by_cases prop : zero = true
      · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos prop).symm.trans step)).1
        exact ⟨front, fixed⟩
      obtain ⟨⟨r, next⟩, _, call, step⟩ := bind_call_ok ((evalWith_dite_neg prop).symm.trans step)
      have post := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ⟨fixed, trivial⟩
      have kept := front.trans (d := next) ⟨fun t ht h => (post.2.1 t ht h).2,
        fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
      cases r <;> cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      · exact ⟨kept, post.1.2⟩
      · exact kept
    obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ guardRun
    rcases route with ⟨live, prop⟩ | _
    case inr =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact WorkerKept.project guardPost
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have child := ih _ _ _ _ _ call
    have legal := allReplies_suffix (cut ▸ legal)
    have post := child.2 legal ⟨guardPost.2, trivial, trivial⟩
    have kept := guardPost.1.trans (d := next) ⟨fun t ht h => (post.2.1 t ht h).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact kept.project
    obtain ⟨_, cut⟩ := child.1
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨answer, _, loop, run⟩ := bind_call_ok run
    have tail := (ih _ _ _ _ _ loop).2 (allReplies_suffix (cut ▸ legal)) (by
      refine ⟨trivial, post.1.2, ?_⟩
      iterate 30 refine ⟨trivial, ?_⟩
      exact ⟨trivial, trivial, trivial, initial.2.1, initial.2.2.1,
        trivial, trivial, trivial, fixed.2.1, fixed.2.2.1,
        trivial, trivial, trivial, guardPost.2.2.1, guardPost.2.2.2.1,
        trivial, trivial, trivial, post.1.2.2.1, post.1.2.2.2.1⟩)
    have phys := fun t ht h =>
      let a := front.1 t ht h
      let b := guardPost.1.1 t ht h
      let d := kept.1 t ht h
      tail.2.1 t ht d (fun _ _ => trivial) trivial h.2.2.2.1 h.2.2.2.2.1
        a.2.2.2.1 a.2.2.2.2.1 b.2.2.2.1 b.2.2.2.2.1 d.2.2.2.1 d.2.2.2.2.1
    have names := fun ctx ht hk h =>
      let a := front.2.1 ctx ht hk h
      let b := guardPost.1.2.1 ctx ht hk h
      let d := kept.2.1 ctx ht hk h
      tail.2.2.1 ctx ht hk d (fun _ _ => trivial) h.2.2.1 h.2.2.2.1 h.2.1
        a.2.2.1 a.2.2.2.1 a.2.1 b.2.2.1 b.2.2.2.1 b.2.1 d.2.2.1 d.2.2.2.1 d.2.1
    have key := tail.2.2.2 _ kept.2.2 rfl rfl
      (congrArg Prod.fst front.2.2) (congrArg (fun x => x.2.2.1) front.2.2)
      (congrArg Prod.fst guardPost.1.2.2) (congrArg (fun x => x.2.2.1) guardPost.1.2.2)
      (congrArg Prod.fst kept.2.2) (congrArg (fun x => x.2.2.1) kept.2.2)
    cases answer <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    all_goals exact ⟨fun t ht h => (phys t ht h).2, fun ctx ht hk h hn => (names ctx ht hk h hn).2, key.2⟩
  all_goals worker_project_stop front

set_option hygiene false in
local macro "worker_projection_flag " flag:term " from " branch:ident : tactic => `(tactic| (
  by_cases flagged : $flag = true
  · replace $branch := (evalWith_dite_pos flagged).symm.trans $branch
    by_cases allowed : first.unsafe_ = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos allowed).symm.trans $branch)).1
      rfl
    obtain ⟨_, _, step⟩ := bind_lift_ok ((evalWith_dite_neg allowed).symm.trans $branch)
    obtain ⟨_, _, _, step⟩ := bind_body_ok step
    have ret := (MBody.evalWith_lift_ok step).1
    iterate 4 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨fun t ht h => (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h
        (fun _ conv => failure_string_fact t conv)).2,
      fun ctx ht hk h => (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h
        (fun _ conv => names_from_string conv)).2,
      (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩
  cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg flagged).symm.trans $branch)).1
  rfl))

private theorem Worker.Engine.projection_type (own : Option InputId) (t : term.Terms)
    (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev)
    (x : In Engine.projection_type.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.projection_type.index x)
      (members Engine.projection_type.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.projection_type own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨en, s, st, n, i, ck⟩
  rw [show members Engine.projection_type.index = Engine.projection_type.member from
    member_eq% Engine.projection_type.index] at run
  unfold Engine.projection_type.member at run
  worker_projection_frame
  have kept := WorkerKept.refl en
  have fixed := ready.1
  worker_frame_child (exact kept.project)
  rename_i val _
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨value, _, run⟩ := bind_lift_ok run
  cases value with
  | Neutral head sp =>
    cases head with
    | Const sn ls cls =>
      by_cases mismatch : (sn != n) = true
      · replace run := (evalWith_dite_pos mismatch).symm.trans run
        worker_project_stop kept
      replace run := (evalWith_dite_neg mismatch).symm.trans run
      have initial := fixed
      worker_decl_read fixed with (exact (kept.trans found).project)
      obtain ⟨route, _, guardRun, run⟩ := MBody.evalWith_bind_ok run
      have guardPost : route.elim (fun p => p.1 = first) (fun p => WorkerKept first p.2) := by
        by_cases check : ck = true
        case neg =>
          cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans guardRun)).1
          rfl
        obtain ⟨choice, _, safety, guardRun⟩ := MBody.evalWith_bind_ok ((evalWith_dite_pos check).symm.trans guardRun)
        have checked : choice.elim (fun e => e = first) (fun p => WorkerKept first p.2) := by
          worker_projection_flag d.unsafe_ from safety
        cases choice
        case inr =>
          cases Result.ok_injective (MBody.evalWith_lift_ok guardRun).1
          exact checked
        rename_i e
        change e = first at checked
        subst e
        worker_projection_flag d.partial from guardRun
      obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ guardRun
      rcases route with ⟨live, decl⟩ | _
      case inr =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact ((kept.trans found).trans guardPost).project
      change live = first at guardPost
      subst live
      exact kept.thenProject (worker_projection_resume own t ev c (en, s, st, n, i, ck)
        next val sp sn ls (first, decl) found initial fixed calls ih _ _ _ run (allReplies_suffix (cut ▸ legal)))
    | _ => worker_project_stop kept
  | _ => worker_project_stop kept

set_option hygiene false in
local macro "worker_conversion_prefix" : tactic => `(tactic| (
  suffices kept : WorkerKept en out.2.2.2 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> trivial, trivial, trivial, kept.1 t ht h⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> trivial, trivial, trivial, kept.2.1 ctx ht hk h⟩,
      fun k h => ⟨trivial, trivial, trivial, kept.2.2.trans h⟩⟩
  have kept := WorkerKept.refl en
  worker_stop_if_true
  have ready := ready.2.2
  worker_same_closure
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases over : depth ≥ next.depth_limit
  · obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok ((evalWith_dite_pos over).symm.trans run)).1
    cases Result.ok_injective ret
    exact kept.trans ⟨fun t ht h => (nbe.Engine.fail_depth_limit.phys_kept t _ _ failRun ht h).2,
      fun ctx ht hk h => (nbe.Engine.fail_depth_limit.names_kept ctx _ _ failRun ht hk h).2,
      (nbe.Engine.fail_depth_limit.key_kept _ _ _ failRun rfl).2⟩
  replace run := (evalWith_dite_neg over).symm.trans run
  iterate 2 worker_frame_child (exact kept)))

set_option hygiene false in
local macro "worker_conversion_domains" : tactic => `(tactic| (
  obtain ⟨ne, _, run⟩ := bind_lift_ok run
  obtain ⟨route, _, branch, run⟩ := MBody.evalWith_bind_ok run
  have domain : route.elim (fun p => WorkerKept en p ∧ TEUCFrame.holds t ev c p)
      (fun p => WorkerKept en p.2.2.2) := by
    by_cases different : ne = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg different).symm.trans branch)).1
      exact ⟨kept, fixed⟩
    obtain ⟨⟨r, first⟩, _, call, branch⟩ := bind_call_ok ((evalWith_dite_pos different).symm.trans branch)
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
    have front := kept.trans (d := first) ⟨fun t ht h => (post.2.1 t ht h).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
    have ret := (MBody.evalWith_lift_ok branch).1
    cases r
    case Err =>
      cases Result.ok_injective ret
      exact front
    rename_i equal
    cases equal <;> cases Result.ok_injective ret
    · exact front
    · exact ⟨front, post.1.2⟩
  cases route
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact domain
  rename_i current
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ branch
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed : TEUCFrame.holds t ev c current := domain.2
  have kept : WorkerKept en current := domain.1))

set_option hygiene false in
local macro "worker_conversion_recur " step:term : tactic => `(tactic| (
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok $step)).2 legal ⟨trivial, trivial, fixed, trivial⟩
  exact kept.trans ⟨fun t ht h => (tail.2.1 t ht h).2.2.2,
    fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2.2.2, (tail.2.2.2 _ rfl).2.2.2⟩))

set_option hygiene false in
local macro "worker_conversion_exit " step:term : tactic => `(tactic| (
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok $step
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
    (post.2.2.2 _ rfl).2⟩))

private noncomputable def workerLambdaLoop := worker_branch_body lambdaLoop
private noncomputable def workerPiLoop := worker_branch_body piLoop

private theorem worker_lambda_loop (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (left right : nbe.V) (en : nbe.Engine) (base : U32)
    (val : nbe.V) (current : nbe.Engine) (fixed : TEUCFrame.holds t ev c current)
    (kept : WorkerKept en current) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → WorkerKept en out.2.2.2)
      (workerLambdaLoop (left, right, en, base) val current) := by
  intro calls ih q out rest run legal
  unfold workerLambdaLoop at run
  obtain ⟨⟨arg, fresh⟩, make, run⟩ := bind_lift_ok run
  have freshReady := (WF.nbe.Engine.fresh.teuc_wf t ev c _ _ _ _ fixed make).2
  have kept : WorkerKept en fresh := kept.trans
    ⟨fun t ht h => (nbe.Engine.fresh.phys_kept t _ _ _ _ make ht h).2,
      fun ctx ht hk h => (nbe.Engine.fresh.names_kept ctx _ _ _ _ make ht hk h).2,
      (nbe.Engine.fresh.key_kept _ _ _ _ _ make rfl).2⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  have fixed := freshReady
  iterate 2 worker_frame_child (exact kept)
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨both, _, run⟩ := bind_lift_ok run
  by_cases lambdas : both = true
  · worker_conversion_recur ((evalWith_dite_pos lambdas).symm.trans run)
  replace run := (evalWith_dite_neg lambdas).symm.trans run
  worker_conversion_exit run

private theorem Worker.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
    (own : Option InputId) (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (hst : StaticTransferWF t ev) (x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x)
      (members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨left, right, en, base⟩
  rw [show members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index =
    Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member from member_eq% Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index] at run
  unfold Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member at run
  worker_conversion_prefix
  worker_conversion_domains
  exact worker_lambda_loop own t ev c left right en base _ current fixed kept calls ih _ _ _ run legal

set_option hygiene false in
local macro "worker_unused_binder " step:term : tactic => `(tactic| (
  obtain ⟨⟨unused, first⟩, _, check, run⟩ := bind_body_ok $step
  have src := Ext.binds_unused_src (evalTransferWF_of_teuc hst fixed) legal check
  have kept : WorkerKept en first := kept.trans
    ⟨fun t ht h => (nbe.Engine.binds_unused.phys_kept t _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.binds_unused.names_kept ctx _ _ _ src ht hk h).2,
      (nbe.Engine.binds_unused.key_kept _ _ _ _ src rfl).2⟩
  have fixed := (WF.nbe.Engine.binds_unused.teuc_wf t ev c _ _ _ fixed src).2))

private theorem worker_pi_loop (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (left right : nbe.V) (en : nbe.Engine) (base : U32)
    (val : nbe.V) (current : nbe.Engine) (fixed : TEUCFrame.holds t ev c current)
    (kept : WorkerKept en current) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → WorkerKept en out.2.2.2)
      (workerPiLoop (left, right, en, base) val current) := by
  intro calls ih q out rest run legal
  unfold workerPiLoop at run
  worker_unused_binder run
  obtain ⟨_, cut⟩ := body_prefix _ _ check
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨selection, _, choose, run⟩ := MBody.evalWith_bind_ok run
  have post : WorkerKept en (selection.elim id Prod.fst) ∧ TEUCFrame.holds t ev c (selection.elim id Prod.fst) := by
    by_cases skip : unused = true
    case neg =>
      cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg skip).symm.trans choose)).1
      exact ⟨kept, fixed⟩
    worker_unused_binder ((evalWith_dite_pos skip).symm.trans choose)
    cases unused <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1 <;> exact ⟨kept, fixed⟩
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ choose
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨bound, arg⟩, make, run⟩ := bind_lift_ok run
  have live : WorkerKept en bound ∧ TEUCFrame.holds t ev c bound := by
    rcases selection with engine | ⟨_, _⟩
    case inr =>
      cases Result.ok_injective make
      exact post
    obtain ⟨⟨_, fresh⟩, mk, make⟩ := bind_eq_ok make
    obtain ⟨_, _, make⟩ := bind_eq_ok make
    cases Result.ok_injective make
    have front := post.1.trans (d := fresh)
      ⟨fun t ht h => (nbe.Engine.fresh.phys_kept t _ _ _ _ mk ht h).2,
        fun ctx ht hk h => (nbe.Engine.fresh.names_kept ctx _ _ _ _ mk ht hk h).2,
        (nbe.Engine.fresh.key_kept _ _ _ _ _ mk rfl).2⟩
    exact ⟨front, (WF.nbe.Engine.fresh.teuc_wf t ev c _ _ _ _ post.2 mk).2⟩
  have kept := live.1
  have fixed := live.2
  iterate 2 worker_frame_child (exact kept)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pi, _, run⟩ := bind_lift_ok run
  by_cases leftPi : pi = true
  · obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_pos leftPi).symm.trans run)
    obtain ⟨pi', _, run⟩ := bind_lift_ok run
    by_cases rightPi : pi' = true
    · worker_conversion_recur ((evalWith_dite_pos rightPi).symm.trans run)
    worker_conversion_exit ((evalWith_dite_neg rightPi).symm.trans run)
  worker_conversion_exit ((evalWith_dite_neg leftPi).symm.trans run)

private theorem Worker.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
    (own : Option InputId) (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (hst : StaticTransferWF t ev) (x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x)
      (members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨left, right, en, base⟩
  rw [show members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index =
    Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member from member_eq% Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index] at run
  unfold Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.member at run
  worker_conversion_prefix
  worker_conversion_domains
  exact worker_pi_loop own t ev c hst left right en base _ current fixed kept calls ih _ _ _ run legal

private noncomputable def workerSpineCheck := worker_branch_body spineCheck
private abbrev SpineLoopInput := In Engine.spine_type_loop.index

private def SpineChecked (pi : nbe.Pi) (head : nbe.Head) (en next : nbe.Engine) : Prop :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t pi → KeepsPhys.keeps t next) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx head → KeepsNames.keeps ctx next) ∧
  (next.env, next.known, next.context, next.params, next.locals) =
    (en.env, en.known, en.context, en.params, en.locals)

set_option hygiene false in
local macro "spine_diagnostic " extra:num : tactic => `(tactic| (
  iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  obtain ⟨⟨_, _⟩, applyHead, ret⟩ := bind_eq_ok ret
  iterate $extra obtain ⟨_, msg, ret⟩ := bind_eq_ok ret
  obtain ⟨⟨_, _⟩, diag, ret⟩ := bind_eq_ok ret
  have phys := fun t ht h hp =>
    (nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ diag ht
      (nbe.Engine.neutral_apply_slice.phys_kept t _ _ _ _ _ applyHead ht (phys t ht h hp)).2
      (by first | exact trivial | exact ⟨trivial, error_str_fact t msg⟩)).2
  have names := fun ctx ht hk h hh =>
    (nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ diag ht hk
      (nbe.Engine.neutral_apply_slice.names_kept ctx _ _ _ _ _ applyHead ht hk (names ctx ht hk h) hh).2 trivial).2
  have key := fun k h => (nbe.diagnostic.Engine.diagnostic'.key_kept k _ _ _ diag
    (nbe.Engine.neutral_apply_slice.key_kept k _ _ _ _ _ applyHead (key k h)).2).2))

private theorem worker_spine_check (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : SpineLoopInput) (iter : core.ops.range.Range Usize) (pos : Usize)
    (a : nbe.V) (pi : nbe.Pi) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        out.elim (fun p => SpineChecked pi x.2.2.1 en p.1 ∧ TEUCFrame.holds t ev c p.1 ∧ p.2.2 = pi)
          (fun p => SpineChecked pi x.2.2.1 en p.2))
      (workerSpineCheck x (some pos, iter) pos a (.Ok (some pi), en) pi) := by
  intro calls ih q out rest run legal fixed
  unfold workerSpineCheck at run
  by_cases check : x.2.2.2.2.1 = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)).1
    exact ⟨⟨fun _ _ h _ => h, fun _ _ _ h _ => h, rfl⟩, fixed, rfl⟩
  replace run := (evalWith_dite_pos check).symm.trans run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨fixed, trivial⟩
  have phys := fun t ht h hp => (post.2.1 t ht h hp).2
  have names := fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2
  have key := fun k h => (post.2.2.2 k h).2
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨phys, fun ctx ht hk h _ => names ctx ht hk h, key _ rfl⟩
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2
  let en := first
  have kept := WorkerKept.refl en
  worker_frame_child (exact ⟨fun t ht h hp => kept.1 t ht (phys t ht h hp),
    fun ctx ht hk h _ => kept.2.1 ctx ht hk (names ctx ht hk h), kept.2.2.trans (key _ rfl)⟩)
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
  have phys := fun t ht h hp => (post.2.1 t ht (kept.1 t ht (phys t ht h hp))).2
  have names := fun ctx ht hk h => (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk (names ctx ht hk h))).2
  have key := fun k h => (post.2.2.2 k (kept.2.2.trans (key k h))).2
  obtain ⟨_, ret, done⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases r
  case Err =>
    cases Result.ok_injective ret
    cases Result.ok_injective done
    exact ⟨phys, fun ctx ht hk h _ => names ctx ht hk h, key _ rfl⟩
  rename_i b
  cases b
  · spine_diagnostic 0
    cases Result.ok_injective ret
    cases Result.ok_injective done
    exact ⟨phys, names, key _ rfl⟩
  cases Result.ok_injective ret
  cases Result.ok_injective done
  exact ⟨⟨phys, fun ctx ht hk h _ => names ctx ht hk h, key _ rfl⟩, post.1.2, rfl⟩

set_option hygiene false in
local macro "return_spine_frame" : tactic => `(tactic| (
  exact ⟨fun t ht h ty _ _ => ⟨trivial, phys t ht h ty⟩,
    fun ctx ht hk h hh _ _ _ _ => ⟨trivial, names ctx ht hk h hh⟩,
    fun k h _ _ _ _ => ⟨trivial, key k h⟩⟩))

private theorem Worker.Engine.spine_type_loop (own : Option InputId) (t : term.Terms)
    (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : SpineLoopInput) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.spine_type_loop.index x)
      (members Engine.spine_type_loop.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.spine_type_loop own t ev c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.spine_type_loop.index = Engine.spine_type_loop.member from
    member_eq% Engine.spine_type_loop.index] at run
  unfold Engine.spine_type_loop.member at run
  obtain ⟨⟨item, iter⟩, _, run⟩ := bind_lift_ok run
  cases item
  case none =>
    obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.2.1, trivial⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h ty _ _ => post.2.1 t ht h ty, fun ctx ht hk h _ _ _ _ _ => post.2.2.1 ctx ht hk h,
      fun k h _ _ _ _ => post.2.2.2 k h⟩
  rename_i pos _
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨a, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have step := ih _ _ _ _ _ call
  have post := step.2 legal ⟨ready.2.1, trivial⟩
  have phys := fun t ht h ty => (post.2.1 t ht h ty).2
  have names := fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2
  have key := fun k h => (post.2.2.2 k h).2
  obtain ⟨route, _, branch, done⟩ := MBody.evalWith_bind_ok run
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
    cases Result.ok_injective (MBody.evalWith_lift_ok done).1
    have names := fun ctx ht hk h (_ : KeepsNames.keeps ctx x.2.2.1) => names ctx ht hk h
    return_spine_frame
  rename_i opt
  cases opt
  case none =>
    have ret := (MBody.evalWith_lift_ok branch).1
    spine_diagnostic 1
    cases Result.ok_injective ret
    cases Result.ok_injective (MBody.evalWith_lift_ok done).1
    return_spine_frame
  rename_i pi
  obtain ⟨_, cut⟩ := step.1
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨choice, _, guardRun, run⟩ := MBody.evalWith_bind_ok branch
  have guardPost := worker_spine_check own t ev c x iter pos a pi first calls ih _ _ _ guardRun legal post.1.2
  rcases choice with ⟨live, nextIter, pi'⟩ | ⟨err, stopped⟩
  case inr =>
    obtain ⟨_, _, applyRun, finish⟩ := MBody.evalWith_bind_ok run
    cases Result.ok_injective (MBody.evalWith_lift_ok applyRun).1
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    cases Result.ok_injective (MBody.evalWith_lift_ok done).1
    have phys := fun t ht h ty => guardPost.1 t ht (phys t ht h ty) ((post.2.1 t ht h ty).1 pi rfl)
    have names := fun ctx ht hk h hh => guardPost.2.1 ctx ht hk (names ctx ht hk h) hh
    have key := fun k h => guardPost.2.2.trans (key k h)
    cases err <;> return_spine_frame
  obtain ⟨kept, fixed, eq⟩ := guardPost
  change pi' = pi at eq
  subst pi'
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ guardRun
  have legal := allReplies_suffix (cut ▸ legal)
  as_aux_lemma =>
    obtain ⟨res, _, applyRun, finish⟩ := MBody.evalWith_bind_ok run
    obtain ⟨⟨r, last⟩, _, call, applyRun⟩ := bind_call_ok applyRun
    have step := ih _ _ _ _ _ call
    have body := step.2 legal ⟨fixed, trivial, trivial⟩
    have saved := fun t ht h ty =>
      let hp := (post.2.1 t ht h ty).1 pi rfl
      body.2.1 t ht (kept.1 t ht (post.2.1 t ht h ty).2 hp) hp
    have phys := fun t ht h ty => (saved t ht h ty).2
    have names := fun ctx ht hk h hh =>
      (body.2.2.1 ctx ht hk (kept.2.1 ctx ht hk (post.2.2.1 ctx ht hk h).2 hh)).2
    have key := fun k h => (body.2.2.2 k (kept.2.2.trans (post.2.2.2 k h).2)).2
    obtain ⟨_, rfl⟩ := MBody.evalWith_lift_ok finish
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok applyRun
    cases r <;> cases Result.ok_injective ret <;> cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    case Err.refl.refl =>
      cases Result.ok_injective (MBody.evalWith_lift_ok done).1
      return_spine_frame
    obtain ⟨_, cut⟩ := step.1
    dsimp only at done
    have recPost := (ih _ _ _ _ _ (MBody.evalWith_call_ok done)).2 (allReplies_suffix (cut ▸ legal))
      ⟨trivial, body.1.2, ready.2.2⟩
    exact ⟨fun t ht h ty => recPost.2.1 t ht (phys t ht h ty) (saved t ht h ty).1,
      fun ctx ht hk h hh => recPost.2.2.1 ctx ht hk (names ctx ht hk h hh) hh,
      fun k h => recPost.2.2.2 k (key k h)⟩

set_option hygiene false in
local macro "worker_checked_domain" : tactic => `(tactic| (
  worker_frame_child (exact kept)
  obtain ⟨⟨r, checked⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨fixed, trivial, trivial, trivial⟩
  have kept : WorkerKept en checked :=
    ⟨fun t ht h => (post.2.1 t ht (kept.1 t ht h) (nbe.View.val.phys_kept t _ _ _ seen ht
        (nbe.Engine.view.phys_kept t en view observe ht h)).1).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h)).2,
      (post.2.2.2 _ kept.2.2).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kept
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2
  worker_frame_child (exact kept)))

set_option hygiene false in
local macro "worker_checked_imax" : tactic => `(tactic| (
  worker_checked_binder
  obtain ⟨_, cut⟩ := member_prefix (fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1) _ _ underRun
  obtain ⟨⟨_, _⟩, _, imaxRun, run⟩ := bind_body_ok run
  have up := Ext.universes_imax_src (evalTransferWF_of_teuc hst ended.2) (allReplies_suffix (cut ▸ legal)) imaxRun
  obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  refine ⟨fun t ht h => (nbe.Engine.sort.phys_kept t _ _ _ mk ht (ended.1.1 t ht h)).2, ?_,
    (nbe.Engine.sort.key_kept _ _ _ _ mk ended.1.2.2).2⟩
  intro ctx ht hk h
  obtain ⟨ht', env, packed, extra, ⟨levels, slots⟩, fail⟩ := ended.1.2.1 ctx ht hk h
  have newer := (term.Universes.imax.names_kept ctx _ _ _ _ up ht hk levels).2
  exact (nbe.Engine.sort.names_kept ctx _ _ _ mk ht hk ⟨ht', env, packed, extra, ⟨newer, slots⟩, fail⟩).2))

private noncomputable def workerCheckedNode := worker_branch_body checkedNode

private theorem worker_checked_Lam (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (en : nbe.Engine) (v : nbe.V)
    (d : U32) (env₁ : nbe.EnvId) (b : U32) (view : nbe.View)
    (observe : en.view = .ok view) (seen : view.val v = .ok (.Lam d env₁ b)) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en → WorkerKept en out.2) (workerCheckedNode (v, en) (.Lam d env₁ b)) := by
  intro calls ih q out rest run legal fixed
  unfold workerCheckedNode at run
  have kept := WorkerKept.refl en
  worker_checked_domain
  worker_checked_binder
  obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  refine ⟨?_, fun ctx ht hk h =>
    (nbe.Engine.push.names_kept ctx _ _ _ mk ht hk (ended.1.2.1 ctx ht hk h) trivial).2,
    (nbe.Engine.push.key_kept _ _ _ _ mk ended.1.2.2).2⟩
  intro t ht h
  have hv := nbe.Engine.view.phys_kept t en view observe ht h
  have lam := nbe.View.val.phys_kept t _ _ _ seen ht hv
  exact (nbe.Engine.push.phys_kept t _ _ _ mk ht (ended.1.1 t ht h) lam.2).2

private theorem worker_checked_Pi (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (en : nbe.Engine) (v : nbe.V)
    (d : U32) (env₁ : nbe.EnvId) (b : U32) (view : nbe.View)
    (observe : en.view = .ok view) (seen : view.val v = .ok (.Pi d env₁ b)) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en → WorkerKept en out.2) (workerCheckedNode (v, en) (.Pi d env₁ b)) := by
  intro calls ih q out rest run legal fixed
  unfold workerCheckedNode at run
  have kept := WorkerKept.refl en
  worker_checked_domain
  worker_checked_imax

private theorem worker_checked_LamType (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (en : nbe.Engine) (v : nbe.V)
    (dom : nbe.V) (env₁ : nbe.EnvId) (b : U32) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        TEUCFrame.holds t ev c en → WorkerKept en out.2) (workerCheckedNode (v, en) (.LamType dom env₁ b)) := by
  intro calls ih q out rest run legal fixed
  unfold workerCheckedNode at run
  have kept := WorkerKept.refl en
  iterate 2 worker_frame_child (exact kept)
  worker_checked_imax

private theorem Worker.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once
    (own : Option InputId) (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (hst : StaticTransferWF t ev) (x : In Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index) :
    MBodySpec (workerSpec own t ev c)
      (workerSpec own t ev c Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index x)
      (members Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once own t ev c hst x)
  intro calls ih q out rest run legal ready
  rcases x with ⟨v, en⟩
  rw [show members Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index =
    Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member from
    member_eq% Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index] at run
  unfold Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member at run
  worker_result_frame en out
  have fixed := ready.2
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨node, seen, run⟩ := bind_lift_ok run
  cases node
  case Neutral =>
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨fixed, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => (tail.2.1 t ht h).2,
      fun ctx ht hk h => (tail.2.2.1 ctx ht hk h (view_names_val_fact ctx seen
        (nbe.Engine.view.names_kept ctx en view observe ht hk h))).2, (tail.2.2.2 _ rfl).2⟩
  case Nat =>
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal
      (by repeat' first | exact fixed | exact trivial | constructor)
    exact ⟨fun t ht h => (tail.2.1 t ht h).2,
      fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩
  case Lam d env₁ b =>
    exact worker_checked_Lam own t ev c en v d env₁ b view observe seen calls ih _ _ _ run legal fixed
  case Pi d env₁ b =>
    exact worker_checked_Pi own t ev c hst en v d env₁ b view observe seen calls ih _ _ _ run legal fixed
  case LamType dom env₁ b =>
    exact worker_checked_LamType own t ev c hst en v dom env₁ b calls ih _ _ _ run legal fixed
  case Str =>
    have src := Ext.string_type_src (evalTransferWF_of_teuc hst fixed) legal (MBody.evalWith_ofBody_ok run)
    exact ⟨fun t ht h => (nbe.Engine.string_type.phys_kept t _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.string_type.names_kept ctx _ _ src ht hk h).2,
      (nbe.Engine.string_type.key_kept _ _ _ src rfl).2⟩
  case Unused =>
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    exact ⟨fun t ht h => (nbe.Engine.fail_str.phys_kept t _ _ _ failRun ht h).2,
      fun ctx ht hk h => (nbe.Engine.fail_str.names_kept ctx _ _ _ failRun ht hk h).2,
      (nbe.Engine.fail_str.key_kept _ _ _ _ failRun rfl).2⟩
  case «Sort» =>
    obtain ⟨allowed, _, allow, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ allow
    have suffix := allReplies_suffix (cut ▸ legal)
    by_cases valid : allowed = true
    · replace run := (evalWith_dite_pos valid).symm.trans run
      have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 suffix ⟨fixed, trivial⟩
      exact ⟨fun t ht h => (tail.2.1 t ht h).2,
        fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩
    replace run := (evalWith_dite_neg valid).symm.trans run
    have wf := evalTransferWF_of_teuc hst fixed
    obtain ⟨_, _, err, run⟩ := bind_body_ok run
    have msg := error.undefined_universe_src wf.namesWF wf.storeLevelsWF suffix err
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective ret
    refine ⟨?_, ?_, (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩
    · intro t ht h
      refine (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h ?_).2
      intro f conv
      cases Result.ok_injective conv
      exact error.undefined_universe.phys_kept t _ _ _ _ _ msg ht
    intro ctx ht hk h
    refine (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h ?_).2
    intro f conv
    cases Result.ok_injective conv
    exact trivial

set_option hygiene false in
local macro "increment_scan_guard " count:num : tactic => `(tactic| (
  split at scan
  case isFalse => cases Result.ok_injective scan
  iterate $count obtain ⟨_, _, scan⟩ := bind_eq_ok scan
  obtain ⟨choice, fork, eq⟩ := bind_eq_ok scan
  cases choice <;> cases Result.ok_injective eq
  have scan := fork))

private noncomputable def workerIncrementRead := worker_branch_body incrementRead
private noncomputable def workerIncrementResume := worker_branch_body incrementResume
private abbrev WorkerIncrementInput := In Engine.increment_operand_loop.index
private abbrev WorkerIncrementAnswer := Out Engine.increment_operand_loop.index
private def workerIncrementEngine
    (s : (nbe.Engine × nbe.V) ⊕ WorkerIncrementInput ⊕ WorkerIncrementAnswer) :=
  s.elim Prod.fst (fun r => r.elim Prod.fst Prod.snd)

private theorem worker_increment_read (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : WorkerIncrementInput) (v : nbe.Val) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        WorkerKept x.1 (workerIncrementEngine out) ∧ TEUCFrame.holds t ev c (workerIncrementEngine out) ∧
        (∀ next, out = .inr (.inl next) → next.2.2.2.2.2.2.2 = x.2.2.2.2.2.2.2))
      (workerIncrementRead x v) := by
  intro calls ih q out rest run legal fixed
  unfold workerIncrementRead at run
  cases v
  case Neutral head sp =>
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    obtain ⟨route, _, branch, finish⟩ := MBody.evalWith_bind_ok run
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok finish
    have same : route = out := by cases route <;> exact Result.ok_injective ret
    subst out
    cases cached
    case some =>
      cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
      exact ⟨.refl _, fixed, fun _ h => by cases h⟩
    iterate 2 obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨choice, _, scan, resume⟩ := MBody.evalWith_bind_ok branch
    obtain ⟨scanEq, rfl⟩ := MBody.evalWith_lift_ok scan
    rcases choice with _ | next
    case inr =>
      have scan := scanEq
      cases Result.ok_injective (MBody.evalWith_lift_ok resume).1
      suffices next.1 = x.1 ∧ next.2.2.2.2.2.2.2 = x.2.2.2.2.2.2.2 by
        refine ⟨?_, ?_, fun _ h => by cases h; exact this.2⟩
        · change WorkerKept x.1 next.1
          rw [this.1]
          exact .refl _
        change TEUCFrame.holds t ev c next.1
        rw [this.1]
        exact fixed
      increment_scan_guard 1
      increment_scan_guard 2
      increment_scan_guard 5
      split at scan
      case isFalse => cases Result.ok_injective scan
      iterate 3 obtain ⟨_, _, scan⟩ := bind_eq_ok scan
      split at scan
      case isFalse => cases Result.ok_injective scan
      iterate 2 obtain ⟨_, _, scan⟩ := bind_eq_ok scan
      cases Result.ok_injective scan
      exact ⟨rfl, rfl⟩
    obtain ⟨⟨r, first⟩, _, call, branch⟩ := bind_call_ok resume
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial⟩
    have kept : WorkerKept x.1 first :=
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok branch
    rcases r with (_ | _) | _ <;> cases Result.ok_injective ret
    · exact ⟨kept, post.1.2, fun _ h => by cases h⟩
    · exact ⟨kept, post.1.2, fun _ h => by cases h; rfl⟩
    exact ⟨kept, post.1.2, fun _ h => by cases h⟩
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨.refl _, fixed, fun _ h => by cases h⟩

private def workerIncrementNext (s : WorkerIncrementAnswer ⊕ WorkerIncrementInput) :=
  s.elim Prod.snd Prod.fst

private def workerIncrementPop (s : WorkerIncrementAnswer ⊕ WorkerIncrementInput ⊕ WorkerIncrementAnswer) :=
  s.elim Prod.snd (fun b => b.elim Prod.fst Prod.snd)

private theorem worker_increment_resume (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : WorkerIncrementInput) (p : nbe.Engine × nbe.V) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c p.1 →
        WorkerKept p.1 (workerIncrementNext out) ∧
          (∀ next, out = .inr next → TEUCFrame.holds t ev c next.1 ∧ next.2.2.2.2.2.2.2 = x.2.2.2.2.2.2.2))
      (workerIncrementResume x p) := by
  intro calls ih q out rest run legal fixed
  unfold workerIncrementResume at run
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  obtain ⟨⟨r, first⟩, mid, step, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ step
  have post := child.2 legal ⟨fixed, trivial⟩
  have kept : WorkerKept p.1 first :=
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨s2, _, branch, finish⟩ := MBody.evalWith_bind_ok run
  suffices done : WorkerKept p.1 (workerIncrementNext s2) ∧
      (∀ next, s2 = .inr next → TEUCFrame.holds t ev c next.1 ∧ next.2.2.2.2.2.2.2 = x.2.2.2.2.2.2.2) by
    have ret := (MBody.evalWith_lift_ok finish).1
    rcases s2 with _ | next <;> cases Result.ok_injective ret <;> exact done
  cases r with
  | Err _ =>
    cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
    exact ⟨kept, fun _ h => by cases h⟩
  | Ok val =>
  obtain ⟨s3, _, num, branch⟩ := MBody.evalWith_bind_ok branch
  obtain ⟨_, cut3⟩ := member_prefix consumed _ _ num
  have legal3 := allReplies_suffix (cut3 ▸ legal)
  have hnum : WorkerKept first (s3.elim (·.1) (·.2)) ∧ (∀ a, s3 = .inl a → TEUCFrame.holds t ev c a.1) := by
    cases val with
    | none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok num).1
      exact ⟨.refl _, fun _ h => by cases h; exact post.1.2⟩
    | some n =>
      obtain ⟨b, _, num⟩ := bind_lift_ok num
      by_cases empty : b = true
      · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos empty).symm.trans num)).1
        exact ⟨.refl _, fun _ h => by cases h; exact post.1.2⟩
      obtain ⟨⟨r1, self3⟩, _, call, num⟩ := bind_call_ok ((evalWith_dite_neg empty).symm.trans num)
      have post3 := (ih _ _ _ _ _ call).2 legal ⟨post.1.2, trivial⟩
      have kept3 : WorkerKept first self3 :=
        ⟨fun t ht h => (post3.2.1 t ht h).2, fun ctx ht hk h => (post3.2.2.1 ctx ht hk h).2,
          (post3.2.2.2 _ rfl).2⟩
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok num
      obtain ⟨s4, h4, ret⟩ := bind_eq_ok ret
      cases r1 with
      | Err _ =>
        cases Result.ok_injective h4
        cases Result.ok_injective ret
        exact ⟨kept3, fun _ h => by cases h⟩
      | Ok val1 =>
        obtain ⟨s5, h5, h4⟩ := bind_eq_ok h4
        cases val1 with
        | none =>
          cases Result.ok_injective h5
          cases Result.ok_injective h4
          cases Result.ok_injective ret
          exact ⟨kept3, fun _ h => by cases h; exact post3.1.2⟩
        | some b1 =>
          iterate 6 obtain ⟨_, _, h5⟩ := bind_eq_ok h5
          split at h5
          · obtain ⟨⟨f, self4⟩, hov, h5⟩ := bind_eq_ok h5
            cases Result.ok_injective h5
            cases Result.ok_injective h4
            cases Result.ok_injective ret
            exact ⟨kept3.trans ⟨fun t ht h => (nbe.Engine.oversized_nat.phys_kept t _ _ hov ht h).2,
              fun ctx ht hk h => (nbe.Engine.oversized_nat.names_kept ctx _ _ hov ht hk h).2,
              (nbe.Engine.oversized_nat.key_kept _ _ _ hov rfl).2⟩, fun _ h => by cases h⟩
          · cases Result.ok_injective h5
            cases Result.ok_injective h4
            cases Result.ok_injective ret
            exact ⟨kept3, fun _ h => by cases h; exact post3.1.2⟩
  obtain ⟨s4, _, pub, branch⟩ := MBody.evalWith_bind_ok branch
  have ret4 := (MBody.evalWith_lift_ok branch).1
  suffices done4 : WorkerKept p.1 (workerIncrementNext s4) ∧
      (∀ next, s4 = .inr next → TEUCFrame.holds t ev c next.1 ∧ next.2.2.2.2.2.2.2 = x.2.2.2.2.2.2.2) by
    rcases s4 with _ | next <;> cases Result.ok_injective ret4 <;> exact done4
  rcases s3 with ⟨en3, number, increment⟩ | p1
  rotate_left
  · cases Result.ok_injective (MBody.evalWith_lift_ok pub).1
    exact ⟨kept.trans hnum.1, fun _ h => by cases h⟩
  have held := kept.trans hnum.1
  have fixed3 := hnum.2 _ rfl
  obtain ⟨store, stamp, pub⟩ := bind_lift_ok pub
  have front : WorkerKept en3 store ∧ TEUCFrame.holds t ev c store := by
    split at stamp
    case isFalse =>
      cases Result.ok_injective stamp
      exact ⟨.refl _, fixed3⟩
    refine ⟨?_, WF.nbe.region.Engine.set_whnf.teuc_wf _ _ _ _ _ _ _ fixed3 stamp⟩
    exact ⟨fun t ht h => nbe.region.Engine.set_whnf.phys_kept t _ _ _ _ stamp ht h,
      fun ctx ht hk h => nbe.region.Engine.set_whnf.names_kept ctx _ _ _ _ stamp ht hk h,
      nbe.region.Engine.set_whnf.key_kept _ _ _ _ _ stamp rfl⟩
  have kept := held.trans front.1
  obtain ⟨empty, _, pub⟩ := bind_lift_ok pub
  obtain ⟨s6, _, sel, pub⟩ := MBody.evalWith_bind_ok pub
  have ret6 := (MBody.evalWith_lift_ok pub).1
  suffices done6 : WorkerKept p.1 (workerIncrementNext s6) ∧
      (∀ next, s6 = .inr next → TEUCFrame.holds t ev c next.1 ∧ next.2.2.2.2.2.2.2 = x.2.2.2.2.2.2.2) by
    rcases s6 with _ | next <;> cases Result.ok_injective ret6 <;> exact done6
  by_cases isEmpty : empty = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos isEmpty).symm.trans sel)).1
    exact ⟨kept, fun _ h => by cases h⟩
  replace sel := (evalWith_dite_neg isEmpty).symm.trans sel
  obtain ⟨s7, fin, sel⟩ := bind_lift_ok sel
  have finCase : s7 = .inl () ∨ ∃ bu self4 p', s7 = .inr (.Ok (some bu), self4) ∧
      ∃ number1 byN, store.finish_increment_pending number1 byN
        x.2.2.2.2.2.1 = .ok (bu, self4, p') := by
    split at fin
    · exact .inl (Result.ok_injective fin).symm
    · split at fin
      · exact .inl (Result.ok_injective fin).symm
      · obtain ⟨⟨bu, self4, p'⟩, endRun, fin⟩ := bind_eq_ok fin
        exact .inr ⟨bu, self4, p', (Result.ok_injective fin).symm, _, _, endRun⟩
  rcases finCase with rfl | ⟨bu, self4, p', rfl, number1, byN, endRun⟩
  rotate_left
  · cases Result.ok_injective (MBody.evalWith_lift_ok sel).1
    refine ⟨kept.trans ?_, fun _ h => by cases h⟩
    exact ⟨fun t ht h => (nbe.Engine.finish_increment_pending.phys_kept t _ _ _ _ _ endRun ht h).2.1,
      fun ctx ht hk h => (nbe.Engine.finish_increment_pending.names_kept ctx _ _ _ _ _ endRun ht hk h).2.1,
      (nbe.Engine.finish_increment_pending.key_kept _ _ _ _ _ _ endRun rfl).2.1⟩
  obtain ⟨⟨item, _⟩, _, sel⟩ := bind_lift_ok sel
  cases item
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok sel).1
    exact ⟨kept, fun _ h => by cases h⟩
  obtain ⟨_, _, sel⟩ := bind_lift_ok sel
  obtain ⟨v, _, sel⟩ := bind_lift_ok sel
  cases v with
  | Neutral head sp =>
    cases head with
    | Const _ _ _ =>
      obtain ⟨⟨r, next⟩, _, call, sel⟩ := bind_call_ok sel
      have tail := (ih _ _ _ _ _ call).2 legal3 ⟨front.2, trivial, trivial, trivial⟩
      have kept : WorkerKept p.1 next := kept.trans
        ⟨fun t ht h => (tail.2.1 t ht h).2, fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2,
          (tail.2.2.2 _ rfl).2⟩
      have ret := (MBody.evalWith_lift_ok sel).1
      cases r
      case Err =>
        cases Result.ok_injective ret
        exact ⟨kept, fun _ h => by cases h⟩
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨_, write, ret⟩ := bind_eq_ok ret
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      have fixed := WF.nbe.region.Engine.set_red.teuc_wf _ _ _ _ _ _ _ tail.1.2 write
      refine ⟨kept.trans ?_, fun _ h => by cases h; exact ⟨fixed, rfl⟩⟩
      exact ⟨fun t ht h => nbe.region.Engine.set_red.phys_kept t _ _ _ _ write ht h,
        fun ctx ht hk h => nbe.region.Engine.set_red.names_kept ctx _ _ _ _ write ht hk h,
        nbe.region.Engine.set_red.key_kept _ _ _ _ _ write rfl⟩
    | _ => exact (vis_not_ok (MBody.evalWith_lift_ok sel).1).elim
  | _ => exact (vis_not_ok (MBody.evalWith_lift_ok sel).1).elim

private theorem Worker.Engine.increment_operand_loop (own : Option InputId) (t : term.Terms)
    (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : WorkerIncrementInput) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.increment_operand_loop.index x)
      (members Engine.increment_operand_loop.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.increment_operand_loop own t ev c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.increment_operand_loop.index = Engine.increment_operand_loop.member from
    member_eq% Engine.increment_operand_loop.index] at run
  unfold Engine.increment_operand_loop.member at run
  suffices kept : WorkerKept x.1 out.2 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> first | exact trivial | exact fun _ _ => trivial, kept.1 t ht h⟩,
      fun ctx ht hk h _ => ⟨by cases out.1 <;> first | exact trivial | exact fun _ _ => trivial, kept.2.1 ctx ht hk h⟩,
      fun k h _ _ => ⟨trivial, kept.2.2.trans h⟩⟩
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, _, run⟩ := bind_lift_ok run
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have front := worker_increment_read own t ev c x node calls ih _ _ _ step legal ready.1
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨answer, _, branch, resume⟩ := MBody.evalWith_bind_ok run
  have post : WorkerKept x.1 (workerIncrementNext answer) ∧
      (∀ next, answer = .inr next → TEUCFrame.holds t ev c next.1 ∧ next.2.2.2.2.2.2.2 = x.2.2.2.2.2.2.2) := by
    rcases route with p | _ | _
    · have tail := worker_increment_resume own t ev c x p calls ih _ _ _ branch legal front.2.1
      exact ⟨front.1.trans tail.1, tail.2⟩
    · cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
      exact ⟨front.1, fun _ h => by cases h; exact ⟨front.2.1, front.2.2 _ rfl⟩⟩
    cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
    exact ⟨front.1, fun _ h => by cases h⟩
  rcases answer with _ | next
  · cases Result.ok_injective (MBody.evalWith_lift_ok resume).1
    exact post.1
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  obtain ⟨fixed, same⟩ := post.2 next rfl
  have ctx : TEUCFrame.holds t ev c next.2.2.2.2.2.2.2 := same.symm ▸ ready.2.2.2.2.2.2.2
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok resume)).2 (allReplies_suffix (cut ▸ legal))
    ⟨fixed, trivial, trivial, trivial, trivial, trivial, trivial, ctx⟩
  have envEq : next.2.2.2.2.2.2.2.1 = next.1.env := ctx.1.trans fixed.2.1.symm
  have ctxEq : next.2.2.2.2.2.2.2.2 = next.1.context := ctx.2.trans fixed.2.2.1.symm
  exact post.1.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
    fun ctx ht hk h => (tail.2.2.1 ctx ht hk h (envEq.symm ▸ h.2.1)).2, (tail.2.2.2 _ rfl envEq ctxEq).2⟩

private noncomputable def workerArithArgs := worker_branch_body arithArgs
private noncomputable def workerArithResume := worker_branch_body arithResume
private noncomputable def workerArithCompute := worker_branch_body arithCompute
private abbrev WorkerBig := num_bigint.biguint.BigUint

set_option hygiene false in
local macro "worker_arith_nat " count:num : tactic => `(tactic| (
  iterate $count obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact kept.trans ⟨fun t ht h => (nbe.Engine.nat.phys_kept t _ _ _ mk ht h).2,
    fun ctx ht hk h => (nbe.Engine.nat.names_kept ctx _ _ _ mk ht hk h).2,
    (nbe.Engine.nat.key_kept _ _ _ _ mk rfl).2⟩))

set_option hygiene false in
local macro "worker_arith_count" : tactic => `(tactic| (
  obtain ⟨⟨r, first⟩, count, ret⟩ := bind_eq_ok ret
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (nbe.Engine.native_count.phys_kept t _ _ _ _ count ht h).2,
      fun ctx ht hk h => (nbe.Engine.native_count.names_kept ctx _ _ _ _ count ht hk h).2,
      (nbe.Engine.native_count.key_kept _ _ _ _ _ count rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact kept))

set_option hygiene false in
local macro "worker_arith_bool" : tactic => `(tactic| (
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨yes, _, run⟩ := bind_lift_ok run
  by_cases positive : yes = true
  case' pos => replace run := (evalWith_dite_pos positive).symm.trans run
  case' neg => replace run := (evalWith_dite_neg positive).symm.trans run
  all_goals
    obtain ⟨⟨r, found⟩, mid, step, run⟩ := bind_body_ok run
    have src := Ext.known_src (evalTransferWF_of_teuc hst fixed) legal step
    have front : WorkerKept en found :=
      ⟨fun t ht h => (nbe.Engine.impl.known.phys_kept t _ _ _ _ src ht h (fun _ _ => trivial)).2,
        fun ctx ht hk h => (nbe.Engine.impl.known.names_kept ctx _ _ _ _ src ht hk h (fun _ _ => trivial)).1.2,
        (nbe.Engine.impl.known.key_kept _ _ _ _ _ src rfl).2⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact front
    obtain ⟨_, cut⟩ := body_prefix _ _ step
    have fixed := (WF.nbe.Engine.impl.known.teuc_wf t ev c _ _ _ _ fixed src).2
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, named, run⟩ := bind_body_ok run
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    have mk := Ext.named_src (evalTransferWF_of_teuc hst fixed) (allReplies_suffix (cut ▸ legal)) named
    refine ⟨fun t ht h => (nbe.Engine.named.phys_kept t _ _ _ _ mk ht (front.1 t ht h)).2,
      ?_, (nbe.Engine.named.key_kept _ _ _ _ _ mk front.2.2).2⟩
    intro ctx ht hk h
    have hn := nbe.Engine.impl.known.names_kept ctx _ _ _ _ src ht hk h (fun _ _ => trivial)
    exact (nbe.Engine.named.names_kept ctx _ _ _ _ mk ht hk hn.1.2 hn.2).2))

set_option hygiene false in
local macro "worker_arith_leaf " count:num : tactic => `(tactic| (
  iterate $count obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact kept))

private theorem worker_arith_compute (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (op : native.Op) (en : nbe.Engine)
    (pair : WorkerBig × WorkerBig) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        WorkerKept en out.2) (workerArithCompute op en pair) := by
  intro calls ih q out rest run legal fixed
  unfold workerArithCompute at run
  obtain ⟨s2, _, h2, tl⟩ := MBody.evalWith_bind_ok run
  obtain ⟨tl, -⟩ := MBody.evalWith_lift_ok tl
  have k2 : WorkerKept en (s2.elim (·.1) (·.2)) := by
    clear tl
    replace run := h2
    cases op
    case Beq | Ble => worker_arith_bool
    all_goals
      have kept := WorkerKept.refl en
      obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
    case Pow =>
      worker_arith_count
      iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨s3, h3, ret⟩ := bind_eq_ok ret
      have k3 : WorkerKept en (s3.elim id (·.2)) := by
        split at h3
        · split at h3
          · iterate 3 obtain ⟨_, _, h3⟩ := bind_eq_ok h3
            split at h3
            · obtain ⟨_, msg, h3⟩ := bind_eq_ok h3
              obtain ⟨⟨_, _⟩, failRun, h3⟩ := bind_eq_ok h3
              cases Result.ok_injective h3
              refine kept.trans ⟨?_, ?_, (nbe.Engine.fail.key_kept _ _ _ _ _ failRun rfl).2⟩
              · intro t ht h
                refine (nbe.Engine.fail.phys_kept t _ _ _ _ failRun ht h ?_).2
                intro f conv
                cases Result.ok_injective conv
                exact diagnostic_str_fact t msg
              intro ctx ht hk h
              refine (nbe.Engine.fail.names_kept ctx _ _ _ _ failRun ht hk h ?_).2
              intro f conv
              cases Result.ok_injective conv
              exact trivial
            · cases Result.ok_injective h3; exact kept
          · cases Result.ok_injective h3; exact kept
        · cases Result.ok_injective h3; exact kept
      rcases s3 with s4 | p1
      · obtain ⟨_, _, ret⟩ := bind_eq_ok ret
        cases Result.ok_injective ret
        exact k3
      · cases Result.ok_injective ret
        exact k3
    case ShiftLeft =>
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      obtain ⟨s3, h3, ret⟩ := bind_eq_ok ret
      have k3 : WorkerKept en (s3.elim (·.1) (·.2)) := by
        split at h3
        · cases Result.ok_injective h3; exact kept
        · obtain ⟨⟨r, first⟩, count, h3⟩ := bind_eq_ok h3
          have kept : WorkerKept en first :=
            ⟨fun t ht h => (nbe.Engine.native_count.phys_kept t _ _ _ _ count ht h).2,
              fun ctx ht hk h => (nbe.Engine.native_count.names_kept ctx _ _ _ _ count ht hk h).2,
              (nbe.Engine.native_count.key_kept _ _ _ _ _ count rfl).2⟩
          cases r
          case Err =>
            cases Result.ok_injective h3
            exact kept
          iterate 5 obtain ⟨_, _, h3⟩ := bind_eq_ok h3
          split at h3
          · obtain ⟨⟨f, self4⟩, hov, h3⟩ := bind_eq_ok h3
            cases Result.ok_injective h3
            exact kept.trans ⟨fun t ht h => (nbe.Engine.oversized_nat.phys_kept t _ _ hov ht h).2,
              fun ctx ht hk h => (nbe.Engine.oversized_nat.names_kept ctx _ _ hov ht hk h).2,
              (nbe.Engine.oversized_nat.key_kept _ _ _ hov rfl).2⟩
          · obtain ⟨_, _, h3⟩ := bind_eq_ok h3
            cases Result.ok_injective h3
            exact kept
      rcases s3 with ⟨_, _⟩ | p1
      · cases Result.ok_injective ret
        exact k3
      · cases Result.ok_injective ret
        exact k3
    case Mod =>
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      split at ret
      case isTrue => worker_arith_leaf 0
      worker_arith_leaf 1
    case Sub | Div =>
      obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      split at ret <;> worker_arith_leaf 1
    all_goals worker_arith_leaf 1
  rcases s2 with ⟨e', o', r'⟩ | p
  · obtain ⟨b3, _, tl⟩ := bind_eq_ok tl
    have natKept : ∀ {v next}, nbe.Engine.nat e' r' = .ok (v, next) → WorkerKept en next := fun mk =>
      k2.trans ⟨fun t ht h => (nbe.Engine.nat.phys_kept t _ _ _ mk ht h).2,
        fun ctx ht hk h => (nbe.Engine.nat.names_kept ctx _ _ _ mk ht hk h).2,
        (nbe.Engine.nat.key_kept _ _ _ _ mk rfl).2⟩
    split at tl
    · obtain ⟨_, _, tl⟩ := bind_eq_ok tl
      split at tl
      · obtain ⟨⟨f, self3⟩, hov, tl⟩ := bind_eq_ok tl
        cases Result.ok_injective tl
        exact k2.trans ⟨fun t ht h => (nbe.Engine.oversized_nat.phys_kept t _ _ hov ht h).2,
          fun ctx ht hk h => (nbe.Engine.oversized_nat.names_kept ctx _ _ hov ht hk h).2,
          (nbe.Engine.oversized_nat.key_kept _ _ _ hov rfl).2⟩
      · obtain ⟨⟨_, _⟩, mk, tl⟩ := bind_eq_ok tl
        cases Result.ok_injective tl
        exact natKept mk
    · obtain ⟨⟨_, _⟩, mk, tl⟩ := bind_eq_ok tl
      cases Result.ok_injective tl
      exact natKept mk
  · cases Result.ok_injective tl
    exact k2

private theorem worker_arith_resume (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (op : native.Op) (probed : Bool)
    (r : core.result.Result (Option (WorkerBig × WorkerBig)) nbe.Fail) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        WorkerKept en out.2) (workerArithResume op probed (r, en)) := by
  intro calls ih q out rest run legal fixed
  unfold workerArithResume at run
  obtain ⟨s, reset, run⟩ := bind_lift_ok run
  have front : s.elim (fun p => WorkerKept en p ∧ TEUCFrame.holds t ev c p) (fun p => WorkerKept en p.2) := by
    cases probed
    case false =>
      cases Result.ok_injective reset
      exact ⟨.refl _, fixed⟩
    simp only [ite_true, core.mem.take, core.default.DefaultBool.default, bind_ok, Aeneas.Std.uncurry_apply_pair] at reset
    by_cases exhausted : en.aborted = true
    · erw [ite_eq_left exhausted] at reset
      cases Result.ok_injective reset
      exact (WorkerKept.refl en).clearFailure
    erw [ite_eq_right exhausted] at reset
    cases Result.ok_injective reset
    exact ⟨WorkerKept.refl en, fixed⟩
  rcases s with next | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front
  change WorkerKept en next ∧ TEUCFrame.holds t ev c next at front
  rcases r with (_ | pair) | _
  case none | Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact front.1
  exact front.1.trans (worker_arith_compute own t ev c hst op next pair calls ih _ _ _ run legal front.2)

private theorem worker_closed_kept {en next : nbe.Engine} {v : nbe.V} {b : Bool}
    (run : en.closed v = .ok (b, next)) : WorkerKept en next :=
  ⟨fun t ht h => (nbe.Engine.closed.phys_kept t _ _ _ run ht h).2,
    fun ctx ht hk h => (nbe.Engine.closed.names_kept ctx _ _ _ run ht hk h).2,
    (nbe.Engine.closed.key_kept _ _ _ _ run rfl).2⟩

private theorem worker_arith_args (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.native_arithmetic.index)
    (op : native.Op) (enabled : Bool) (yes : enabled = true) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        WorkerKept x.1 out.2) (workerArithArgs x op enabled yes) := by
  intro calls ih q out rest run legal fixed
  unfold workerArithArgs at run
  iterate 4 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨en, _⟩, check, run⟩ := bind_lift_ok run
  have front : WorkerKept x.1 en ∧ TEUCFrame.holds t ev c en := by
    split at check
    case isTrue =>
      cases Result.ok_injective check
      exact ⟨.refl _, fixed⟩
    obtain ⟨⟨_, _⟩, left, check⟩ := bind_eq_ok check
    obtain ⟨⟨_, _⟩, right, check⟩ := bind_eq_ok check
    cases Result.ok_injective check
    have live := (WF.nbe.Engine.closed.teuc_wf t ev c _ _ _ fixed left).2
    split at right
    case isFalse =>
      cases Result.ok_injective right
      exact ⟨worker_closed_kept left, live⟩
    obtain ⟨⟨_, _⟩, second, right⟩ := bind_eq_ok right
    cases Result.ok_injective right
    exact ⟨(worker_closed_kept left).trans (worker_closed_kept second),
      (WF.nbe.Engine.closed.teuc_wf t ev c _ _ _ live second).2⟩
  obtain ⟨probed, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨front.2, trivial, trivial, trivial, trivial, trivial⟩
  have kept : WorkerKept x.1 first := front.1.trans
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  obtain ⟨_, cut⟩ := child.1
  exact kept.trans (worker_arith_resume own t ev c hst op probed r first calls ih _ _ _ run
    (allReplies_suffix (cut ▸ legal)) post.1.2)

private theorem Worker.Engine.native_arithmetic (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.native_arithmetic.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.native_arithmetic.index x)
      (members Engine.native_arithmetic.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.native_arithmetic own t ev c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.native_arithmetic.index = Engine.native_arithmetic.member from
    member_eq% Engine.native_arithmetic.index] at run
  unfold Engine.native_arithmetic.member at run
  let en := x.1
  worker_result_frame en out
  obtain ⟨off, _, run⟩ := bind_lift_ok run
  by_cases disabled : off = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos disabled).symm.trans run)).1
    exact .refl _
  replace run := (evalWith_dite_neg disabled).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  by_cases wrong : (len != 2#u32) = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos wrong).symm.trans run)).1
    exact .refl _
  replace run := (evalWith_dite_neg wrong).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨opt, _, run⟩ := bind_lift_ok run
  rcases opt with _ | op
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact .refl _
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  rcases cached with _ | enabled
  case some =>
    by_cases yes : enabled = true
    · exact worker_arith_args own t ev c hst x op enabled yes calls ih _ _ _
        ((evalWith_dite_pos yes).symm.trans run) legal ready.1
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
    exact .refl _
  obtain ⟨demand, _, run⟩ := bind_lift_ok run
  by_cases yes : demand = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg yes).symm.trans run)).1
    exact .refl _
  replace run := (evalWith_dite_pos yes).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, _⟩, _, beat, run⟩ := bind_body_ok run
  have ret := (MBody.evalWith_lift_ok run).1
  have kept := worker_heartbeat_kept beat
  cases r <;> cases Result.ok_injective ret <;> exact ⟨kept.1, kept.2.1, kept.2.2⟩

private noncomputable def workerQuotTest := worker_branch_body quotTest
private noncomputable def workerQuotResume := worker_branch_body quotResume
private noncomputable def workerQuotFinish := worker_branch_body quotFinish
private abbrev QuotInput := In Engine.quot.index
private abbrev QuotAnswer := Out Engine.quot.index

private theorem ProjectKept.thenWorker {n : U32} {en first last : nbe.Engine} (front : ProjectKept n en first)
    (tail : WorkerKept first last) : ProjectKept n en last :=
  ⟨fun t ht h => tail.1 t ht (front.1 t ht h),
    fun ctx ht hk h hn => tail.2.1 ctx ht hk (front.2.1 ctx ht hk h hn), tail.2.2.trans front.2.2⟩

private def quotFrame (n : U32) (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (s : (nbe.Engine × Bool) ⊕ QuotAnswer) : Prop :=
  s.elim (fun p => ProjectKept n en p.1 ∧ TEUCFrame.holds t ev c p.1) (fun p => ProjectKept n en p.2)

private def quotChoiceFrame (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (s : nbe.Store ⊕ QuotAnswer ⊕ (nbe.Engine × Bool)) : Prop :=
  s.elim (fun store => store = en.s)
    (fun r => r.elim (fun p => WorkerKept en p.2) (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1))

private theorem worker_quot_finish (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : QuotInput) (idx len : Usize) (sp : U32)
    (en : nbe.Engine) (s : (nbe.Engine × Bool) ⊕ QuotAnswer) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → quotFrame x.2.1 t ev c en s →
        ProjectKept x.2.1 en out.2) (workerQuotFinish x idx len sp s) := by
  intro calls ih q out rest run legal frame
  unfold workerQuotFinish at run
  rcases s with ⟨first, yes⟩ | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact frame
  change ProjectKept x.2.1 en first ∧ TEUCFrame.holds t ev c first at frame
  by_cases accept : yes = true
  case neg =>
    obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_neg accept).symm.trans run)
    obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact frame.1.thenWorker ⟨fun t ht h => (nbe.Engine.fail_str.phys_kept t _ _ _ failRun ht h).2,
      fun ctx ht hk h => (nbe.Engine.fail_str.names_kept ctx _ _ _ failRun ht hk h).2,
      (nbe.Engine.fail_str.key_kept _ _ _ _ failRun rfl).2⟩
  replace run := (evalWith_dite_pos accept).symm.trans run
  iterate 17 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal (by repeat' first | exact frame.2 | exact trivial | constructor)
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact frame.1.thenWorker ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
    (post.2.2.2 _ rfl).2⟩

private theorem worker_quot_resume (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : QuotInput) (idx len : Usize)
    (en : nbe.Engine) (v : nbe.V) (sp : U32) (s : nbe.Store ⊕ QuotAnswer ⊕ (nbe.Engine × Bool)) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        quotChoiceFrame t ev c en s → ProjectKept x.2.1 en out.2) (workerQuotResume x idx len (.Ok v, en) v sp s) := by
  intro calls ih q out rest run legal fixed frame
  unfold workerQuotResume at run
  obtain ⟨choice, _, step, done⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ step
  refine worker_quot_finish own t ev c x idx len sp en choice calls ih _ _ _ done
    (allReplies_suffix (cut ▸ legal)) ?_
  rcases s with store | _ | _
  case inl =>
    change store = en.s at frame
    subst store
    have run := step
    iterate 5 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok run
    have child := ih _ _ _ _ _ call
    have post := child.2 legal (by repeat' first | exact fixed | exact trivial | constructor)
    have front : ProjectKept x.2.1 en first :=
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h hn => (post.2.2.1 ctx ht hk h hn).2,
        (post.2.2.2 _ rfl).2⟩
    cases r
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact front
    obtain ⟨_, cut⟩ := child.1
    have legal := allReplies_suffix (cut ▸ legal)
    have fixed := post.1.2
    let en := first
    have kept := WorkerKept.refl en
    worker_frame_child (exact front.thenWorker kept)
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal (by repeat' first | exact fixed | exact trivial | constructor)
    have kept : WorkerKept en next := kept.trans
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    cases r <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    · exact ⟨front.thenWorker kept, post.1.2⟩
    · exact front.thenWorker kept
  all_goals cases Result.ok_injective (MBody.evalWith_lift_ok step).1
  · exact WorkerKept.project frame
  · unfold quotChoiceFrame at frame
    simp only [Sum.elim_inr] at frame
    exact ⟨frame.1.project, frame.2⟩

set_option hygiene false in
local macro "quot_read" : tactic => `(tactic| (
  obtain ⟨_, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)))

private theorem worker_quot_test (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : QuotInput) (idx : Usize)
    (en : nbe.Engine) (v : nbe.V) (sp mk : U32) (levels : nbe.List) (level : Option U32) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        quotChoiceFrame t ev c en out) (workerQuotTest x idx (.Ok v, en) sp mk levels level) := by
  intro calls ih q out rest run legal fixed
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold workerQuotTest at run
  cases level
  case none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    rfl
  obtain ⟨pos, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  by_cases positive : pos = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg positive).symm.trans run)).1
    rfl
  replace run := (evalWith_dite_pos positive).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  quot_read
  obtain ⟨same, _, packageRun, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, beginCut⟩ := member_prefix consumed _ _ packageRun
  have legal := allReplies_suffix (beginCut ▸ legal)
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨mkLevel, _, run⟩ := bind_lift_ok run
  iterate 8 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨first, agrees⟩, _, compare, run⟩ := MBody.evalWith_bind_ok run
  have front : WorkerKept en first ∧ TEUCFrame.holds t ev c first := by
    cases mkLevel
    case none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok compare).1
      exact ⟨.refl _, fixed⟩
    have kept := WorkerKept.refl en
    have run := compare
    worker_level_eq
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨kept, fixed⟩
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ compare
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨route, _, branch, done⟩ := MBody.evalWith_bind_ok run
  have ret := (MBody.evalWith_lift_ok done).1
  suffices post : route.elim (fun p => WorkerKept en p ∧ TEUCFrame.holds t ev c p)
      (fun s => s.elim (fun p => WorkerKept en p.2) (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1)) by
    rcases route with _ | _ | _ <;> obtain ⟨_, pair, ret⟩ := bind_eq_ok ret <;>
      cases Result.ok_injective pair <;> cases Result.ok_injective ret <;> exact post
  have run := branch
  by_cases package : same = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg package).symm.trans run)).1
    exact front
  replace run := (evalWith_dite_pos package).symm.trans run
  by_cases equal : agrees = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg equal).symm.trans run)).1
    exact front
  replace run := (evalWith_dite_pos equal).symm.trans run
  have kept := front.1
  have fixed := front.2
  worker_frame_child (exact kept)
  rename_i yes _
  by_cases compatible : yes = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg compatible).symm.trans run)).1
    exact ⟨kept, fixed⟩
  replace run := (evalWith_dite_pos compatible).symm.trans run
  worker_frame_child (exact kept)
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact ⟨kept, fixed⟩

set_option hygiene false in
local macro "worker_project_return" : tactic => `(tactic| (
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact kept.project))

private theorem Worker.Engine.quot (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : QuotInput) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.quot.index x)
      (members Engine.quot.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.quot own t ev c hst x)
  intro calls ih q out rest run legal ready
  let en := x.1
  let n := x.2.1
  worker_projection_frame
  have kept := WorkerKept.refl en
  have fixed := ready.1
  rw [show members Engine.quot.index = Engine.quot.member from member_eq% Engine.quot.index] at run
  unfold Engine.quot.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  quot_read
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  by_cases short : len ≤ idx
  · replace run := (evalWith_dite_pos short).symm.trans run
    worker_project_return
  replace run := (evalWith_dite_neg short).symm.trans run
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  worker_frame_child (exact kept.project)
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
          worker_project_return
        replace run := (evalWith_dite_neg wrong).symm.trans run
        iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨level, _, run⟩ := bind_lift_ok run
        obtain ⟨s, _, test, run⟩ := MBody.evalWith_bind_ok run
        have post := worker_quot_test own t ev c hst x idx next v sp mk levels level calls ih _ _ _ test legal fixed
        obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ test
        exact kept.thenProject (worker_quot_resume own t ev c x idx len next v sp s calls ih _ _ _ run
          (allReplies_suffix (cut ▸ legal)) fixed post)
      all_goals worker_project_return
    | _ => worker_project_return
  | _ => worker_project_return

private noncomputable def workerEtaFinish := worker_eval_body etaFinish
private noncomputable def workerEtaTest := worker_eval_body etaTest
private noncomputable def workerEtaCtor := worker_eval_body etaCtor
private noncomputable def workerEtaInduct := worker_eval_body etaInduct
private noncomputable def workerEtaTyped := worker_eval_body etaTyped
private abbrev EtaInput := In Engine.structure_eta.index
private def workerEtaPost (x : EtaInput) (ctor : U32) (en : nbe.Engine) (out : Out Engine.structure_eta.index) : Prop :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t out.2) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → x.2.1.val < ctx.count → ctor.val < ctx.count → KeepsNames.keeps ctx out.2) ∧
  (out.2.env, out.2.known, out.2.context, out.2.params, out.2.locals) =
    (en.env, en.known, en.context, en.params, en.locals)

private theorem worker_eta_finish (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : EtaInput) (sp : U32) (ls : nbe.List)
    (params : Usize) (ctor : U32) (fields : Usize) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        workerEtaPost x ctor en out)
      (workerEtaFinish x sp ls params ctor fields en) := by
  intro calls ih q out rest run legal fixed
  unfold workerEtaFinish at run
  obtain ⟨⟨_, made⟩, _, mk, run⟩ := bind_body_ok run
  have src := Ext.constant_src (evalTransferWF_of_teuc hst fixed) legal mk
  have front : ProjectKept ctor en made :=
    ⟨fun t ht h => (nbe.Engine.constant.phys_kept t _ _ _ _ src ht h).2,
      fun ctx ht hk h hn => (nbe.Engine.constant.names_kept ctx _ _ _ _ src ht hk h hn).2,
      (nbe.Engine.constant.key_kept _ _ _ _ _ src rfl).2⟩
  have fixed := (WF.nbe.Engine.constant.teuc_wf t ev c _ _ _ _ fixed src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ mk
  have legal := allReplies_suffix (cut ▸ legal)
  iterate 6 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨s, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have post := child.2 legal ⟨trivial, fixed, trivial, trivial, trivial⟩
  cases s
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨fun t ht h => (post.2.1 t ht (front.1 t ht h)).2,
      fun ctx ht hk h hn hc => (post.2.2.1 ctx ht hk (front.2.1 ctx ht hk h hc) hn).2,
      (post.2.2.2 _ front.2.2).2⟩
  obtain ⟨_, cut⟩ := child.1
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨post.1.1, trivial, trivial⟩
  exact ⟨fun t ht h => (tail.2.1 t ht (post.2.1 t ht (front.1 t ht h)).1).2,
    fun ctx ht hk h hn hc => (tail.2.2.1 ctx ht hk (post.2.2.1 ctx ht hk (front.2.1 ctx ht hk h hc) hn).1).2,
    (tail.2.2.2 _ (post.2.2.2 _ front.2.2).1).2⟩

set_option hygiene false in
local macro "eta_require " test:term : tactic => `(tactic| (
  by_cases pass : $test
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg pass).symm.trans run)).1
    first | exact WorkerKept.refl _ | exact ⟨WorkerKept.refl _, fixed⟩
  replace run := (evalWith_dite_pos pass).symm.trans run))

set_option hygiene false in
local macro "eta_reject " test:term : tactic => `(tactic| (
  by_cases reject : $test
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos reject).symm.trans run)).1
    first | exact WorkerKept.refl _ | exact ⟨WorkerKept.refl _, fixed⟩
  replace run := (evalWith_dite_neg reject).symm.trans run))

private theorem worker_eta_test (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : EtaInput) (sp : U32) (ls : nbe.List)
    (prop : Bool) (params : Usize) (result : U32) (en : nbe.Engine) (d : env.Decl)
    (parent : U32) (arity fields len : Usize) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        out.elim (fun p => WorkerKept en p ∧ TEUCFrame.holds t ev c p) (fun p => WorkerKept en p.2))
      (workerEtaTest x sp ls prop params result (.Ok d, en) d parent arity fields len) := by
  intro calls ih q out rest run legal fixed
  unfold workerEtaTest at run
  eta_require (prop = true)
  eta_require (x.2.2.2 = true)
  obtain ⟨stop, _, run⟩ := bind_lift_ok run
  eta_reject (stop = true)
  obtain ⟨zero, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  eta_require (zero = true)
  eta_reject ((parent != x.2.1) = true)
  eta_reject ((fields != 2#usize) = true)
  eta_reject ((arity != params) = true)
  eta_reject ((len != params) = true)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨levels, _, run⟩ := bind_lift_ok run
  eta_reject ((levels.len != d.params.len) = true)
  have kept := WorkerKept.refl en
  worker_frame_child (exact kept)
  rename_i b _
  cases b <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  all_goals first | exact kept | exact ⟨kept, fixed⟩

private theorem worker_eta_ctor (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : EtaInput) (sp : U32) (ls : nbe.List)
    (prop : Bool) (params : Usize) (result ctor : U32) (en : nbe.Engine) (d : env.Decl)
    (parent : U32) (arity fields : Usize) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        workerEtaPost x ctor en out)
      (workerEtaCtor x sp ls prop params result ctor (.Ok d, en) d parent arity fields) := by
  intro calls ih q out rest run legal fixed
  unfold workerEtaCtor at run
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  by_cases short : len < params
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos short).symm.trans run)).1
    exact ⟨fun _ _ h => h, fun _ _ _ h _ _ => h, rfl⟩
  replace run := (evalWith_dite_neg short).symm.trans run
  obtain ⟨s, _, test, finish⟩ := MBody.evalWith_bind_ok run
  have post := worker_eta_test own t ev c x sp ls prop params result en d parent arity fields len
    calls ih _ _ _ test legal fixed
  rcases s with first | answer
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    change WorkerKept en out.2 at post
    exact ⟨post.1, fun ctx ht hk h _ _ => post.2.1 ctx ht hk h, post.2.2⟩
  change WorkerKept en first ∧ TEUCFrame.holds t ev c first at post
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ test
  have tail := worker_eta_finish own t ev c hst x sp ls params ctor fields first calls ih _ _ _ finish
    (allReplies_suffix (cut ▸ legal)) post.2
  exact ⟨fun t ht h => tail.1 t ht (post.1.1 t ht h),
    fun ctx ht hk h => tail.2.1 ctx ht hk (post.1.2.1 ctx ht hk h), tail.2.2.trans post.1.2.2⟩

private theorem worker_eta_induct (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : EtaInput) (sp : U32) (ls : nbe.List)
    (prop : Bool) (en : nbe.Engine) (info : env.Decl) (params indices : Usize)
    (ctors : alloc.vec.Vec U32) (a b : Bool) (n : Usize) (aux : alloc.vec.Vec U32) (result last : U32) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t out.2) ∧
        (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
          KeepsNames.keeps ctx en → x.2.1.val < ctx.count → (∀ k ∈ ctors.val, k.val < ctx.count) →
            KeepsNames.keeps ctx out.2) ∧
        (out.2.env, out.2.known, out.2.context, out.2.params, out.2.locals) =
          (en.env, en.known, en.context, en.params, en.locals))
      (workerEtaInduct x sp ls prop (.Ok info, en) info params indices ctors a b n aux result last) := by
  intro calls ih q out rest run legal fixed
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold workerEtaInduct at run
  obtain ⟨s, _, test, run⟩ := MBody.evalWith_bind_ok run
  have post : s.elim id Prod.snd = en := by
    by_cases isProp : prop = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos isProp).symm.trans test)).1
      rfl
    obtain ⟨zero, _, _, branch⟩ := bind_body_ok ((evalWith_dite_neg isProp).symm.trans test)
    cases zero <;> cases Result.ok_injective (MBody.evalWith_lift_ok branch).1 <;> rfl
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ test
  have legal := allReplies_suffix (cut ▸ legal)
  rcases s with first | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    change out.2 = en at post
    rw [post]
    exact ⟨fun _ _ h => h, fun _ _ _ h _ _ => h, rfl⟩
  change first = en at post
  subst first
  obtain ⟨choice, _, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : choice.elim (fun _ => en) Prod.snd = en := by
    by_cases isProp : prop = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos isProp).symm.trans branch)).1
      rfl
    obtain ⟨positive, _, _, check⟩ := bind_body_ok ((evalWith_dite_neg isProp).symm.trans branch)
    obtain ⟨s, _, testPositive, done⟩ := MBody.evalWith_bind_ok check
    have same : s = choice := by cases s <;> exact Result.ok_injective (MBody.evalWith_lift_ok done).1
    subst choice
    by_cases yes : positive = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos yes).symm.trans testPositive)).1
      rfl
    obtain ⟨instanceOk, _, _, finish⟩ := bind_body_ok ((evalWith_dite_neg yes).symm.trans testPositive)
    cases instanceOk <;> cases Result.ok_injective (MBody.evalWith_lift_ok finish).1 <;> rfl
  cases choice
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    change out.2 = en at post
    rw [post]
    exact ⟨fun _ _ h => h, fun _ _ _ h _ _ => h, rfl⟩
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨ctor, read, run⟩ := bind_lift_ok run
  worker_decl_read fixed with (exact ⟨found.1, fun ctx ht hk h _ _ => found.2.1 ctx ht hk h, found.2.2⟩)
  dsimp only at run
  cases kind : d.kind <;> rw [kind] at run
  case Constructor parent arity fields =>
    have tail := worker_eta_ctor own t ev c hst x sp ls prop params result ctor first d parent arity fields
      calls ih _ _ _ run legal fixed
    exact ⟨fun t ht h => tail.1 t ht (found.1 t ht h),
      fun ctx ht hk h hn hc => tail.2.1 ctx ht hk (found.2.1 ctx ht hk h) hn (hc ctor (vec_index_name_mem read)),
      tail.2.2.trans found.2.2⟩
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨found.1, fun ctx ht hk h _ _ => found.2.1 ctx ht hk h, found.2.2⟩

private theorem worker_eta_typed (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : EtaInput) (p : nbe.Engine × nbe.V) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c p.1 →
        ProjectKept x.2.1 p.1 out.2) (workerEtaTyped x p) := by
  intro calls ih q out rest run legal fixed
  let en := p.1
  have kept := WorkerKept.refl en
  unfold workerEtaTyped at run
  worker_frame_child (exact kept.project)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨val, _, run⟩ := bind_lift_ok run
  cases val with
  | Neutral head sp =>
    cases head with
    | Const i ls _ =>
      by_cases wrong : (i != x.2.1) = true
      · replace run := (evalWith_dite_pos wrong).symm.trans run
        worker_project_return
      replace run := (evalWith_dite_neg wrong).symm.trans run
      worker_frame_child (exact kept.project)
      rename_i prop _
      worker_decl_read fixed with (exact (kept.trans found).project)
      have front := kept.trans found
      dsimp only at run
      cases kind : d.kind <;> rw [kind] at run
      case Inductive params indices ctors a b n aux result last =>
        have tail := worker_eta_induct own t ev c hst x sp ls prop first d params indices ctors a b n aux result last
          calls ih _ _ _ run legal fixed
        refine ⟨fun t ht h => tail.1 t ht (front.1 t ht h), ?_, tail.2.2.trans front.2.2⟩
        intro ctx ht hk h hn
        have hd : DeclNamesIn ctx.count d :=
          (nbe.Engine.decl.names_kept ctx _ _ _ src ht hk (kept.2.1 ctx ht hk h)).1
        unfold DeclNamesIn at hd
        rw [kind] at hd
        exact tail.2.1 ctx ht hk (front.2.1 ctx ht hk h) hn hd.2.2.1
      all_goals
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact front.project
    | _ => worker_project_return
  | _ => worker_project_return

private theorem Worker.Engine.structure_eta (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : EtaInput) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.structure_eta.index x)
      (members Engine.structure_eta.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.structure_eta own t ev c hst x)
  intro calls ih q out rest run legal ready
  let en := x.1
  let n := x.2.1
  worker_projection_frame
  have kept := WorkerKept.refl en
  have fixed := ready.1
  rw [show members Engine.structure_eta.index = Engine.structure_eta.member from
    member_eq% Engine.structure_eta.index] at run
  unfold Engine.structure_eta.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v, _, run⟩ := bind_lift_ok run
  cases v
  case Neutral =>
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨structureOk, _, read, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ read
    have legal := allReplies_suffix (cut ▸ legal)
    by_cases valid : structureOk = true
    case neg =>
      replace run := (evalWith_dite_neg valid).symm.trans run
      worker_project_return
    replace run := (evalWith_dite_pos valid).symm.trans run
    obtain ⟨proj, _, run⟩ := bind_lift_ok run
    obtain ⟨s, _, step, done⟩ := MBody.evalWith_bind_ok run
    have post : s.elim (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1)
        (fun p => WorkerKept en p.2) := by
      by_cases yes : proj = true
      case' pos => replace step := (evalWith_dite_pos yes).symm.trans step
      case' neg => replace step := (evalWith_dite_neg yes).symm.trans step
      all_goals
        have run := step
        worker_frame_child (exact kept)
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact ⟨kept, fixed⟩
    rcases s with p | _
    case inr =>
      cases Result.ok_injective (MBody.evalWith_lift_ok done).1
      exact WorkerKept.project post
    change WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1 at post
    obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ step
    exact post.1.thenProject (worker_eta_typed own t ev c hst x p calls ih _ _ _ done
      (allReplies_suffix (cut ▸ legal)) post.2)
  all_goals worker_project_return

private noncomputable def workerConvHead := worker_eval_body convHead
private noncomputable def workerConvPi := worker_eval_body convPi
private noncomputable def workerConvNeutral := worker_eval_body convNeutral
private noncomputable def workerConvProj := worker_eval_body convProj
private noncomputable def workerConvFinish := worker_eval_body convFinish
private abbrev ConvStepInput := In Engine.conv_step.index
private abbrev ConvStepAnswer := Out Engine.conv_step.index
private abbrev ConvContext := env.Environment × synthetic.Context

private def workerStepGuard (en : nbe.Engine) (s : ConvContext ⊕ ConvStepAnswer) :=
  s.elim (fun p => p = (en.env, en.context)) (fun p => WorkerKept en p.2)

private def workerStepRoute (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (s : nbe.Engine ⊕ ConvStepAnswer) :=
  s.elim (fun p => WorkerKept en p ∧ TEUCFrame.holds t ev c p) (fun p => WorkerKept en p.2)

set_option hygiene false in
local macro "worker_step_stop" : tactic => `(tactic| (
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  first | rfl | exact trivial | exact kept | exact ⟨kept, fixed⟩))

set_option hygiene false in
local macro "worker_step_map" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal (by repeat' first | exact fixed | exact trivial | constructor)
  obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
  cases Result.ok_injective ret
  exact kept.trans ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
    (post.2.2.2 _ rfl).2⟩))

set_option hygiene false in
local macro "worker_step_sort" : tactic => `(tactic| (
    cases b
    case «Sort» =>
      worker_level_eq
      worker_step_stop
    all_goals worker_step_stop))

set_option hygiene false in
local macro "worker_step_nat" : tactic => `(tactic| (
    cases b
    case Nat =>
      have ret := (MBody.evalWith_lift_ok run).1
      iterate 5 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
      cases Result.ok_injective ret
      exact kept
    all_goals worker_step_stop))

private theorem worker_conv_head (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : ConvStepInput) (a b : nbe.Val) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        workerStepGuard x.1 out) (workerConvHead x a b) := by
  intro calls ih q out rest run legal fixed
  let en := x.1
  have kept := WorkerKept.refl en
  unfold workerConvHead at run
  cases a
  case Lam =>
    cases b
    case Lam => worker_step_map
    all_goals worker_step_stop
  case «Sort» => worker_step_sort
  case Nat => worker_step_nat
  case Str =>
    cases b
    case Str =>
      iterate 2
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨_, _, _, run⟩ := bind_body_ok run
      obtain ⟨_, _, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective ret
      exact kept
    all_goals worker_step_stop
  all_goals worker_step_stop

set_option hygiene false in
local macro "worker_step_require " test:term : tactic => `(tactic| (
  by_cases pass : $test
  case neg =>
    replace run := (evalWith_dite_neg pass).symm.trans run
    worker_step_stop
  replace run := (evalWith_dite_pos pass).symm.trans run))

set_option hygiene false in
local macro "worker_step_compare" : tactic => `(tactic| (
  worker_frame_child (exact kept)
  rename_i b _
  cases b <;> worker_step_stop))

private theorem worker_conv_proj (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : ConvStepInput) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        workerStepRoute t ev c en out) (workerConvProj x (.inl en)) := by
  intro calls ih q out rest run legal fixed
  have kept := WorkerKept.refl en
  unfold workerConvProj at run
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
          worker_step_require (nx = ny)
          worker_step_require (ix = iy)
          obtain ⟨diff, _, run⟩ := bind_lift_ok run
          worker_step_require (diff = true)
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨i, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨j, _, run⟩ := bind_lift_ok run
          worker_step_require (i = j)
          worker_frame_child (exact kept)
          rename_i equal _
          worker_step_require (equal = true)
          worker_step_compare
        | _ => worker_step_stop
      | _ => worker_step_stop
    | _ => worker_step_stop
  | _ => worker_step_stop

set_option hygiene false in
local macro "worker_same_head" : tactic => `(tactic| (
  obtain ⟨⟨same, first⟩, _, eq, run⟩ := bind_body_ok run
  have src := Ext.same_head_src (evalTransferWF_of_teuc hst fixed) legal eq
  have kept : WorkerKept en first :=
    ⟨fun t ht h => (nbe.Engine.same_head.phys_kept t _ _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.same_head.names_kept ctx _ _ _ _ src ht hk h).2,
      (nbe.Engine.same_head.key_kept _ _ _ _ _ src rfl).2⟩
  have fixed := (WF.nbe.Engine.same_head.teuc_wf t ev c _ _ _ _ fixed src).2
  obtain ⟨_, cut⟩ := body_prefix _ _ eq
  have legal := allReplies_suffix (cut ▸ legal)))

private theorem worker_conv_neutral (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : ConvStepInput) (neutral : Bool) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        workerStepRoute t ev c x.1 out) (workerConvNeutral x (x.1.env, x.1.context) neutral) := by
  intro calls ih q out rest run legal fixed
  let en := x.1
  have kept := WorkerKept.refl en
  unfold workerConvNeutral at run
  worker_step_require (neutral = true)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨stop, _, run⟩ := bind_lift_ok run
  by_cases yes : stop = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    worker_step_stop
  replace run := (evalWith_dite_neg yes).symm.trans run
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨stuck, _, run⟩ := bind_lift_ok run
  by_cases hs : stuck = true
  · replace run := (evalWith_dite_pos hs).symm.trans run
    worker_step_stop
  replace run := (evalWith_dite_neg hs).symm.trans run
  worker_same_head
  obtain ⟨s, _, branch, finish⟩ := MBody.evalWith_bind_ok run
  have post : workerStepRoute t ev c en s := by
    have run := branch
    worker_step_require (same = true)
    worker_step_compare
  rcases s with next | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact post
  change WorkerKept en next ∧ TEUCFrame.holds t ev c next at post
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ branch
  have tail := worker_conv_proj own t ev c x next calls ih _ _ _ finish (allReplies_suffix (cut ▸ legal)) post.2
  rcases out with last | _
  case inr => exact post.1.trans tail
  case inl =>
    change WorkerKept next last ∧ TEUCFrame.holds t ev c last at tail
    exact ⟨post.1.trans tail.1, tail.2⟩

set_option hygiene false in
local macro "worker_step_tail" : tactic => `(tactic| (
  have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal
    (by repeat' first | exact fixed | exact trivial | constructor)
  exact ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
    (post.2.2.2 _ rfl).2⟩))

private theorem worker_conv_finish (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : ConvStepInput) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        WorkerKept en out.2) (workerConvFinish x (.inl en)) := by
  intro calls ih q out rest run legal fixed
  unfold workerConvFinish at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, _, run⟩ := bind_lift_ok run
  by_cases yes : left = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    worker_step_tail
  obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_neg yes).symm.trans run)
  obtain ⟨right, _, run⟩ := bind_lift_ok run
  by_cases yes : right = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    worker_step_tail
  replace run := (evalWith_dite_neg yes).symm.trans run
  worker_step_tail

private theorem worker_conv_pi (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : ConvStepInput) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        WorkerKept x.1 out.2) (workerConvPi x (x.1.env, x.1.context)) := by
  intro calls ih q out rest run legal fixed
  let en := x.1
  have kept := WorkerKept.refl en
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold workerConvPi at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, _, run⟩ := bind_lift_ok run
  obtain ⟨s, _, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : s.elim (fun _ => True) (fun p => WorkerKept en p.2) := by
    have run := branch
    worker_step_require (left = true)
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨right, _, run⟩ := bind_lift_ok run
    worker_step_require (right = true)
    worker_step_map
  cases s
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  have legal := allReplies_suffix (cut ▸ legal)
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨s, pred, run⟩ := bind_lift_ok run
  cases s
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    split at pred
    case isFalse => cases Result.ok_injective pred
    iterate 2 obtain ⟨_, _, pred⟩ := bind_eq_ok pred
    split at pred
    case isFalse => cases Result.ok_injective pred
    obtain ⟨⟨_, _⟩, first, pred⟩ := bind_eq_ok pred
    obtain ⟨⟨_, _⟩, second, pred⟩ := bind_eq_ok pred
    cases Result.ok_injective pred
    exact ⟨fun t ht h => (nbe.Engine.nat_predecessor.phys_kept t _ _ _ second ht
        (nbe.Engine.nat_predecessor.phys_kept t _ _ _ first ht h).2).2,
      fun ctx ht hk h => (nbe.Engine.nat_predecessor.names_kept ctx _ _ _ second ht hk
        (nbe.Engine.nat_predecessor.names_kept ctx _ _ _ first ht hk h).2).2,
      (nbe.Engine.nat_predecessor.key_kept _ _ _ _ second (nbe.Engine.nat_predecessor.key_kept _ _ _ _ first rfl).2).2⟩
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨s, zero, run⟩ := bind_lift_ok run
  cases s
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    split at zero
    case isFalse => cases Result.ok_injective zero
    iterate 2 obtain ⟨_, _, zero⟩ := bind_eq_ok zero
    split at zero <;> cases Result.ok_injective zero
    exact kept
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨neutral, _, run⟩ := bind_lift_ok run
  obtain ⟨route, _, test, finish⟩ := MBody.evalWith_bind_ok run
  have post := worker_conv_neutral own t ev c hst x neutral calls ih _ _ _ test legal fixed
  rcases route with first | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact post
  change WorkerKept en first ∧ TEUCFrame.holds t ev c first at post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ test
  exact post.1.trans (worker_conv_finish own t ev c x first calls ih _ _ _ finish
    (allReplies_suffix (cut ▸ legal)) post.2)

private theorem Worker.Engine.conv_step (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : ConvStepInput) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_step.index x)
      (members Engine.conv_step.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_step own t ev c hst x)
  intro calls ih q out rest run legal ready
  let en := x.1
  worker_result_frame en out
  rw [show members Engine.conv_step.index = Engine.conv_step.member from member_eq% Engine.conv_step.index] at run
  unfold Engine.conv_step.member at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨a, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  obtain ⟨route, _, test, finish⟩ := MBody.evalWith_bind_ok run
  have post := worker_conv_head own t ev c hst x a b calls ih _ _ _ test legal ready.1
  rcases route with p | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact post
  change p = (x.1.env, x.1.context) at post
  subst p
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ test
  exact worker_conv_pi own t ev c hst x calls ih _ _ _ finish (allReplies_suffix (cut ▸ legal)) ready.1

private noncomputable def workerCgHead := worker_eval_body cgHead
private noncomputable def workerCgProject := worker_eval_body cgProject
private noncomputable def workerCgSpines := worker_eval_body cgSpines
private noncomputable def workerCgBinder := worker_eval_body cgBinder
private abbrev CongruentInput := In Engine.congruent_step.index
private abbrev CongruentAnswer := Out Engine.congruent_step.index
private abbrev CongruentChoice := Unit ⊕ CongruentAnswer ⊕ (nbe.Engine × U32)
private def workerCgChoice (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (s : CongruentChoice) :=
  s.elim (fun _ => True) (fun r => r.elim (fun p => WorkerKept en p.2.1)
    (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1))
private def workerCgRoute (en : nbe.Engine) (s : Unit ⊕ CongruentAnswer) :=
  s.elim (fun _ => True) (fun p => WorkerKept en p.2.1)

set_option hygiene false in
local macro "worker_budget_child" : tactic => `(tactic| (
  obtain ⟨⟨r, next, budget⟩, _, call, run⟩ := bind_call_ok run
  have child := ih _ _ _ _ _ call
  have post := child.2 legal (by repeat' first | exact fixed | exact trivial | constructor)
  have kept : WorkerKept en next := kept.trans
    ⟨fun t ht h => (post.2.1 t ht h).2.1, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1,
      (post.2.2.2 _ rfl).2.1⟩))

private theorem worker_cg_project (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : CongruentInput) (hx hy : nbe.Head) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        workerCgChoice t ev c x.1 out) (workerCgProject x hx hy) := by
  intro calls ih q out rest run legal fixed
  let en := x.1
  have kept := WorkerKept.refl en
  unfold workerCgProject at run
  cases hx with
  | Proj nx ix _ =>
    obtain ⟨s, _, project, done⟩ := MBody.evalWith_bind_ok run
    clear run
    have run := project
    have same : s = out := by cases s <;> exact Result.ok_injective (MBody.evalWith_lift_ok done).1
    subst out
    cases hy with
    | Proj ny iy _ =>
      by_cases different : (nx != ny) = true
      · replace run := (evalWith_dite_pos different).symm.trans run
        worker_step_stop
      replace run := (evalWith_dite_neg different).symm.trans run
      by_cases idx : (ix != iy) = true
      · replace run := (evalWith_dite_pos idx).symm.trans run
        worker_step_stop
      replace run := (evalWith_dite_neg idx).symm.trans run
      worker_budget_child
      have fixed := post.1.2.1
      cases r
      case Err => worker_step_stop
      rename_i b
      cases b <;> worker_step_stop
    | _ => worker_step_stop
  | _ => worker_step_stop

private def workerCgHeads (en : nbe.Engine) (hx hy : nbe.Head) :=
  ∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key → KeepsNames.keeps ctx en →
    KeepsNames.keeps ctx hx ∧ KeepsNames.keeps ctx hy

private theorem worker_cg_spines (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : CongruentInput)
    (hx : nbe.Head) (sx : U32) (hy : nbe.Head) (sy : U32) (s : CongruentChoice) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        workerCgHeads x.1 hx hy → workerCgChoice t ev c x.1 s → workerCgRoute x.1 out) (workerCgSpines x hx sx hy sy s) := by
  intro calls ih q out rest run legal fixed heads frame
  unfold workerCgSpines at run
  obtain ⟨route, _, step, done⟩ := MBody.evalWith_bind_ok run
  have front : route.elim (fun p => WorkerKept x.1 p.1 ∧ TEUCFrame.holds t ev c p.1)
      (fun p => WorkerKept x.1 p.2.1) := by
    rcases s with _ | _ | _
    case inl =>
      obtain ⟨⟨b, first⟩, _, eq, step⟩ := bind_body_ok step
      have src := Ext.same_head_src (evalTransferWF_of_teuc hst fixed) legal eq
      have kept : WorkerKept x.1 first :=
        ⟨fun t ht h => (nbe.Engine.same_head.phys_kept t _ _ _ _ src ht h).2,
          fun ctx ht hk h => (nbe.Engine.same_head.names_kept ctx _ _ _ _ src ht hk h).2,
          (nbe.Engine.same_head.key_kept _ _ _ _ _ src rfl).2⟩
      have fixed := (WF.nbe.Engine.same_head.teuc_wf t ev c _ _ _ _ fixed src).2
      cases b <;> cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      · exact kept
      · exact ⟨kept, fixed⟩
    all_goals
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      exact frame
  rcases route with ⟨en, budget⟩ | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok done).1
    exact front
  change WorkerKept x.1 en ∧ TEUCFrame.holds t ev c en at front
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have run := done
  have kept := front.1
  worker_step_require ((sx != sy) = true)
  iterate 9 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨res, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal (by repeat' first | exact front.2 | exact fixed.2.1 | exact fixed.2.2.1 | exact front.2.2.1 | exact front.2.2.2.1 | exact trivial | constructor)
  have phys := fun t ht h => post.2.1 t ht (kept.1 t ht h) (kept.1 t ht h).2.2.2.1 (kept.1 t ht h).2.2.2.2.1
  have names := fun ctx ht hk h =>
    let k := kept.2.1 ctx ht hk h
    let pair := heads ctx ht hk h
    post.2.2.1 ctx ht hk k pair.1 pair.2 pair.1 pair.2 h.2.1 k.2.2.1 k.2.2.2.1 k.2.1
  have key := post.2.2.2 _ kept.2.2 rfl rfl (congrArg Prod.fst kept.2.2)
    (congrArg (fun p => p.2.2.1) kept.2.2)
  cases res <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  · exact ⟨fun t ht h => (phys t ht h).1, fun ctx ht hk h => (names ctx ht hk h).1, key.1⟩
  · exact ⟨fun t ht h => (phys t ht h).2.1, fun ctx ht hk h => (names ctx ht hk h).2.1, key.2.1⟩

private theorem worker_cg_head (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : CongruentInput) (a b : nbe.Val) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        (∀ hx sx hy sy, a = .Neutral hx sx → b = .Neutral hy sy → workerCgHeads x.1 hx hy) →
        workerCgRoute x.1 out) (workerCgHead x a b) := by
  intro calls ih q out rest run legal fixed names
  let en := x.1
  have kept := WorkerKept.refl en
  unfold workerCgHead at run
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
        worker_step_stop
      obtain ⟨s, _, project, finish⟩ := MBody.evalWith_bind_ok ((evalWith_dite_neg mismatch).symm.trans run)
      have post := worker_cg_project own t ev c x hx hy calls ih _ _ _ project legal fixed
      obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ project
      exact worker_cg_spines own t ev c hst x hx sx hy sy s calls ih _ _ _ finish
        (allReplies_suffix (cut ▸ legal)) fixed (names _ _ _ _ rfl rfl) post
    all_goals worker_step_stop
  case «Sort» => worker_step_sort
  case Nat => worker_step_nat
  case Lam | Pi => cases b <;> worker_step_stop
  all_goals worker_step_stop

private theorem worker_cg_binder (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : CongruentInput) (u : Unit) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        WorkerKept x.1 out.2.1) (workerCgBinder x u) := by
  intro calls ih q out rest run legal fixed
  let en := x.1
  have kept := WorkerKept.refl en
  unfold workerCgBinder at run
  iterate 2 worker_frame_child (exact kept)
  worker_budget_child
  cases r
  case Err => worker_step_stop
  rename_i b
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2.1
  worker_step_require (b = true)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨val, _, run⟩ := bind_lift_ok run
  cases val
  all_goals
    worker_budget_child
    worker_step_stop

private theorem Worker.Engine.congruent_step (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : CongruentInput) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.congruent_step.index x)
      (members Engine.congruent_step.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.congruent_step own t ev c hst x)
  intro calls ih q out rest run legal ready
  suffices kept : WorkerKept x.1 out.2.1 by
    exact ⟨fun t ht h => ⟨by cases out.1 <;> exact trivial, kept.1 t ht h, trivial⟩,
      fun ctx ht hk h => ⟨by cases out.1 <;> exact trivial, kept.2.1 ctx ht hk h, trivial⟩,
      fun k h => ⟨trivial, kept.2.2.trans h, trivial⟩⟩
  rw [show members Engine.congruent_step.index = Engine.congruent_step.member from
    member_eq% Engine.congruent_step.index] at run
  unfold Engine.congruent_step.member at run
  obtain ⟨_, left, run⟩ := bind_lift_ok run
  obtain ⟨a, readA, run⟩ := bind_lift_ok run
  obtain ⟨_, right, run⟩ := bind_lift_ok run
  obtain ⟨b, readB, run⟩ := bind_lift_ok run
  obtain ⟨s, _, test, finish⟩ := MBody.evalWith_bind_ok run
  have post := worker_cg_head own t ev c hst x a b calls ih _ _ _ test legal ready.1 (by
    intro hx sx hy sy ha hb ctx ht hk h
    subst a b
    exact ⟨view_names_val_fact ctx readA (nbe.Engine.view.names_kept ctx _ _ left ht hk h),
      view_names_val_fact ctx readB (nbe.Engine.view.names_kept ctx _ _ right ht hk h)⟩)
  rcases s with u | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact post
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ test
  exact worker_cg_binder own t ev c x u calls ih _ _ _ finish (allReplies_suffix (cut ▸ legal)) ready.1

private noncomputable def workerDeltaProbe := worker_eval_body deltaProbe
private noncomputable def workerDeltaElim := worker_eval_body deltaElim
private noncomputable def workerDeltaDefs := worker_eval_body deltaDefs
private noncomputable def workerDeltaRank := worker_eval_body deltaRank
private noncomputable def workerDeltaPair := worker_eval_body deltaPair
private noncomputable def workerDeltaFinish := worker_eval_body deltaFinish
private noncomputable def workerDeltaProj := worker_eval_body deltaProj

set_option hygiene false in
local macro "worker_delta_require " test:term : tactic => `(tactic| (
  by_cases pass : $test
  case neg =>
    replace run := (evalWith_dite_neg pass).symm.trans run
    refine kept.trans ?_
    worker_step_tail
  replace run := (evalWith_dite_pos pass).symm.trans run))

set_option hygiene false in
local macro "worker_delta_reduce" : tactic => `(tactic| (
  worker_frame_child (exact kept)
  rename_i opt _
  cases opt <;> worker_step_stop))

set_option hygiene false in
local macro "worker_delta_continue " proof:tactic : tactic => `(tactic| (
  obtain ⟨s, _, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : workerStepRoute t ev c en s := by
    have run := branch
    $proof:tactic
  rcases s with next | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact post
  change WorkerKept en next ∧ TEUCFrame.holds t ev c next at post
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ branch
  have legal := allReplies_suffix (cut ▸ legal)
  have kept := post.1
  have fixed := post.2))

private theorem worker_delta_proj (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : ConvStepInput) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        WorkerKept en out.2) (workerDeltaProj x en) := by
  intro calls ih q out rest run legal fixed
  have kept := WorkerKept.refl en
  have cold (call : calls Engine.conv_cold.index (en, x.2.1, x.2.2.1, x.2.2.2) q = .ok (out, rest)) :
      WorkerKept en out.2 := by
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial⟩
    exact ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  unfold workerDeltaProj at run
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
          worker_delta_require (nx = ny)
          worker_delta_require (ix = iy)
          obtain ⟨diff, _, run⟩ := bind_lift_ok run
          worker_delta_require (diff = true)
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨i, _, run⟩ := bind_lift_ok run
          obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨j, _, run⟩ := bind_lift_ok run
          worker_delta_require (i = j)
          iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨b7, _, run⟩ := bind_lift_ok run
          obtain ⟨s7, _, recvBranch, run⟩ := MBody.evalWith_bind_ok run
          have hRecv : s7.elim (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1)
              (fun p => WorkerKept en p.2) := by
            by_cases h7 : b7 = true
            · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos h7).symm.trans recvBranch)).1
              exact ⟨kept, fixed⟩
            have run := (evalWith_dite_neg h7).symm.trans recvBranch
            obtain ⟨⟨b8, first⟩, _, eq, run⟩ := bind_body_ok run
            have src := Ext.same_head_src (evalTransferWF_of_teuc hst fixed) legal eq
            have kept : WorkerKept en first := kept.trans
              ⟨fun t ht h => (nbe.Engine.same_head.phys_kept t _ _ _ _ src ht h).2,
                fun ctx ht hk h => (nbe.Engine.same_head.names_kept ctx _ _ _ _ src ht hk h).2,
                (nbe.Engine.same_head.key_kept _ _ _ _ _ src rfl).2⟩
            have fixed := (WF.nbe.Engine.same_head.teuc_wf t ev c _ _ _ _ fixed src).2
            obtain ⟨_, cut⟩ := body_prefix _ _ eq
            have legal := allReplies_suffix (cut ▸ legal)
            obtain ⟨s8, _, convBranch, run⟩ := MBody.evalWith_bind_ok run
            have h8 : s8.elim (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1)
                (fun p => WorkerKept en p.2) := by
              by_cases h8b : b8 = true
              · have run := (evalWith_dite_pos h8b).symm.trans convBranch
                worker_frame_child (exact kept)
                cases Result.ok_injective (MBody.evalWith_lift_ok run).1
                exact ⟨kept, fixed⟩
              · have run := (evalWith_dite_neg h8b).symm.trans convBranch
                worker_frame_child (exact kept)
                cases Result.ok_injective (MBody.evalWith_lift_ok run).1
                exact ⟨kept, fixed⟩
            cases s8 <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1 <;> exact h8
          rcases s7 with ⟨e9, recvEq⟩ | _
          case inr =>
            cases Result.ok_injective (MBody.evalWith_lift_ok run).1
            exact hRecv
          obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ recvBranch
          have legal := allReplies_suffix (cut ▸ legal)
          obtain ⟨kept, fixed⟩ := hRecv
          worker_delta_require (recvEq = true)
          worker_frame_child (exact kept)
          rename_i yes _
          worker_delta_require (yes = true)
          worker_step_stop
        | _ => exact cold (MBody.evalWith_call_ok run)
      | _ => exact cold (MBody.evalWith_call_ok run)
    | _ => exact cold (MBody.evalWith_call_ok run)
  | _ => exact cold (MBody.evalWith_call_ok run)

private theorem worker_delta_finish (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : ConvStepInput) (a : Bool × nbe.Engine) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        WorkerKept en out.2) (workerDeltaFinish x a en) := by
  intro calls ih q out rest run legal fixed
  have kept := WorkerKept.refl en
  unfold workerDeltaFinish at run
  worker_delta_continue (worker_step_require (a.1 = true); worker_step_compare)
  exact kept.trans (worker_delta_proj own t ev c hst x _ calls ih _ _ _ run legal fixed)

private abbrev DeltaValues := nbe.Engine × Option nbe.V × Option nbe.V
private abbrev DeltaChoice := nbe.Engine ⊕ ConvStepAnswer ⊕ DeltaValues
private def workerDeltaChoice (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (s : DeltaChoice) :=
  s.elim (fun p => WorkerKept en p ∧ TEUCFrame.holds t ev c p)
    (fun r => r.elim (fun p => WorkerKept en p.2) (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1))

private theorem worker_delta_rank (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : ConvStepInput) (rx ry : U8 × U32) (a : Bool × nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c a.2 →
        workerDeltaChoice t ev c a.2 out) (workerDeltaRank x rx ry a) := by
  intro calls ih q out rest run legal fixed
  let en := a.2
  have kept := WorkerKept.refl en
  unfold workerDeltaRank at run
  by_cases same : a.1 = true
  · replace run := (evalWith_dite_pos same).symm.trans run
    worker_step_stop
  replace run := (evalWith_dite_neg same).symm.trans run
  obtain ⟨stop, _, run⟩ := bind_lift_ok run
  by_cases yes : stop = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    worker_step_stop
  replace run := (evalWith_dite_neg yes).symm.trans run
  obtain ⟨more, _, run⟩ := bind_lift_ok run
  by_cases higher : more = true
  case' pos => replace run := (evalWith_dite_pos higher).symm.trans run
  case' neg => replace run := (evalWith_dite_neg higher).symm.trans run
  all_goals
    worker_frame_child (exact kept)
    worker_step_stop

set_option hygiene false in
local macro "worker_delta_next" : tactic => `(tactic| (
  iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact kept))

private theorem worker_delta_pair (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : ConvStepInput) (en : nbe.Engine) (s : DeltaChoice) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → workerDeltaChoice t ev c en s →
        workerStepRoute t ev c en out) (workerDeltaPair x s) := by
  intro calls ih q out rest run legal frame
  unfold workerDeltaPair at run
  obtain ⟨route, _, step, done⟩ := MBody.evalWith_bind_ok run
  have front : route.elim (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1)
      (fun p => WorkerKept en p.2) := by
    rcases s with first | _ | _
    case inl =>
      change WorkerKept en first ∧ TEUCFrame.holds t ev c first at frame
      have kept := frame.1
      have fixed := frame.2
      have run := step
      iterate 2 worker_frame_child (exact kept)
      worker_step_stop
    all_goals
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      exact frame
  rcases route with ⟨first, sx, sy⟩ | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok done).1
    exact front
  change WorkerKept en first ∧ TEUCFrame.holds t ev c first at front
  have kept := front.1
  have fixed := front.2
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have run := done
  cases sx
  case none =>
    cases sy
    case none =>
      worker_frame_child (exact kept)
      rename_i left _
      worker_frame_child (exact kept)
      rename_i right _
      have ret := (MBody.evalWith_lift_ok run).1
      cases left <;> cases right
      case none.none =>
        cases Result.ok_injective ret
        exact ⟨kept, fixed⟩
      all_goals worker_delta_next
    have ret := (MBody.evalWith_lift_ok run).1
    worker_delta_next
  have ret := (MBody.evalWith_lift_ok run).1
  worker_delta_next

set_option hygiene false in
local macro "worker_rank_read " value:ident : tactic => `(tactic| (
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨$value, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)))

private theorem worker_delta_defs (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : ConvStepInput) (en : nbe.Engine)
    (left right : Bool) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        workerStepRoute t ev c en out) (workerDeltaDefs x en left right) := by
  intro calls ih q out rest run legal fixed
  have kept := WorkerKept.refl en
  unfold workerDeltaDefs at run
  by_cases first : left = true
  case neg =>
    replace run := (evalWith_dite_neg first).symm.trans run
    worker_step_require (right = true)
    worker_delta_reduce
  replace run := (evalWith_dite_pos first).symm.trans run
  by_cases second : right = true
  case neg =>
    replace run := (evalWith_dite_neg second).symm.trans run
    worker_delta_reduce
  replace run := (evalWith_dite_pos second).symm.trans run
  worker_rank_read rx
  worker_rank_read ry
  worker_same_head
  obtain ⟨s, _, branch, done⟩ := MBody.evalWith_bind_ok run
  have post := worker_delta_rank own t ev c x rx ry (same, first) calls ih _ _ _ branch legal fixed
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ branch
  have tail := worker_delta_pair own t ev c x first s calls ih _ _ _ done (allReplies_suffix (cut ▸ legal)) post
  rcases out with last | _
  case inr => exact kept.trans tail
  case inl =>
    change WorkerKept first last ∧ TEUCFrame.holds t ev c last at tail
    exact ⟨kept.trans tail.1, tail.2⟩

set_option hygiene false in
local macro "worker_delta_side" : tactic => `(tactic| (
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨yes, _, run⟩ := bind_lift_ok run
  worker_delta_continue (worker_step_require (yes = true); worker_delta_reduce)))

private theorem worker_delta_elim (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : ConvStepInput) (a : Bool × nbe.Engine)
    (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        WorkerKept en out.2) (workerDeltaElim x a (.Ok none, en)) := by
  intro calls ih q out rest run legal fixed
  have kept := WorkerKept.refl en
  unfold workerDeltaElim at run
  iterate 2 worker_delta_side
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨left, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨right, _, run⟩ := bind_lift_ok run
  worker_delta_continue (
    have tail := worker_delta_defs own t ev c hst x _ left right calls ih _ _ _ run legal fixed
    rcases s with last | _
    case inr => exact kept.trans tail
    case inl =>
      change WorkerKept next last ∧ TEUCFrame.holds t ev c last at tail
      exact ⟨kept.trans tail.1, tail.2⟩)
  exact kept.trans (worker_delta_finish own t ev c hst x a _ calls ih _ _ _ run legal fixed)

set_option hygiene false in
local macro "worker_delta_chain" : tactic => `(tactic| (
  by_cases empty : budget = 0#u32
  case neg =>
    replace run := (evalWith_dite_neg empty).symm.trans run
    worker_step_stop
  replace run := (evalWith_dite_pos empty).symm.trans run
  by_cases unfolded : x.2.2.2 = true
  · replace run := (evalWith_dite_pos unfolded).symm.trans run
    worker_step_stop
  replace run := (evalWith_dite_neg unfolded).symm.trans run
  by_cases inactive : core.option.Option.is_none next.probe = true
  case neg =>
    replace run := (evalWith_dite_neg inactive).symm.trans run
    worker_step_stop
  replace run := (evalWith_dite_pos inactive).symm.trans run
  obtain ⟨⟨hit, e⟩, _, scan, run⟩ := bind_body_ok run
  have src := Ext.congruent_chain_src (evalTransferWF_of_teuc hst fixed) legal scan
  have kept : WorkerKept en e := kept.trans
    ⟨fun t ht h => (nbe.Engine.congruent_chain.phys_kept t _ _ _ _ src ht h).2,
      fun ctx ht hk h => (nbe.Engine.congruent_chain.names_kept ctx _ _ _ _ src ht hk h).2,
      (nbe.Engine.congruent_chain.key_kept _ _ _ _ _ src rfl).2⟩
  have fixed := (WF.nbe.Engine.congruent_chain.teuc_wf t ev c _ _ _ _ fixed src).2
  cases hit <;> worker_step_stop))

set_option hygiene false in
local macro "worker_delta_probe_branch" : tactic => `(tactic| (
  worker_step_require (same = true)
  worker_step_require (rank.1 > 0#u8)
  worker_budget_child
  cases r
  case Err => worker_step_stop
  rename_i b
  obtain ⟨_, cut⟩ := child.1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2.1
  by_cases yes : b = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    worker_step_stop
  replace run := (evalWith_dite_neg yes).symm.trans run
  worker_delta_continue worker_delta_chain
  worker_step_compare))

private theorem worker_delta_probe (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : ConvStepInput) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        WorkerKept en out.2) (workerDeltaProbe x en) := by
  intro calls ih q out rest run legal fixed
  unfold workerDeltaProbe at run
  worker_same_head
  worker_rank_read rank
  worker_delta_continue worker_delta_probe_branch
  worker_frame_child (exact kept)
  rename_i opt _
  cases opt
  case some => worker_step_stop
  exact kept.trans (worker_delta_elim own t ev c hst x (same, first) _ calls ih _ _ _ run legal fixed)

private theorem Worker.Engine.conv_delta (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : In Engine.conv_delta.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.conv_delta.index x)
      (members Engine.conv_delta.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.conv_delta own t ev c hst x)
  intro calls ih q out rest run legal ready
  let en := x.1
  worker_result_frame en out
  have kept := WorkerKept.refl en
  have fixed := ready.1
  rw [show members Engine.conv_delta.index = Engine.conv_delta.member from member_eq% Engine.conv_delta.index] at run
  unfold Engine.conv_delta.member at run
  iterate 2 worker_delta_side
  exact kept.trans (worker_delta_probe own t ev c hst x _ calls ih _ _ _ run legal fixed)

private noncomputable def workerAppNeutral := worker_eval_body appNeutral
private noncomputable def workerAppLambda := worker_eval_body appLambda
private noncomputable def workerAppRoute := worker_eval_body appRoute
private abbrev AppInput := In Engine.eval_app_loop3.index
private abbrev AppDone := core.result.Result nbe.V nbe.Fail × nbe.Engine
private abbrev AppLive := nbe.Engine × nbe.V × Usize
private def appFirst (x : AppInput) := x.2.2.2.2.1
private def appPacked (x : AppInput) := x.2.2.2.2.2.2.2.2.1
private def appEnv (x : AppInput) := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private def appCtx (x : AppInput) := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private def AppKept (x : AppInput) (last : nbe.Engine) : Prop :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t x.1 → KeepsPhys.keeps t (appFirst x) →
    KeepsPhys.keeps t (appPacked x) → KeepsPhys.keeps t last) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx x.1 → KeepsNames.keeps ctx (appFirst x) → KeepsNames.keeps ctx (appPacked x) →
    KeepsNames.keeps ctx (appEnv x) → KeepsNames.keeps ctx last) ∧
  (last.env, last.known, last.context, last.params, last.locals) =
    (x.1.env, x.1.known, x.1.context, x.1.params, x.1.locals)

private theorem app_kept {x : AppInput} {last : nbe.Engine} (front : WorkerKept x.1 last) : AppKept x last :=
  ⟨fun t ht h _ _ => front.1 t ht h, fun ctx ht hk h _ _ _ => front.2.1 ctx ht hk h, front.2.2⟩

private def appHeadNames (en : nbe.Engine) (head : nbe.Head) :=
  ∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx head

private def appRouteFrame (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (x : AppInput) (s : AppLive ⊕ AppDone) :=
  s.elim (fun p => WorkerKept x.1 p.1 ∧ TEUCFrame.holds t ev c p.1) (fun p => AppKept x p.2)

set_option hygiene false in
local macro "worker_app_slice" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, call, run⟩ := bind_call_ok run
  have tail := (ih _ _ _ _ _ call).2 legal
    (by repeat' first | exact fixed | exact he | exact hc | exact fixed.2.1 | exact fixed.2.2.1 | exact trivial | constructor)
  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  exact ⟨fun t ht h fp hp => (tail.2.1 t ht h fp hp h.2.2.2.1 h.2.2.2.2.1).2,
    fun ctx ht hk h fp hp e =>
      let hn := names ctx ht hk h
      (tail.2.2.1 ctx ht hk h fp hp hn hn e h.2.2.1 h.2.2.2.1 h.2.1).2,
    (tail.2.2.2 _ rfl (he.trans fixed.2.1.symm) (hc.trans fixed.2.2.1.symm) rfl rfl).2⟩))

private theorem worker_app_neutral (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : AppInput) (h : nbe.Head) (sp : U32) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        appEnv x = ev → appCtx x = c → appHeadNames x.1 h →
        appRouteFrame t ev c x out) (workerAppNeutral x h sp) := by
  intro calls ih q out rest run legal fixed he hc names
  unfold workerAppNeutral at run
  let i := x.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases small : i ≤ 4#usize
  · replace run := (evalWith_dite_pos small).symm.trans run
    worker_app_slice
  replace run := (evalWith_dite_neg small).symm.trans run
  by_cases fits : i ≤ nbe.SPINE
  · replace run := (evalWith_dite_pos fits).symm.trans run
    worker_app_slice
  replace run := (evalWith_dite_neg fits).symm.trans run
  worker_app_slice

private def appLambdaFrame (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (x : AppInput) (p : AppLive ⊕ AppDone) :=
  p.elim (fun p => WorkerKept x.1 p.1 ∧ TEUCFrame.holds t ev c p.1) (fun d => AppKept x d.2)

private theorem worker_app_lambda (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : AppInput) (dom : U32) (env₁ : nbe.EnvId) (body : U32) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        appRouteFrame t ev c x out) (workerAppLambda x dom env₁ body) := by
  intro calls ih q out rest run legal fixed
  let en := x.1
  have kept := WorkerKept.refl en
  unfold workerAppLambda at run
  obtain ⟨i, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  worker_frame_child (exact app_kept kept)
  obtain ⟨path, _, branch, run⟩ := MBody.evalWith_bind_ok run
  have chosen : path.elim (fun p => WorkerKept en p ∧ TEUCFrame.holds t ev c p)
      (appLambdaFrame t ev c x) := by
    by_cases zero : i = 0#usize
    · have run := (evalWith_dite_pos zero).symm.trans branch
      worker_step_stop
    obtain ⟨_, _, branch⟩ := bind_lift_ok ((evalWith_dite_neg zero).symm.trans branch)
    obtain ⟨_, _, read, branch⟩ := bind_body_ok branch
    obtain ⟨_, cut⟩ := body_prefix _ _ read
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨_, _, branch⟩ := bind_lift_ok branch
    obtain ⟨stop, _, branch⟩ := bind_lift_ok branch
    by_cases done : stop = true
    · have run := (evalWith_dite_pos done).symm.trans branch
      worker_step_stop
    have run := (evalWith_dite_neg done).symm.trans branch
    worker_frame_child (exact app_kept kept)
    worker_step_stop
  obtain ⟨result, _, step, finish⟩ := MBody.evalWith_bind_ok run
  have post : appLambdaFrame t ev c x result := by
    rcases path with first | _
    case inr =>
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      exact chosen
    change WorkerKept en first ∧ TEUCFrame.holds t ev c first at chosen
    have kept := chosen.1
    have fixed := chosen.2
    obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ branch
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨_, _, run⟩ := bind_lift_ok step
    worker_frame_child (exact app_kept kept)
    worker_step_stop
  obtain ⟨_, wrap, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok finish).1
  cases result <;> cases Result.ok_injective wrap <;> cases Result.ok_injective ret <;> exact post

private theorem worker_app_apply (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : AppInput) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        appRouteFrame t ev c x out) (workerAppRoute x .Unused) := by
  intro calls ih q out rest run legal fixed
  let en := x.1
  have kept := WorkerKept.refl en
  unfold workerAppRoute at run
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  iterate 2 worker_frame_child (exact app_kept kept)
  worker_step_stop

private theorem worker_app_route (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : AppInput) (node : nbe.Val) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        appEnv x = ev → appCtx x = c → (∀ h sp, node = .Neutral h sp → appHeadNames x.1 h) →
        appRouteFrame t ev c x out) (workerAppRoute x node) := by
  intro calls ih q out rest run legal fixed he hc names
  cases node with
  | Neutral h sp => exact worker_app_neutral own t ev c x h sp calls ih _ _ _ run legal fixed he hc (names _ _ rfl)
  | Lam dom env₁ body => exact worker_app_lambda own t ev c x dom env₁ body calls ih _ _ _ run legal fixed
  | _ => exact worker_app_apply own t ev c x calls ih _ _ _ run legal fixed

private def appOutEngine (p : Out Engine.eval_app_loop3.index) := p.elim Prod.snd Prod.snd

private theorem worker_app_tail (x y : AppInput) (out : Out Engine.eval_app_loop3.index)
    (tail : workerPhys Engine.eval_app_loop3.index y out ∧ workerNames Engine.eval_app_loop3.index y out ∧
      workerKey Engine.eval_app_loop3.index y out)
    (kept : WorkerKept x.1 y.1) (fp : appFirst y = appFirst x) (hp : appPacked y = appPacked x)
    (he : appEnv y = appEnv x) (hc : appCtx y = appCtx x)
    (envEq : appEnv x = x.1.env) (ctxEq : appCtx x = x.1.context) : AppKept x (appOutEngine out) := by
  unfold appFirst at fp
  unfold appPacked at hp
  unfold appEnv at he
  have phys := fun t ht h a b => tail.1 t ht (kept.1 t ht h) (fp.symm ▸ a) (hp.symm ▸ b)
  have names := fun ctx ht hk h a b e =>
    tail.2.1 ctx ht hk (kept.2.1 ctx ht hk h) (fp.symm ▸ a) (hp.symm ▸ b) (he.symm ▸ e)
  have key := tail.2.2 _ kept.2.2 (he.trans envEq) (hc.trans ctxEq)
  cases out <;> exact ⟨fun t ht h a b => (phys t ht h a b).2,
    fun ctx ht hk h a b e => (names ctx ht hk h a b e).2, key.2⟩

private theorem Worker.Engine.eval_app_loop3 (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : AppInput) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_app_loop3.index x)
      (members Engine.eval_app_loop3.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_app_loop3 own t ev c hst x)
  intro calls ih q out rest run legal ready
  suffices kept : AppKept x (appOutEngine out) by
    cases out <;> exact ⟨fun t ht h fp hp => ⟨by first | exact trivial | cases ‹AppDone›.1 <;> exact trivial,
      kept.1 t ht h fp hp⟩, fun ctx ht hk h fp hp e =>
        ⟨by first | exact trivial | cases ‹AppDone›.1 <;> exact trivial, kept.2.1 ctx ht hk h fp hp e⟩,
      fun k h _ _ => ⟨trivial, kept.2.2.trans h⟩⟩
  rw [show members Engine.eval_app_loop3.index = Engine.eval_app_loop3.member from
    member_eq% Engine.eval_app_loop3.index] at run
  unfold Engine.eval_app_loop3.member at run
  by_cases more : x.2.2.2.2.2.2.2.2.2.2.2.1 > 0#usize
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1
    exact app_kept (.refl _)
  obtain ⟨_, observe, run⟩ := bind_lift_ok ((evalWith_dite_pos more).symm.trans run)
  obtain ⟨node, read, run⟩ := bind_lift_ok run
  obtain ⟨route, _, step, run⟩ := MBody.evalWith_bind_ok run
  have he : appEnv x = ev := ready.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc : appCtx x = c := ready.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have post := worker_app_route own t ev c x node calls ih _ _ _ step legal ready.1 he hc (by
    intro h sp eq ctx ht hk names
    subst node
    exact view_names_val_fact ctx read (nbe.Engine.view.names_kept ctx _ _ observe ht hk names))
  obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have envEq := he.trans ready.1.2.1.symm
  have ctxEq := hc.trans ready.1.2.2.1.symm
  obtain ⟨_, ret, finish⟩ := bind_lift_ok run
  rcases route with first | _ <;> cases Result.ok_injective ret
  · change WorkerKept x.1 first.1 ∧ TEUCFrame.holds t ev c first.1 at post
    have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok finish)).2 legal ⟨post.2, ready.2⟩
    exact worker_app_tail x _ out tail.2 post.1 rfl rfl rfl rfl envEq ctxEq
  · cases Result.ok_injective (MBody.evalWith_lift_ok finish).1
    exact post

private noncomputable def workerUnaryApp := worker_eval_body unaryApp
private noncomputable def workerSpineApp := worker_eval_body spineApp
private abbrev EvalAppInput := In Engine.eval_app.index

private def workerNode (en : nbe.Engine) (node : scope_backend.PackedNode) :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t node) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx node)

private theorem worker_const_kind {k : scope_backend.PackedKind}
    (test : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k .Const = .ok true) :
    k = .Const := by
  cases k <;> first | rfl | cases Result.ok_injective test

set_option hygiene false in
local macro "worker_const_head " facts:ident : tactic => `(tactic| (
  have kind := (packed_kind_fact t getKind).trans (worker_const_kind (check.trans (congrArg Result.ok yes)))
  obtain ⟨⟨head, self⟩, _, hd, run⟩ := bind_body_ok run
  have src := Ext.eval_const_head_src (evalTransferWF_of_teuc hst fixed) legal hd
  have kept : WorkerKept en self :=
    ⟨fun t ht h => (nbe.Engine.eval_const_head.phys_kept t _ _ _ _ _ src ht h ($facts.1 t ht h)).2,
      fun ctx ht hk h => (nbe.Engine.eval_const_head.names_kept ctx _ _ _ _ _ src ht hk h ($facts.2 ctx ht hk h) kind).2,
      (nbe.Engine.eval_const_head.key_kept _ _ _ _ _ _ src rfl).2⟩
  have names : appHeadNames en head := fun ctx ht hk h =>
    (nbe.Engine.eval_const_head.names_kept ctx _ _ _ _ _ src ht hk h ($facts.2 ctx ht hk h) kind).1
  obtain ⟨_, cut⟩ := body_prefix _ _ hd
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := (WF.nbe.Engine.eval_const_head.teuc_wf t ev c _ _ _ _ _ fixed src).2))

set_option hygiene false in
local macro "worker_unary_neutral" : tactic => `(tactic| (
  obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  obtain ⟨⟨_, _⟩, mk, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact ⟨fun t ht h => (nbe.Engine.neutral_apply_head.phys_kept t _ _ _ _ mk ht (kept.1 t ht h)).2,
    fun ctx ht hk h => (nbe.Engine.neutral_apply_head.names_kept ctx _ _ _ _ mk ht hk
      (kept.2.1 ctx ht hk h) (names ctx ht hk h)).2,
    (nbe.Engine.neutral_apply_head.key_kept _ _ _ _ _ mk kept.2.2).2⟩))

private theorem worker_unary_app (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : EvalAppInput) (fp : scope_backend.PackedNode) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        workerNode x.1 fp → WorkerKept x.1 out.2) (workerUnaryApp x fp true rfl) := by
  intro calls ih q out rest run legal fixed facts
  let en := x.1
  unfold workerUnaryApp at run
  obtain ⟨_, getKind, run⟩ := bind_lift_ok run
  obtain ⟨constant, check, run⟩ := bind_lift_ok run
  by_cases yes : constant = true
  · replace run := (evalWith_dite_pos yes).symm.trans run
    worker_const_head facts
    worker_frame_child (exact kept)
    have ret := (MBody.evalWith_lift_ok run).1
    worker_unary_neutral
  replace run := (evalWith_dite_neg yes).symm.trans run
  have kept := WorkerKept.refl en
  iterate 2 worker_frame_child (exact kept)
  refine kept.trans ?_
  worker_step_tail

set_option hygiene false in
local macro "worker_const_resume" : tactic => `(tactic| (
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok resume)).2 legal
    (by repeat' first | exact fixed | exact trivial | constructor)
  exact ⟨fun t ht h => (tail.2.1 t ht (kept.1 t ht h)).2,
    fun ctx ht hk h => (tail.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h) (names ctx ht hk h)).2,
    (tail.2.2.2 _ kept.2.2).2⟩))

private theorem worker_spine_app (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : EvalAppInput) (fp : scope_backend.PackedNode) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        workerNode x.1 fp → WorkerKept x.1 out.2) (workerSpineApp x fp false (by decide)) := by
  intro calls ih q out rest run legal fixed facts
  let en := x.1
  have ready := fixed
  unfold workerSpineApp at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨pair, _, run⟩ := bind_lift_ok run
  obtain ⟨buf, _, run⟩ := bind_lift_ok run
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨⟨⟨idx, hp, args⟩, back⟩, _, peel, run⟩ := bind_body_ok run
  have src := Ext.view_peel_apps_from_src (evalTransferWF_of_teuc hst fixed) observe legal peel
  have packed : workerNode en hp :=
    ⟨fun t ht h => (nbe.View.peel_apps_from.phys_kept t _ _ _ _ _ _ src ht
      (nbe.Engine.view.phys_kept t en view observe ht h)).1.2.1,
      fun ctx ht hk h => (nbe.View.peel_apps_from.names_kept ctx _ _ _ _ _ _ src ht hk
        (nbe.Engine.view.names_kept ctx en view observe ht hk h)).1.2.1⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ peel
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, getKind, run⟩ := bind_lift_ok run
  obtain ⟨constant, check, run⟩ := bind_lift_ok run
  by_cases yes : constant = true
  case neg =>
    replace run := (evalWith_dite_neg yes).symm.trans run
    have kept := WorkerKept.refl en
    worker_frame_child (exact kept)
    obtain ⟨s, _, loop, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ loop).2 legal
      ⟨fixed, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ready.2.1, ready.2.2.1⟩
    have phys := fun t ht h => post.2.1 t ht (kept.1 t ht h) (facts.1 t ht h) (packed.1 t ht h)
    have names := fun ctx ht hk h =>
      post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h) (facts.2 ctx ht hk h) (packed.2 ctx ht hk h) h.2.1
    have key := post.2.2.2 _ kept.2.2 rfl rfl
    cases s <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    all_goals exact ⟨fun t ht h => (phys t ht h).2, fun ctx ht hk h => (names ctx ht hk h).2, key.2⟩
  replace run := (evalWith_dite_pos yes).symm.trans run
  worker_const_head packed
  by_cases small : args.len ≤ 4#usize
  · have resume := (evalWith_dite_pos small).symm.trans run
    worker_const_resume
  have resume := (evalWith_dite_neg small).symm.trans run
  by_cases fits : args.len ≤ nbe.SPINE
  · replace resume := (evalWith_dite_pos fits).symm.trans resume
    worker_const_resume
  replace resume := (evalWith_dite_neg fits).symm.trans resume
  worker_const_resume

private theorem Worker.Engine.eval_app (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : EvalAppInput) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.eval_app.index x)
      (members Engine.eval_app.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.eval_app own t ev c hst x)
  intro calls ih q out rest run legal ready
  let en := x.1
  let firstF := x.2.2.1
  worker_result_frame en out
  rw [show members Engine.eval_app.index = Engine.eval_app.member from member_eq% Engine.eval_app.index] at run
  unfold Engine.eval_app.member at run
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨packed, _, read, run⟩ := bind_body_ok run
  worker_packed_facts firstF
  have node : workerNode en packed := ⟨fun t ht h => (facts.1 t ht h).2, facts.2⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨b, _, run⟩ := bind_lift_ok run
  cases b
  · exact worker_spine_app own t ev c hst x packed calls ih _ _ _ ((evalWith_dite_neg (by decide : false ≠ true)).symm.trans run)
      legal ready.1 node
  exact worker_unary_app own t ev c hst x packed calls ih _ _ _ ((evalWith_dite_pos (rfl : true = true)).symm.trans run)
    legal ready.1 node

open Lean Meta Elab Term in
private def workerSpinePart (fn phase : Name) : MetaM Expr := do
  let some e := (← getConstInfo fn).value? | throwError "missing spine body"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let yes := (``dite, 1)
  let left := (``Sum.casesOn, 1)
  let arg := [step, step, start]
  let body := [step, step, step, start, left]
  if phase == `arg then return ← workerSelect e arg
  if phase == `check then return ← workerSelect e (arg ++ [yes, step, start, left])
  if phase == `body then return ← workerSelect e body
  if phase == `push then return ← workerSelect e (body ++ [step, step, step, step, start])
  if phase == `finish then return ← workerSelect e (body ++ [step, step, step, step, step, start, left])
  throwError "unknown spine phase"

open Lean Meta Elab Term in
local elab "worker_first_spine " phase:ident : term =>
  workerSpinePart ``Engine.infer_compound_loop1_loop1.member phase.getId
open Lean Meta Elab Term in
local elab "worker_second_spine " phase:ident : term =>
  workerSpinePart ``Engine.infer_compound_loop1_loop2.member phase.getId

private noncomputable def worker_first_arg := worker_first_spine arg
private noncomputable def worker_first_check := worker_first_spine check
private noncomputable def worker_first_body := worker_first_spine body
private noncomputable def worker_first_push := worker_first_spine push
private noncomputable def worker_first_finish := worker_first_spine finish
private noncomputable def worker_second_arg := worker_second_spine arg
private noncomputable def worker_second_check := worker_second_spine check
private noncomputable def worker_second_body := worker_second_spine body
private noncomputable def worker_second_push := worker_second_spine push
private noncomputable def worker_second_finish := worker_second_spine finish

private abbrev WorkerSpineArg := nbe.Engine × Usize × nbe.EnvId × Usize × U32 × U32
private abbrev WorkerSpineBuffer := nbe.Engine × nbe.EnvId × Std.Array nbe.V 16#usize × Usize
private abbrev WorkerSpineError := core.result.Result nbe.V nbe.Fail × nbe.Engine

private abbrev WorkerFlushFn :=
  core.slice.iter.Iter nbe.V → nbe.Engine → nbe.EnvId → Result (nbe.Engine × nbe.EnvId)

private def WorkerFlush (f : WorkerFlushFn) : Prop :=
  ∀ iter en parent out, f iter en parent = .ok out →
    WorkerKept en out.1 ∧ ∀ t ev c, TEUCFrame.holds t ev c en → TEUCFrame.holds t ev c out.1

private theorem worker_flush_adm : Lean.Order.admissible WorkerFlush := by
  unfold WorkerFlush
  admissible_call_eq_ok

private theorem worker_flush_step (f : WorkerFlushFn) (ih : WorkerFlush f) :
    WorkerFlush (fun iter en parent => do
      let (o, it) ← core.slice.iter.IteratorSliceIter.next iter
      match o with
      | none => .ok (en, parent)
      | some v => do
        let (p, next) ← nbe.Engine.extend en parent v
        f it next p) := by
  intro iter en parent out run
  obtain ⟨⟨o, it⟩, _, run⟩ := bind_eq_ok run
  cases o
  case none =>
    cases Result.ok_injective run
    exact ⟨WorkerKept.refl en, fun _ _ _ h => h⟩
  obtain ⟨⟨p, next⟩, grow, run⟩ := bind_eq_ok run
  have tail := ih it next p out run
  have kept : WorkerKept en next :=
    ⟨fun t ht h => (nbe.Engine.extend.phys_kept t _ _ _ _ grow ht h).2,
      fun ctx ht hk h => (nbe.Engine.extend.names_kept ctx _ _ _ _ grow ht hk h).2,
      (nbe.Engine.extend.key_kept _ _ _ _ _ grow rfl).2⟩
  exact ⟨kept.trans tail.1, fun t ev c h =>
    tail.2 t ev c (WF.nbe.Engine.extend.teuc_wf t ev c _ _ _ _ h grow).2⟩

-- The generated iterators differ only in their fixed captures.
open Lean Meta Elab Term in
local elab "worker_flush% " h:ident : term => do
  let run ← elabTerm h none
  let some (_, lhs, rhs) := (← inferType run).eq? | throwError "expected iterator equation"
  let lhs := lhs.consumeMData.headBeta
  let fn := lhs.getAppFn.constName!
  let args := physFrameArgs lhs.getAppArgs (← physFrameParameters fn)
  let fixed := args.size - 3
  let proof := mkAppN (mkConst (fn ++ `fixpoint_induct)) (args.extract 0 fixed)
  let proof := mkApp3 proof (mkConst ``WorkerFlush) (mkConst ``worker_flush_adm) (mkConst ``worker_flush_step)
  return mkApp2 (mkAppN proof (args.extract fixed args.size)) rhs.appArg! run

private def WorkerCarry (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en next : nbe.Engine) := TEUCFrame.holds t ev c next ∧ WorkerKept en next

private def WorkerBufferPost (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (out : WorkerSpineBuffer ⊕ WorkerSpineError) :=
  out.elim (fun buf => WorkerCarry t ev c en buf.1) (fun err => WorkerKept en err.2)

set_option hygiene false in
local macro "worker_spine_value" : tactic => `(tactic| (
  by_cases active : (bit != 0#u64) = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg active).symm.trans step)).1
    exact ⟨ready, WorkerKept.refl en⟩
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_pos active).symm.trans step)
  have child := (ih _ _ _ _ _ call).2 legal ⟨ready, trivial, trivial⟩
  have kept : WorkerKept en next := ⟨fun t ht h => (child.2.1 t ht h).2,
    fun ctx ht hk h => (child.2.2.1 ctx ht hk h).2, (child.2.2.2 _ rfl).2⟩
  cases r <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  all_goals first | exact kept | exact ⟨child.1.2, kept⟩))

set_option hygiene false in
local macro "worker_spine_flush" : tactic => `(tactic| (
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  rcases s with ⟨cur, v⟩ | _
  case inr =>
    cases Result.ok_injective ret
    exact post
  change WorkerCarry t ev c en cur at post
  obtain ⟨⟨next, _, _⟩, flush, ret⟩ := bind_eq_ok ret
  iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  split at flush
  · obtain ⟨_, _, flush⟩ := bind_eq_ok flush
    obtain ⟨⟨_, _⟩, loop, flush⟩ := bind_eq_ok flush
    cases Result.ok_injective flush
    have tail := worker_flush% loop
    exact ⟨tail.2 t ev c post.1, post.2.trans tail.1⟩
  cases Result.ok_injective flush
  exact post))

set_option hygiene false in
local macro "worker_spine_push " fn:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready
  unfold $fn at run
  let en := arg.1
  by_cases zero : bound = 0#u16
  · obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans run)
    iterate 2 obtain ⟨_, _, ret⟩ := bind_eq_ok ret
    cases Result.ok_injective ret
    exact ⟨ready, WorkerKept.refl en⟩
  replace run := (evalWith_dite_neg zero).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨mask, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨bit, _, run⟩ := bind_lift_ok run
  obtain ⟨s, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post : s.elim (fun p => WorkerCarry t ev c en p.1) (fun err => WorkerKept en err.2) := by
    worker_spine_value
  worker_spine_flush))

private theorem worker_first_push_frame (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.infer_compound_loop1_loop1.index)
    (arg : WorkerSpineArg) (bp : scope_backend.PackedNode) (bound : U16) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c arg.1 →
        WorkerBufferPost t ev c arg.1 out) (worker_first_push x arg bp bound) := by
  worker_spine_push worker_first_push

private theorem worker_second_push_frame (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.infer_compound_loop1_loop2.index)
    (arg : WorkerSpineArg) (bp : scope_backend.PackedNode) (bound : U16) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c arg.1 →
        WorkerBufferPost t ev c arg.1 out) (worker_second_push x arg bp bound) := by
  worker_spine_push worker_second_push

private abbrev WorkerSpineDomain := nbe.Engine × nbe.EnvId × Usize × nbe.V

private def WorkerMismatch (en next : nbe.Engine) (e a : U32) :=
  ∀ t, TermsPhysOK t → e.val < termLen t.scope → a.val < termLen t.scope →
    KeepsPhys.keeps t en → KeepsPhys.keeps t next

private def WorkerCheckedExit (en next : nbe.Engine) (e a : U32) :=
  WorkerMismatch en next e a ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → KeepsNames.keeps ctx next) ∧
  (next.env, next.known, next.context, next.params, next.locals) =
    (en.env, en.known, en.context, en.params, en.locals)

private theorem WorkerKept.checked {en next : nbe.Engine} (kept : WorkerKept en next) (e a : U32) :
    WorkerCheckedExit en next e a := ⟨fun t ht _ _ => kept.1 t ht, kept.2⟩

private def WorkerCheckPost (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (e a : U32) (s : WorkerSpineError ⊕ WorkerSpineError ⊕ WorkerSpineArg) :=
  s.elim (fun err => WorkerCheckedExit en err.2 e a)
    (fun r => r.elim (fun err => WorkerCheckedExit en err.2 e a) (fun arg => WorkerCarry t ev c en arg.1))

set_option hygiene false in
local macro "worker_spine_mismatch" : tactic => `(tactic| (
  obtain ⟨⟨r, last⟩, _, retry, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ retry).2 (allReplies_suffix (cut ▸ legal)) ⟨carried.1, trivial, trivial, trivial⟩
  have kept : WorkerKept en last := carried.2.trans ⟨fun t ht h => (post.2.1 t ht h).2,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  cases r
  case Err =>
    cases Result.ok_injective ret
    exact kept.checked _ _
  obtain ⟨⟨_, _⟩, diag, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact ⟨fun t ht he ha h =>
      (nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ diag ht (kept.1 t ht h) ⟨he, ha⟩).2,
    fun ctx ht hk h =>
      (nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ diag ht hk (kept.2.1 ctx ht hk h) trivial).2,
    (nbe.diagnostic.Engine.diagnostic'.key_kept _ _ _ _ diag kept.2.2).2⟩))

set_option hygiene false in
local macro "worker_spine_restore" : tactic => `(tactic| (
  rename_i yes _
  by_cases pass : yes = true
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos pass).symm.trans run)).1
    exact ⟨post.1.2, kept⟩
  replace run := (evalWith_dite_neg pass).symm.trans run
  obtain ⟨_, cut⟩ := (ih _ _ _ _ _ call).1
  obtain ⟨⟨cur, _⟩, restore, run⟩ := bind_lift_ok run
  have carried : WorkerCarry t ev c en cur := by
    split at restore
    case h_1 =>
      cases Result.ok_injective restore
      exact ⟨post.1.2, kept⟩
    iterate 2 obtain ⟨_, _, restore⟩ := bind_eq_ok restore
    obtain ⟨⟨_, _⟩, loop, restore⟩ := bind_eq_ok restore
    cases Result.ok_injective restore
    have tail := worker_flush% loop
    exact ⟨tail.2 t ev c post.1.2, kept.trans tail.1⟩
  worker_spine_mismatch))

set_option hygiene false in
local macro "worker_spine_compare" : tactic => `(tactic| (
  obtain ⟨pair, _, compare, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨r, next⟩, _, call, compare⟩ := bind_call_ok compare
  obtain ⟨ret, rfl⟩ := MBody.evalWith_lift_ok compare
  cases Result.ok_injective ret
  have post := (ih _ _ _ _ _ call).2 legal ⟨post.1.2, trivial, trivial⟩
  have kept : WorkerKept en next := kept.trans ⟨fun t ht h => (post.2.1 t ht h).2,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kept.checked _ _
  worker_spine_restore))

set_option hygiene false in
local macro "worker_spine_check_arg " fn:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready
  unfold $fn at run
  let en := dom.1
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨r, first⟩, _, step, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ step).2 legal ⟨ready, trivial, trivial, trivial⟩
  have kept : WorkerKept en first := ⟨fun t ht h => (post.2.1 t ht h).2,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
  cases r
  case Err =>
    obtain ⟨_, liftRun, run⟩ := bind_lift_ok run
    cases Result.ok_injective liftRun
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kept.checked _ _
  obtain ⟨_, cut⟩ := (ih _ _ _ _ _ step).1
  have legal := allReplies_suffix (cut ▸ legal)
  worker_spine_compare))

private theorem worker_first_check_frame (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.infer_compound_loop1_loop1.index)
    (idx : Usize) (a : U32) (dom : WorkerSpineDomain) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c dom.1 →
        WorkerCheckPost t ev c dom.1 x.2.2.2.1 a out) (worker_first_check x idx a dom) := by
  worker_spine_check_arg worker_first_check

private theorem worker_second_check_frame (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.infer_compound_loop1_loop2.index)
    (idx : Usize) (a : U32) (dom : WorkerSpineDomain) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c dom.1 →
        WorkerCheckPost t ev c dom.1 x.2.2.2.1 a out) (worker_second_check x idx a dom) := by
  worker_spine_check_arg worker_second_check

private theorem WorkerKept.thenChecked {en cur next : nbe.Engine} {e a : U32}
    (kept : WorkerKept en cur) (tail : WorkerCheckedExit cur next e a) :
    WorkerCheckedExit en next e a :=
  ⟨fun t ht he ha h => tail.1 t ht he ha (kept.1 t ht h),
    fun ctx ht hk h => tail.2.1 ctx ht hk (kept.2.1 ctx ht hk h), tail.2.2.trans kept.2.2⟩

private def WorkerArgPost (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (e a : U32) (out : WorkerSpineArg ⊕ WorkerSpineError) :=
  out.elim (fun arg => WorkerCarry t ev c en arg.1) (fun err => WorkerCheckedExit en err.2 e a)

set_option hygiene false in
local macro "worker_domain_call" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal (by repeat' first | exact ready | exact trivial | constructor)
  have kept : WorkerKept en next := ⟨fun t ht h => (post.2.1 t ht h).2,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
  cases r <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  all_goals first | exact kept | exact ⟨post.1.2, kept⟩))

set_option hygiene false in
local macro "worker_spine_domain" : tactic => `(tactic| (
  have run := step
  by_cases empty : x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#usize
  · replace run := (evalWith_dite_pos empty).symm.trans run
    first
    | worker_domain_call
    | by_cases missing : core.option.Option.is_none x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = true
      · replace run := (evalWith_dite_pos missing).symm.trans run
        worker_domain_call
      replace run := (evalWith_dite_neg missing).symm.trans run
      worker_domain_call
  replace run := (evalWith_dite_neg empty).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next, _, _⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨ready, trivial, trivial, trivial, trivial⟩
  have kept : WorkerKept en next := ⟨fun t ht h => (post.2.1 t ht h).2.1,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2.1, (post.2.2.2 _ rfl).2.1⟩
  cases r <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  all_goals first | exact kept | exact ⟨post.1.2.1, kept⟩))

set_option hygiene false in
local macro "worker_spine_map " checkArg:ident : tactic => `(tactic| (
  obtain ⟨s, _, branch, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  have checked : WorkerCheckPost t ev c en x.2.2.2.1 a s := by
    rcases route with dom | err
    case inr =>
      cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
      exact WorkerKept.checked post _ _
    obtain ⟨_, cut⟩ := member_prefix (fun j y a w b call => (ih j y a w b call).1) _ _ step
    change WorkerCarry t ev c en dom.1 at post
    have tail := $checkArg own t ev c x idx a dom calls ih _ _ _ branch (allReplies_suffix (cut ▸ legal)) post.1
    rcases s with _ | _ | arg
    · exact post.2.thenChecked tail
    · exact post.2.thenChecked tail
    change WorkerCarry t ev c dom.1 arg.1 at tail
    exact ⟨tail.1, post.2.trans tail.2⟩
  obtain ⟨_, mapRun, ret⟩ := bind_eq_ok ret
  rcases s with _ | _ | _ <;> cases Result.ok_injective mapRun <;> cases Result.ok_injective ret <;> exact checked))

set_option hygiene false in
local macro "worker_spine_arg " fn:ident checkArg:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready
  let en := x.1
  unfold $fn at run
  by_cases check : x.2.1 = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans run)).1
    exact ⟨ready, WorkerKept.refl en⟩
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok ((evalWith_dite_pos check).symm.trans run)
  have post : route.elim (fun dom => WorkerCarry t ev c en dom.1) (fun err => WorkerKept en err.2) := by
    worker_spine_domain
  worker_spine_map $checkArg))

private theorem worker_first_arg_frame (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.infer_compound_loop1_loop1.index) (idx : Usize) (a : U32) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        WorkerArgPost t ev c x.1 x.2.2.2.1 a out) (worker_first_arg x idx a) := by
  worker_spine_arg worker_first_arg worker_first_check_frame

private theorem worker_second_arg_frame (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.infer_compound_loop1_loop2.index) (idx : Usize) (a : U32) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c x.1 →
        WorkerArgPost t ev c x.1 x.2.2.2.1 a out) (worker_second_arg x idx a) := by
  worker_spine_arg worker_second_arg worker_second_check_frame

private abbrev WorkerSpineDone := nbe.Engine × nbe.Ty × Usize

private def WorkerSpineTransfer (i : _) (x : In i) (out : Out i) :=
  workerPhys i x out ∧ workerNames i x out ∧ workerKey i x out

private def WorkerSpinePost (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (i : _) (x : In i) (en : nbe.Engine) (s : WorkerSpineError ⊕ In i ⊕ WorkerSpineDone) :=
  s.elim (fun err => WorkerKept en err.2) (fun r => r.elim
    (fun next => L014InTEUC t ev c i next ∧
      ∀ out, WorkerSpineTransfer i next out → WorkerSpineTransfer i x out)
    (fun done => WorkerKept en done.1 ∧
      ∀ t, TermsPhysOK t → KeepsPhys.keeps t en → KeepsPhys.keeps t done.2.1))

set_option hygiene false in
local macro "worker_spine_recur" : tactic => `(tactic| (
  refine ⟨⟨carried.1, ready.2⟩, ?_⟩
  intro result tail
  rcases tail with ⟨phys, names, key⟩
  refine ⟨?_, ?_, ?_⟩
  · first
    | exact fun t ht h p hp ty _ s s1 s3 s4 s6 s7 he ha _ =>
        phys t ht (carried.2.1 t ht h) p hp ty (fun _ _ => trivial) s s1 s3 s4 s6 s7 he ha
          (fun _ eq => by cases eq; exact (facts.1 t ht h).1)
    | exact fun t ht h p hp ty _ s s1 s3 s4 he ha _ =>
        phys t ht (carried.2.1 t ht h) p hp ty (fun _ _ => trivial) s s1 s3 s4 he ha
          (fun _ eq => by cases eq; exact (facts.1 t ht h).1)
  · exact fun ctx ht hk h p hp _ =>
      names ctx ht hk (carried.2.2.1 ctx ht hk h) p hp (fun _ _ => trivial)
  exact fun k h => key k (carried.2.2.2.trans h)))

set_option hygiene false in
local macro "worker_spine_stop" : tactic => `(tactic| (
  by_cases zero : buf.2.2.2 = 0#usize
  · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans run)).1
    exact ⟨carried.2, fun t ht h => (facts.1 t ht h).1⟩
  obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_neg zero).symm.trans run)
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨carried.1, trivial, trivial, trivial⟩
  have kept : WorkerKept x.1 next := carried.2.trans ⟨fun t ht h => (post.2.1 t ht h).2,
    fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
  cases r <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  all_goals first | exact kept | exact ⟨kept, fun _ _ _ => trivial⟩))

set_option hygiene false in
local macro "worker_spine_finish " fn:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready carried facts
  unfold $fn at run
  obtain ⟨choice, test, run⟩ := bind_lift_ok run
  cases choice
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    split at test
    case isFalse => cases Result.ok_injective test
    iterate 2 obtain ⟨_, _, test⟩ := bind_eq_ok test
    split at test
    case isFalse => cases Result.ok_injective test
    obtain ⟨⟨_, _⟩, _, test⟩ := bind_eq_ok test
    cases Result.ok_injective test
    worker_spine_recur
  worker_spine_stop))

private theorem worker_first_finish_frame (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.infer_compound_loop1_loop1.index)
    (arg : WorkerSpineArg) (bp : scope_backend.PackedNode) (buf : WorkerSpineBuffer) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.infer_compound_loop1_loop1.index x → WorkerCarry t ev c x.1 buf.1 →
        WorkerPacked x.1 x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 bp →
        WorkerSpinePost t ev c Engine.infer_compound_loop1_loop1.index x x.1 out)
      (worker_first_finish x arg bp buf) := by
  worker_spine_finish worker_first_finish

private theorem worker_second_finish_frame (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.infer_compound_loop1_loop2.index)
    (arg : WorkerSpineArg) (bp : scope_backend.PackedNode) (buf : WorkerSpineBuffer) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.infer_compound_loop1_loop2.index x → WorkerCarry t ev c x.1 buf.1 →
        WorkerPacked x.1 x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 bp →
        WorkerSpinePost t ev c Engine.infer_compound_loop1_loop2.index x x.1 out)
      (worker_second_finish x arg bp buf) := by
  worker_spine_finish worker_second_finish

set_option hygiene false in
local macro "worker_spine_buffer " push:ident finish:ident : tactic => `(tactic| (
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post := $push own t ev c x arg packed bound calls ih _ _ _ step legal start.1
  obtain ⟨s, _, branch, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  have same : s = out := by cases s <;> exact Result.ok_injective ret
  subst out
  rcases route with buf | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
    exact start.2.trans post
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ step
  change WorkerCarry t ev c en buf.1 at post
  exact $finish own t ev c x arg packed buf calls ih _ _ _ branch (allReplies_suffix (cut ▸ legal))
    ready ⟨post.1, start.2.trans post.2⟩ node))

set_option hygiene false in
local macro "worker_spine_body " fn:ident push:ident finish:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready start
  let en := arg.1
  let body := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold $fn at run
  obtain ⟨view, observe, run⟩ := bind_lift_ok run
  obtain ⟨packed, _, read, run⟩ := bind_body_ok run
  worker_packed_facts body
  have node : WorkerPacked x.1 body packed :=
    ⟨fun t ht h => facts.1 t ht (start.2.1 t ht h),
      fun ctx ht hk h => facts.2 ctx ht hk (start.2.2.1 ctx ht hk h)⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨bound, _, run⟩ := bind_lift_ok run
  worker_spine_buffer $push $finish))

private theorem worker_first_body_frame (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.infer_compound_loop1_loop1.index) (arg : WorkerSpineArg) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.infer_compound_loop1_loop1.index x → WorkerCarry t ev c x.1 arg.1 →
        WorkerSpinePost t ev c Engine.infer_compound_loop1_loop1.index x x.1 out)
      (worker_first_body x arg) := by
  worker_spine_body worker_first_body worker_first_push_frame worker_first_finish_frame

private theorem worker_second_body_frame (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : In Engine.infer_compound_loop1_loop2.index) (arg : WorkerSpineArg) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.infer_compound_loop1_loop2.index x → WorkerCarry t ev c x.1 arg.1 →
        WorkerSpinePost t ev c Engine.infer_compound_loop1_loop2.index x x.1 out)
      (worker_second_body x arg) := by
  worker_spine_body worker_second_body worker_second_push_frame worker_second_finish_frame

set_option hygiene false in
local macro "worker_spine_error " err:term : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_⟩
  · intro t ht h
    first
    | exact fun _ _ _ _ _ _ _ _ _ _ he ha _ =>
        ⟨by cases ($err).1 <;> trivial, checked.1 t ht he (ha a (slice_index_mem_fact t read)) h⟩
    | exact fun _ _ _ _ _ _ _ _ he ha _ =>
        ⟨by cases ($err).1 <;> trivial, checked.1 t ht he (ha a (slice_index_mem_fact t read)) h⟩
  · intro ctx ht hk h
    repeat' intro
    exact ⟨by cases ($err).1 <;> trivial, checked.2.1 ctx ht hk h⟩
  intro k h
  repeat' intro
  exact ⟨trivial, checked.2.2.trans h⟩))

set_option hygiene false in
local macro "worker_spine_return" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_⟩
  · intro t ht h
    repeat' intro
    exact ⟨kept.1 t ht h, bound t ht h, trivial⟩
  · intro ctx ht hk h
    repeat' intro
    exact ⟨kept.2.1 ctx ht hk h, trivial, trivial⟩
  intro k h
  repeat' intro
  exact ⟨kept.2.2.trans h, trivial, trivial⟩))

set_option hygiene false in
local macro "worker_spine_resume " bodyStep:ident : tactic => `(tactic| (
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  have bodyPost := $bodyStep own t ev c x arg calls ih _ _ _ branch legal ready post
  rcases s with err | next | done
  case inr.inl =>
    obtain ⟨_, after⟩ := member_prefix consumed _ _ branch
    obtain ⟨fixed, transfer⟩ := bodyPost
    have tail := ih _ _ _ _ _ (MBody.evalWith_call_ok resume)
    exact transfer out (tail.2 (allReplies_suffix (after ▸ legal)) fixed).2
  case inl =>
    cases Result.ok_injective (MBody.evalWith_lift_ok resume).1
    have checked := WorkerKept.checked bodyPost x.2.2.2.1 a
    worker_spine_error err
  cases Result.ok_injective (MBody.evalWith_lift_ok resume).1
  obtain ⟨kept, bound⟩ := bodyPost
  worker_spine_return))

set_option hygiene false in
local macro "worker_spine_loop " fn:ident argStep:ident bodyStep:ident : tactic => `(tactic| (
  intro calls ih q out rest run legal ready
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold $fn at run
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  obtain ⟨a, read, run⟩ := bind_lift_ok run
  obtain ⟨route, mid, step, run⟩ := MBody.evalWith_bind_ok run
  have post := $argStep own t ev c x idx a calls ih _ _ _ step legal ready.1
  obtain ⟨s, _, branch, resume⟩ := MBody.evalWith_bind_ok run
  rcases route with arg | err
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
    cases Result.ok_injective (MBody.evalWith_lift_ok resume).1
    change WorkerCheckedExit x.1 err.2 x.2.2.2.1 a at post
    have checked := post
    worker_spine_error err
  worker_spine_resume $bodyStep))

private theorem Worker.Engine.infer_compound_loop1_loop1 (own : Option InputId) (t : term.Terms)
    (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev)
    (x : In Engine.infer_compound_loop1_loop1.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.infer_compound_loop1_loop1.index x)
      (members Engine.infer_compound_loop1_loop1.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.infer_compound_loop1_loop1 own t ev c hst x)
  rw [show members Engine.infer_compound_loop1_loop1.index = Engine.infer_compound_loop1_loop1.member from
    member_eq% Engine.infer_compound_loop1_loop1.index]
  worker_spine_loop Engine.infer_compound_loop1_loop1.member worker_first_arg_frame worker_first_body_frame

private theorem Worker.Engine.infer_compound_loop1_loop2 (own : Option InputId) (t : term.Terms)
    (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev)
    (x : In Engine.infer_compound_loop1_loop2.index) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.infer_compound_loop1_loop2.index x)
      (members Engine.infer_compound_loop1_loop2.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.infer_compound_loop1_loop2 own t ev c hst x)
  rw [show members Engine.infer_compound_loop1_loop2.index = Engine.infer_compound_loop1_loop2.member from
    member_eq% Engine.infer_compound_loop1_loop2.index]
  worker_spine_loop Engine.infer_compound_loop1_loop2.member worker_second_arg_frame worker_second_body_frame

open Lean Meta Elab Term in
local elab "worker_pi_part " phase:ident : term => do
  let some e := (← getConstInfo ``Engine.infer_compound_loop1.member).value? | throwError "missing infer loop"
  let step := (``MBody.bind, 0)
  let start := (``MBody.bind, 1)
  let yes := (``dite, 1)
  let left := (``Sum.casesOn, 1)
  let pi := [yes, step, start, (``core.result.Result.casesOn, 1), (``Option.casesOn, 0), start]
  let term := pi ++ [(``nbe.Pi.casesOn, 2)]
  match phase.getId with
  | `pi => workerSelect e pi
  | `term => workerSelect e term
  | `closure => workerSelect e (pi ++ [(``nbe.Pi.casesOn, 1)])
  | `value => workerSelect e (pi ++ [(``nbe.Pi.casesOn, 0)])
  | `single => workerSelect e (term ++ [step, yes, step, step, start, left])
  | _ => throwError "unknown pi phase"

private noncomputable def workerPi_pi := worker_pi_part pi
private noncomputable def workerPi_term := worker_pi_part term
private noncomputable def workerPi_closure := worker_pi_part closure
private noncomputable def workerPi_value := worker_pi_part value
private noncomputable def workerPi_single := worker_pi_part single

private abbrev WorkerPiInput := In Engine.infer_compound_loop1.index

private theorem worker_pi_single (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : WorkerPiInput) (env₁ : nbe.EnvId) (b : U32) (arg : nbe.Engine × U32) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c arg.1 →
        WorkerKept arg.1 out.2) (workerPi_single x env₁ b arg) := by
  intro calls ih q out rest run legal ready
  let en := arg.1
  unfold workerPi_single at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨bound, _, run⟩ := bind_lift_ok run
  by_cases zero : bound = 0#u16
  · replace run := (evalWith_dite_pos zero).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    have post := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 legal ⟨ready, trivial, trivial⟩
    exact ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  replace run := (evalWith_dite_neg zero).symm.trans run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨_, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨bit, _, run⟩ := bind_lift_ok run
  obtain ⟨s, _, step, run⟩ := MBody.evalWith_bind_ok run
  have post : s.elim (fun p => WorkerCarry t ev c en p.1) (fun err => WorkerKept en err.2) := by
    worker_spine_value
  rcases s with pair | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact post
  change WorkerCarry t ev c en pair.1 at post
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ step
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  have tail := (ih _ _ _ _ _ (MBody.evalWith_call_ok run)).2 (allReplies_suffix (cut ▸ legal))
    ⟨post.1, trivial, trivial, trivial⟩
  exact post.2.trans ⟨fun t ht h => (tail.2.1 t ht h).2,
    fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2, (tail.2.2.2 _ rfl).2⟩

private def piTy (x : WorkerPiInput) := x.2.2.2.2.2.2.2.2.2.2.2.2.1
private def piArgs (x : WorkerPiInput) := x.2.2.2.2.2.2.2.2.2.1

private def PiKept (x : WorkerPiInput) (en : nbe.Engine) :=
  (∀ t, TermsPhysOK t → KeepsPhys.keeps t x.1 → KeepsPhys.keeps t (piTy x) →
    x.2.2.2.1.val < termLen t.scope → SliceIn (termLen t.scope) (piArgs x) → KeepsPhys.keeps t en) ∧
  (∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx x.1 → KeepsNames.keeps ctx en) ∧
  (en.env, en.known, en.context, en.params, en.locals) =
    (x.1.env, x.1.known, x.1.context, x.1.params, x.1.locals)

private theorem PiKept.thenKept {x : WorkerPiInput} {en next : nbe.Engine}
    (front : PiKept x en) (step : WorkerKept en next) : PiKept x next :=
  ⟨fun t ht h ty he ha => step.1 t ht (front.1 t ht h ty he ha),
    fun ctx ht hk h => step.2.1 ctx ht hk (front.2.1 ctx ht hk h), step.2.2.trans front.2.2⟩

private def PiHead (x : WorkerPiInput) (en : nbe.Engine) (pi : nbe.Pi) :=
  PiKept x en ∧ ∀ t, TermsPhysOK t → KeepsPhys.keeps t x.1 → KeepsPhys.keeps t (piTy x) →
    KeepsPhys.keeps t pi

private def PiArgument {α : Type} (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (x : WorkerPiInput) (s : (nbe.Engine × α) ⊕ WorkerSpineError) :=
  s.elim (fun p => TEUCFrame.holds t ev c p.1 ∧ PiKept x p.1) (fun err => PiKept x err.2)

private def piNext (x : WorkerPiInput) (done : WorkerSpineDone) : WorkerPiInput :=
  (done.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1,
    done.2.1, done.2.2, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private abbrev PiTransfer := WorkerSpineTransfer Engine.infer_compound_loop1.index

private def PiContinue (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (x next : WorkerPiInput) :=
  L014InTEUC t ev c Engine.infer_compound_loop1.index next ∧
    ∀ out, PiTransfer next out → PiTransfer x out

private def PiExit (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (x : WorkerPiInput) (s : WorkerSpineDone ⊕ WorkerSpineError) :=
  s.elim (fun done => PiContinue t ev c x (piNext x done)) (fun err => PiTransfer x (.inl err))

private theorem PiKept.exit {x : WorkerPiInput} (err : WorkerSpineError) (kept : PiKept x err.2) :
    PiTransfer x (.inl err) :=
  ⟨fun t ht h _ _ ty _ _ he ha => ⟨by cases err.1 <;> trivial, kept.1 t ht h ty he ha⟩,
    fun ctx ht hk h _ _ _ _ _ _ => ⟨by cases err.1 <;> trivial, kept.2.1 ctx ht hk h⟩,
    fun k h _ _ _ _ => ⟨trivial, kept.2.2.trans h⟩⟩

set_option hygiene false in
local macro "worker_pi_checked" : tactic => `(tactic| (
  obtain ⟨⟨r, last⟩, _, check, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ check).2 (allReplies_suffix (cut ▸ legal))
    ⟨post.1.2, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have kept : PiKept x last :=
    ⟨fun t ht h ty he ha => (post.2.1 t ht (kept.1 t ht h ty he ha) ty he
      (ha a (slice_index_mem_fact t read))).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h)).2,
      (post.2.2.2 _ kept.2.2).2⟩
  cases r <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1
  all_goals first | exact kept | exact ⟨post.1.2, kept⟩))

set_option hygiene false in
local macro "worker_pi_argument" : tactic => `(tactic| (
  by_cases check : x.2.1 = true
  case neg =>
    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg check).symm.trans step)).1
    exact ⟨fixed, front.1⟩
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_pos check).symm.trans step)
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
  have kept : PiKept x next := by
    refine ⟨?_, fun ctx ht hk h => (post.2.2.1 ctx ht hk (front.1.2.1 ctx ht hk h)).2,
      (post.2.2.2 _ front.1.2.2).2⟩
    intro t ht h ty he ha
    have result := post.2.1 t ht (front.1.1 t ht h ty he ha)
    first | exact result.2 | exact (result (front.2 t ht h ty)).2
  cases r
  case Err =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact kept
  obtain ⟨_, cut⟩ := (ih _ _ _ _ _ call).1
  worker_pi_checked))

set_option hygiene false in
local macro "worker_pi_multi_frames" : tactic => `(tactic| (
  have phys := fun t ht h p hp ty s s1 he ha =>
    let k := front.1.1 t ht h ty he ha
    post.2.1 t ht k p hp ty (fun _ _ => trivial) s s1 h.2.2.2.1 h.2.2.2.2.1
  have names := fun ctx ht hk h p hp ev1 s s1 ev2 =>
    let k := front.1.2.1 ctx ht hk h
    post.2.2.1 ctx ht hk k p hp (fun _ _ => trivial) ev1 s s1 ev2 h.2.2.1 h.2.2.2.1 h.2.1
  have key := fun k h e1 c1 e2 c2 =>
    post.2.2.2 k (front.1.2.2.trans h) e1 c1 e2 c2 (congrArg Prod.fst h) (congrArg (fun p => p.2.2.1) h)))

set_option hygiene false in
local macro "worker_pi_more " extra:num : tactic =>
  if extra.getNat == 1 then `(tactic| (
    have physAll := fun t ht h p hp ty s s1 he ha =>
      let k := front.1.1 t ht h ty he ha
      phys t ht h p hp ty s s1 he ha k.2.2.2.1 k.2.2.2.2.1 he ha (bound t ty)
    have namesAll := fun ctx ht hk h p hp ev1 s s1 ev2 =>
      let k := front.1.2.1 ctx ht hk h
      names ctx ht hk h p hp ev1 s s1 ev2 k.2.2.1 k.2.2.2.1 k.2.1
    have keyAll := fun k h e1 c1 e2 c2 => key k h e1 c1 e2 c2
      (congrArg Prod.fst (front.1.2.2.trans h)) (congrArg (fun p => p.2.2.1) (front.1.2.2.trans h))))
  else `(tactic| (
    have physAll := fun t ht h p hp ty s s1 he ha =>
      phys t ht h p hp ty s s1 he ha he ha (fun _ eq => by cases eq)
    have namesAll := names
    have keyAll := key))

set_option hygiene false in
local macro "worker_pi_inputs " extra:num : tactic => do
  let tail ← if extra.getNat == 1 then
    `(⟨ready.1.2.2.1, trivial, trivial, trivial, fixed.2.1, fixed.2.2.1⟩)
  else `(ready.1.2.2.1)
  `(tactic| exact ⟨fixed,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    ready.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ready.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    trivial, trivial, trivial, trivial, ready.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ready.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    trivial, trivial, trivial, ready.1.2.1, $tail⟩)

set_option hygiene false in
local macro "worker_pi_multi " extra:num : tactic => `(tactic| (
  obtain ⟨r, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal
    (by worker_pi_inputs $extra)
  worker_pi_multi_frames
  worker_pi_more $extra
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  cases r
  case inl =>
    cases Result.ok_injective ret
    exact ⟨physAll, namesAll, keyAll⟩
  cases Result.ok_injective ret
  refine ⟨⟨post.1.1, ready.2⟩, ?_⟩
  intro result tail
  exact ⟨fun t ht h p hp ty s s1 he ha =>
      let a := physAll t ht h p hp ty s s1 he ha
      tail.1 t ht a.1 p hp a.2.1 s s1 he ha,
    fun ctx ht hk h p hp e1 s s1 e2 =>
      tail.2.1 ctx ht hk (namesAll ctx ht hk h p hp e1 s s1 e2).1 p hp e1 s s1 e2,
    fun k h e1 c1 e2 c2 => tail.2.2 k (keyAll k h e1 c1 e2 c2).1 e1 c1 e2 c2⟩))

set_option hygiene false in
local macro "worker_pi_packed_single" : tactic => `(tactic| (
  obtain ⟨a, read, run⟩ := bind_lift_ok ((evalWith_dite_pos single).symm.trans run)
  obtain ⟨s, _, step, run⟩ := MBody.evalWith_bind_ok run
  have post : PiArgument t ev c x s := by worker_pi_argument
  obtain ⟨⟨r, last⟩, _, branch, resume⟩ := MBody.evalWith_bind_ok run
  cases Result.ok_injective (MBody.evalWith_lift_ok resume).1
  rcases s with pair | err
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
    exact PiKept.exit (r, last) post
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ step
  obtain ⟨live, kept⟩ := post
  have tail := worker_pi_single own t ev c x env₁ b pair calls ih _ _ _ branch
    (allReplies_suffix (cut ▸ legal)) live
  exact PiKept.exit (r, last) (kept.thenKept tail)))

private theorem worker_pi_term (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : WorkerPiInput) (en : nbe.Engine) (env₁ : nbe.EnvId) (d b : U32) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.infer_compound_loop1.index x → TEUCFrame.holds t ev c en →
        PiHead x en (.Term env₁ d b) → PiExit t ev c x out)
      (workerPi_term x (.Ok (some (.Term env₁ d b)), en) env₁ d b) := by
  intro calls ih q out rest run legal ready fixed front
  unfold workerPi_term at run
  obtain ⟨expr, extract, run⟩ := bind_lift_ok run
  by_cases single : x.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#usize
  · worker_pi_packed_single
  replace run := (evalWith_dite_neg single).symm.trans run
  have bound (t : term.Terms) (ty : KeepsPhys.keeps t (piTy x)) :
      ∀ w, expr = some w → w.val < termLen t.scope := by
    unfold piTy at ty
    split at extract <;> rename_i v eq <;> rw [eq] at ty <;> cases Result.ok_injective extract
    all_goals intro w h; cases h
    exact ty
  worker_pi_multi 1

private theorem worker_pi_closure (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : WorkerPiInput) (en : nbe.Engine) (v : nbe.V) (env₁ : nbe.EnvId) (b : U32) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.infer_compound_loop1.index x → TEUCFrame.holds t ev c en →
        PiHead x en (.Closure v env₁ b) → PiExit t ev c x out)
      (workerPi_closure x (.Ok (some (.Closure v env₁ b)), en) v env₁ b) := by
  intro calls ih q out rest run legal ready fixed front
  unfold workerPi_closure at run
  by_cases single : x.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#usize
  · worker_pi_packed_single
  replace run := (evalWith_dite_neg single).symm.trans run
  worker_pi_multi 0

private theorem worker_pi_value (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : WorkerPiInput) (en : nbe.Engine) (v : nbe.V) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.infer_compound_loop1.index x → TEUCFrame.holds t ev c en →
        PiHead x en (.Value v) → PiExit t ev c x out)
      (workerPi_value x (.Ok (some (.Value v)), en) v) := by
  intro calls ih q out rest run legal ready fixed front
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold workerPi_value at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨a, read, run⟩ := bind_lift_ok run
  obtain ⟨s, _, step, run⟩ := MBody.evalWith_bind_ok run
  have post : PiArgument t ev c x s := by worker_pi_argument
  obtain ⟨result, _, branch, resume⟩ := MBody.evalWith_bind_ok run
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok resume
  rcases s with pair | err
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
    cases Result.ok_injective ret
    exact PiKept.exit err post
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨fixed, prior⟩ := post
  let en := pair.1
  have kept := WorkerKept.refl en
  worker_unused_binder branch
  obtain ⟨_, cut⟩ := body_prefix _ _ check
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨s, _, step, run⟩ := MBody.evalWith_bind_ok run
  have post : s.elim (fun p => WorkerCarry t ev c first p.1) (fun err => WorkerKept first err.2) := by
    by_cases pass : unused = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos pass).symm.trans step)).1
      exact ⟨fixed, WorkerKept.refl first⟩
    let en := first
    have ready := fixed
    have run := (evalWith_dite_neg pass).symm.trans step
    worker_domain_call
  obtain ⟨answer, _, branch, resume⟩ := MBody.evalWith_bind_ok run
  have same : answer = result := by cases answer <;> exact Result.ok_injective (MBody.evalWith_lift_ok resume).1
  subst result
  rcases s with pair | err
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
    cases Result.ok_injective ret
    exact PiKept.exit err ((prior.thenKept kept).thenKept post)
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ step
  obtain ⟨fixed, next⟩ := post
  obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok branch
  have tail := (ih _ _ _ _ _ call).2 (allReplies_suffix (cut ▸ legal)) ⟨fixed, trivial, trivial⟩
  have kept : PiKept x last := ((prior.thenKept kept).thenKept next).thenKept
    ⟨fun t ht h => (tail.2.1 t ht h).2, fun ctx ht hk h => (tail.2.2.1 ctx ht hk h).2,
      (tail.2.2.2 _ rfl).2⟩
  cases r <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1 <;> cases Result.ok_injective ret
  case Err.refl.refl => exact PiKept.exit _ kept
  refine ⟨⟨tail.1.2, ready.2⟩, ?_⟩
  intro result nextPost
  exact ⟨fun t ht h p hp ty s s1 he ha =>
      nextPost.1 t ht (kept.1 t ht h ty he ha) p hp trivial s s1 he ha,
    fun ctx ht hk h p hp => nextPost.2.1 ctx ht hk (kept.2.1 ctx ht hk h) p hp,
    fun k h => nextPost.2.2 k (kept.2.2.trans h)⟩

private theorem worker_pi_view (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : WorkerPiInput) (en : nbe.Engine) (pi : nbe.Pi) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q →
        L014InTEUC t ev c Engine.infer_compound_loop1.index x → TEUCFrame.holds t ev c en →
        PiHead x en pi → PiExit t ev c x out) (workerPi_pi x (.Ok (some pi), en) pi) := by
  cases pi
  case Term env₁ d b => exact worker_pi_term own t ev c x en env₁ d b
  case Closure v env₁ b => exact worker_pi_closure own t ev c x en v env₁ b
  case Value v => exact worker_pi_value own t ev c hst x en v

set_option hygiene false in
local macro "worker_pi_missing" : tactic => `(tactic| (
  obtain ⟨_, _, branch⟩ := bind_lift_ok branch
  obtain ⟨⟨_, _⟩, _, read, branch⟩ := bind_body_ok branch
  have src := Ext.infer_compound_loop1_loop0_src (evalTransferWF_of_teuc hst front.1.2) valid read
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok branch
  obtain ⟨_, msg, ret⟩ := bind_eq_ok ret
  obtain ⟨⟨_, _⟩, diag, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  refine ⟨?_, ?_, ?_⟩
  · intro t ht h p hp ty s s1 he ha
    have frame := nbe.Engine.infer_compound_loop1_loop0.phys_kept t
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src ht (kept.1 t ht h ty he ha) p hp ty s s1 h.2.2.2.1 h.2.2.2.2.1 he
    exact ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.phys_kept t _ _ _ diag ht frame.1.1
      ⟨frame.2, error_str_fact t msg⟩).2⟩
  · intro ctx ht hk h p hp e1 s s1 e2
    have frame := nbe.Engine.infer_compound_loop1_loop0.names_kept ctx
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src ht hk (kept.2.1 ctx ht hk h) p hp e1 s s1 e2 h.2.2.1 h.2.2.2.1 h.2.1
    exact ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.names_kept ctx _ _ _ diag ht hk frame.1 trivial).2⟩
  intro k h e1 c1 e2 c2
  have frame := nbe.Engine.infer_compound_loop1_loop0.key_kept k
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src (kept.2.2.trans h) e1 c1 e2 c2
      (congrArg Prod.fst h) (congrArg (fun p => p.2.2.1) h)
  exact ⟨trivial, (nbe.diagnostic.Engine.diagnostic'.key_kept k _ _ _ diag frame.1).2⟩))

private theorem Worker.Engine.infer_compound_loop1 (own : Option InputId) (t : term.Terms)
    (ev : env.Environment) (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : WorkerPiInput) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.infer_compound_loop1.index x)
      (members Engine.infer_compound_loop1.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.infer_compound_loop1 own t ev c hst x)
  intro calls ih q out rest run legal ready
  rw [show members Engine.infer_compound_loop1.index = Engine.infer_compound_loop1.member from
    member_eq% Engine.infer_compound_loop1.index] at run
  unfold Engine.infer_compound_loop1.member at run
  by_cases more : x.2.2.2.2.2.2.2.2.2.2.2.2.2.1 > 0#usize
  case neg =>
    obtain ⟨⟨r, _⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_neg more).symm.trans run)
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    have post := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
    exact ⟨fun t ht h _ _ ty _ _ _ _ => post.2.1 t ht h ty,
      fun ctx ht hk h _ _ _ _ _ _ => post.2.2.1 ctx ht hk h, fun k h _ _ _ _ => post.2.2.2 k h⟩
  obtain ⟨⟨r, first⟩, _, call, run⟩ := bind_call_ok ((evalWith_dite_pos more).symm.trans run)
  have front := (ih _ _ _ _ _ call).2 legal ⟨ready.1, trivial⟩
  have kept : PiKept x first :=
    ⟨fun t ht h ty _ _ => (front.2.1 t ht h ty).2, fun ctx ht hk h => (front.2.2.1 ctx ht hk h).2,
      (front.2.2.2 _ rfl).2⟩
  obtain ⟨_, cut⟩ := (ih _ _ _ _ _ call).1
  have valid := allReplies_suffix (cut ▸ legal)
  obtain ⟨route, stop, branch, resume⟩ := MBody.evalWith_bind_ok run
  have post : route.elim (fun err => PiTransfer x (.inl err)) (PiContinue t ev c x) := by
    rcases r with opt | err
    case Err =>
      cases Result.ok_injective (MBody.evalWith_lift_ok branch).1
      exact PiKept.exit _ kept
    rcases opt with _ | pi
    case none => worker_pi_missing
    obtain ⟨s, _, step, branch⟩ := MBody.evalWith_bind_ok branch
    have post := worker_pi_view own t ev c hst x first pi calls ih _ _ _ step valid ready front.1.2
      ⟨kept, fun t ht h ty => (front.2.1 t ht h ty).1 pi rfl⟩
    obtain ⟨_, mapRun, ret⟩ := bind_eq_ok (MBody.evalWith_lift_ok branch).1
    cases s <;> cases Result.ok_injective mapRun <;> cases Result.ok_injective ret <;> exact post
  cases route
  case inl =>
    cases Result.ok_injective (MBody.evalWith_lift_ok resume).1
    exact post
  obtain ⟨_, after⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ branch
  obtain ⟨fixed, transfer⟩ := post
  have tail := ih _ _ _ _ _ (MBody.evalWith_call_ok resume)
  exact transfer out (tail.2 (allReplies_suffix (after ▸ valid)) fixed).2

open Lean Meta Elab Term in
local elab "worker_iota_part " phase:ident : term => do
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
  | `recursor => workerSelect e recursor
  | `major => workerSelect e (initial ++ [step, left])
  | `literal => workerSelect e (major ++ [start])
  | `rule => workerSelect e (major ++ [step, left])
  | `ctor => workerSelect e ctor
  | `check => workerSelect e (check ++ [start])
  | `apply => workerSelect e (check ++ [step, left])
  | _ => throwError "unknown iota phase"

private noncomputable def workerIotaRecursor := worker_iota_part recursor
private noncomputable def workerIotaMajor := worker_iota_part major
private noncomputable def workerIotaLiteral := worker_iota_part literal
private noncomputable def workerIotaRule := worker_iota_part rule
private noncomputable def workerIotaCtor := worker_iota_part ctor
private noncomputable def workerIotaCheck := worker_iota_part check
private noncomputable def workerIotaApply := worker_iota_part apply
private abbrev WorkerIotaInput := In Engine.iota.index

private theorem worker_iota_apply (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : WorkerIotaInput)
    (params motives minors idx : Usize) (sp : U32) (rule : env.Rule) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        WorkerKept en out.2) (workerIotaApply x params motives minors idx sp rule en) := by
  intro calls ih q out rest run legal fixed
  unfold workerIotaApply at run
  obtain ⟨cached, _, run⟩ := bind_lift_ok run
  cases cached
  case none =>
    obtain ⟨⟨r, first⟩, _, sub, run⟩ := bind_body_ok run
    have root := Ext.subst_root_src (evalTransferWF_of_teuc hst fixed) legal sub
    have kept : WorkerKept en first :=
      ⟨fun t ht h => (nbe.Engine.subst_root.phys_kept t _ _ _ _ root ht h).2,
        fun ctx ht hk h => (nbe.Engine.subst_root.names_kept ctx _ _ _ _ root ht hk h).2,
        (nbe.Engine.subst_root.key_kept _ _ _ _ _ root rfl).2⟩
    cases r
    case Err => worker_step_stop
    obtain ⟨_, cut⟩ := body_prefix _ _ sub
    have legal := allReplies_suffix (cut ▸ legal)
    have fixed := (WF.nbe.Engine.subst_root.teuc_wf t ev c _ _ _ _ fixed root).2
    worker_frame_child (exact kept)
    obtain ⟨inside, _, run⟩ := bind_lift_ok run
    by_cases active : inside = true
    · replace run := (evalWith_dite_pos active).symm.trans run
      iterate 16 obtain ⟨_, _, run⟩ := bind_lift_ok run
      worker_step_map
    obtain ⟨_, _, run⟩ := bind_lift_ok ((evalWith_dite_neg active).symm.trans run)
    iterate 16 obtain ⟨_, _, run⟩ := bind_lift_ok run
    worker_step_map
  have kept := WorkerKept.refl en
  iterate 16 obtain ⟨_, _, run⟩ := bind_lift_ok run
  worker_step_map

private def WorkerIotaCheck (n : U32) (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (out : nbe.Engine ⊕ QuotAnswer) :=
  out.elim (fun next => ProjectKept n en next ∧ TEUCFrame.holds t ev c next)
    (fun err => ProjectKept n en err.2)

set_option hygiene false in
local macro "worker_iota_child" : tactic => `(tactic| (
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal (by repeat' first | exact fixed | exact trivial | constructor)
  have kept : ProjectKept x.2.1 en next := kept.thenWorker
    ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
      (post.2.2.2 _ rfl).2⟩
  cases r
  case Err => worker_step_stop
  obtain ⟨_, cut⟩ := (ih _ _ _ _ _ call).1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2))

set_option hygiene false in
local macro "worker_iota_test" : tactic => `(tactic| (
  have run := step
  by_cases pos : positive = true
  case' pos => replace run := (evalWith_dite_pos pos).symm.trans run
  case' neg =>
    replace run := (evalWith_dite_neg pos).symm.trans run
    worker_iota_child
  all_goals
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal (by repeat' first | exact fixed | exact trivial | constructor)
    have kept : ProjectKept x.2.1 en next := kept.thenWorker
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    cases r <;> cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    all_goals first | exact kept | exact ⟨kept, post.1.2⟩))

private theorem worker_iota_check (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (x : WorkerIotaInput) (k : Bool) (idx : Usize)
    (pair : nbe.Engine × Bool × nbe.V) (ctor : U32) (ls : nbe.List) (ind : U32) (params : Usize) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        WorkerIotaCheck x.2.1 t ev c en out) (workerIotaCheck x k idx pair ctor ls ind params en) := by
  intro calls ih q out rest run legal fixed
  unfold workerIotaCheck at run
  have kept : ProjectKept x.2.1 en en := (WorkerKept.refl en).project
  by_cases skip : k = true
  · replace run := (evalWith_dite_pos skip).symm.trans run
    worker_step_stop
  replace run := (evalWith_dite_neg skip).symm.trans run
  iterate 5 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
  have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial⟩
  have kept : ProjectKept x.2.1 en next := ⟨fun t ht h => (post.2.1 t ht h).2,
    fun ctx ht hk h hn => (post.2.2.1 ctx ht hk h hn).2, (post.2.2.2 _ rfl).2⟩
  cases r
  case Err => worker_step_stop
  obtain ⟨_, cut⟩ := (ih _ _ _ _ _ call).1
  have legal := allReplies_suffix (cut ▸ legal)
  have fixed := post.1.2
  iterate 2 worker_iota_child
  obtain ⟨positive, _, read, run⟩ := bind_body_ok run
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨choice, test, run⟩ := bind_lift_ok run
  cases choice
  case inr =>
    split at test <;> try split at test
    all_goals cases Result.ok_injective test
    worker_step_stop
  obtain ⟨answer, _, step, run⟩ := MBody.evalWith_bind_ok run
  have post : quotFrame x.2.1 t ev c en answer := by worker_iota_test
  obtain ⟨ret, _⟩ := MBody.evalWith_lift_ok run
  rcases answer with ⟨last, yes⟩ | _
  case inr =>
    cases Result.ok_injective ret
    exact post
  cases yes
  case true =>
    cases Result.ok_injective ret
    exact post
  obtain ⟨⟨_, _⟩, failRun, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  obtain ⟨frame, _⟩ := post
  exact frame.thenWorker ⟨fun t ht h => (nbe.Engine.fail_str.phys_kept t _ _ _ failRun ht h).2,
    fun ctx ht hk h => (nbe.Engine.fail_str.names_kept ctx _ _ _ failRun ht hk h).2,
    (nbe.Engine.fail_str.key_kept _ _ _ _ failRun rfl).2⟩

set_option hygiene false in
local macro "worker_iota_reject " test:term : tactic => `(tactic| (
  by_cases reject : $test
  · replace run := (evalWith_dite_pos reject).symm.trans run
    worker_step_stop
  replace run := (evalWith_dite_neg reject).symm.trans run))

private theorem worker_iota_ctor (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : WorkerIotaInput)
    (params motives minors : Usize) (k : Bool) (idx : Usize) (pair : nbe.Engine × Bool × nbe.V)
    (sp : U32) (ls : nbe.List) (rule : env.Rule) (d : env.Decl) (ind : U32)
    (arity fields : Usize) (en : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        ProjectKept x.2.1 en out.2)
      (workerIotaCtor x params motives minors k idx pair sp ls rule (.Ok d, en) ind arity fields) := by
  intro calls ih q out rest run legal fixed
  unfold workerIotaCtor at run
  have kept : ProjectKept x.2.1 en en := (WorkerKept.refl en).project
  obtain ⟨choice, test, run⟩ := bind_lift_ok run
  have shape : choice = .inl en ∨ choice = .inr (.Ok none, en) := by
    split at test <;> try split at test
    all_goals cases Result.ok_injective test; simp
  rcases shape with rfl | rfl
  case inr => worker_step_stop
  worker_iota_reject ((fields != rule.nfields) = true)
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  obtain ⟨total, _, run⟩ := bind_lift_ok run
  worker_iota_reject ((len != total) = true)
  obtain ⟨route, _, step, run⟩ := MBody.evalWith_bind_ok run
  have post := worker_iota_check own t ev c x k idx pair _ ls ind arity en calls ih _ _ _ step legal fixed
  rcases route with next | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact post
  obtain ⟨_, cut⟩ := member_prefix (fun i y a w b call => (ih i y a w b call).1) _ _ step
  obtain ⟨frame, live⟩ := post
  exact frame.thenWorker (worker_iota_apply own t ev c hst x params motives minors idx sp rule next
    calls ih _ _ _ run (allReplies_suffix (cut ▸ legal)) live)

private theorem worker_iota_rule (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : WorkerIotaInput)
    (params motives minors : Usize) (rules : alloc.vec.Vec env.Rule) (k : Bool)
    (idx : Usize) (pair : nbe.Engine × Bool × nbe.V) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c pair.1 →
        ProjectKept x.2.1 pair.1 out.2) (workerIotaRule x params motives minors rules k idx pair) := by
  intro calls ih q out rest run legal ready
  have kept : ProjectKept x.2.1 pair.1 pair.1 := (WorkerKept.refl pair.1).project
  unfold workerIotaRule at run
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
        case none => worker_step_stop
        rename_i rule _
        worker_decl_read ready with (exact found.project)
        have kept : ProjectKept x.2.1 pair.1 first := found.project
        dsimp only at run
        cases kind : d.kind <;> rw [kind] at run
        case Constructor ind arity fields =>
          exact found.thenProject (worker_iota_ctor own t ev c hst x params motives minors k idx pair
            sp ls rule d ind arity fields first calls ih _ _ _ run legal fixed)
        all_goals worker_step_stop
      all_goals worker_step_stop
    all_goals worker_step_stop
  all_goals worker_step_stop

private def WorkerIotaRoute {α : Type} (t : term.Terms) (ev : env.Environment) (c : synthetic.Context)
    (en : nbe.Engine) (s : (nbe.Engine × α) ⊕ QuotAnswer) :=
  s.elim (fun p => WorkerKept en p.1 ∧ TEUCFrame.holds t ev c p.1) (fun err => WorkerKept en err.2)

private theorem worker_iota_literal (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (k : Bool) (en : nbe.Engine)
    (v : nbe.V) (node : nbe.Val) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c en →
        WorkerIotaRoute t ev c en out) (workerIotaLiteral k (en, v) node) := by
  intro calls ih q out rest run legal fixed
  unfold workerIotaLiteral at run
  have kept := WorkerKept.refl en
  cases node
  case Nat =>
    obtain ⟨⟨r, last⟩, _, mk, run⟩ := bind_body_ok run
    have src := Ext.nat_constructor_src (evalTransferWF_of_teuc hst fixed) legal mk
    have kept : WorkerKept en last :=
      ⟨fun t ht h => (nbe.Engine.nat_constructor.phys_kept t _ _ _ src ht h).2,
        fun ctx ht hk h => (nbe.Engine.nat_constructor.names_kept ctx _ _ _ src ht hk h).2,
        (nbe.Engine.nat_constructor.key_kept _ _ _ _ src rfl).2⟩
    have fixed := (WF.nbe.Engine.nat_constructor.teuc_wf t ev c _ _ _ fixed src).2
    cases r <;> worker_step_stop
  case Str =>
    worker_iota_reject (k = true)
    worker_frame_child (exact kept)
    rename_i expanded _
    cases expanded
    case none => worker_step_stop
    obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
    have kept : WorkerKept en last := kept.trans
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    have fixed := post.1.2
    cases r <;> worker_step_stop
  all_goals worker_step_stop

private def WorkerInductName (en : nbe.Engine) (ind : U32) :=
  ∀ ctx : NamesFrameContext, TermsPhysOK ctx.t → NamesKeyOK ctx.rows ctx.t ctx.key →
    KeepsNames.keeps ctx en → ind.val < ctx.count

set_option hygiene false in
local macro "worker_iota_continue" : tactic => `(tactic| (
  rcases route with p | _
  case inr =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact (kept.trans post).project
  obtain ⟨_, cut⟩ := member_prefix consumed _ _ branch
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨child, fixed⟩ := post
  have kept := kept.trans child))

private theorem worker_iota_major (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : WorkerIotaInput)
    (params motives minors : Usize) (rules : alloc.vec.Vec env.Rule) (k : Bool) (ind : U32)
    (idx : Usize) (pair : nbe.Engine × nbe.V) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c pair.1 →
        WorkerKept x.1 pair.1 → WorkerInductName x.1 ind →
        ProjectKept x.2.1 x.1 out.2) (workerIotaMajor x params motives minors rules k ind idx pair) := by
  intro calls ih q out rest run legal fixed kept names
  let en := x.1
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  unfold workerIotaMajor at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨ctor, _, run⟩ := bind_lift_ok run
  obtain ⟨route, _, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : WorkerIotaRoute t ev c en route := by
    have run := branch
    worker_iota_reject (ctor = true)
    obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial⟩
    have kept : WorkerKept en last :=
      ⟨fun t ht h => (post.2.1 t ht (kept.1 t ht h)).2,
        fun ctx ht hk h => (post.2.2.1 ctx ht hk (kept.2.1 ctx ht hk h) (names ctx ht hk h)).2,
        (post.2.2.2 _ kept.2.2).2⟩
    have fixed := post.1.2
    cases r <;> worker_step_stop
  have kept := WorkerKept.refl en
  worker_iota_continue
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨v5, _, run⟩ := bind_lift_ok run
  obtain ⟨⟨k1, cfg1, alreadySucc⟩, hSucc, run⟩ := bind_lift_ok run
  have hSameEn : ({ p.1 with known := k1, config := cfg1 } : nbe.Engine) = p.1 := by
    have hkc : k1 = p.1.known ∧ cfg1 = p.1.config := by
      cases v5 with
      | Neutral h _ =>
        cases h with
        | Const _ _ cls =>
          cases cls with
          | Constructor =>
            obtain ⟨b1, _, hSucc⟩ := bind_eq_ok hSucc
            obtain ⟨⟨cfg', _⟩, hcfg, hSucc⟩ := bind_eq_ok hSucc
            obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Result.ok_injective hSucc)
            refine ⟨rfl, ?_⟩
            by_cases hb1 : b1 = true
            · rw [ite_eq_left hb1] at hcfg
              obtain ⟨_, _, hcfg⟩ := bind_eq_ok hcfg
              obtain ⟨i6, _, hcfg⟩ := bind_eq_ok hcfg
              by_cases hi6 : i6 = 1#u32
              · rw [ite_eq_left hi6] at hcfg
                iterate 5 obtain ⟨_, _, hcfg⟩ := bind_eq_ok hcfg
                rename_i o _
                cases o with
                | none => exact (Prod.mk.inj (Result.ok_injective hcfg)).1.symm
                | some _ =>
                  iterate 2 obtain ⟨_, _, hcfg⟩ := bind_eq_ok hcfg
                  exact (Prod.mk.inj (Result.ok_injective hcfg)).1.symm
              · rw [ite_eq_right hi6] at hcfg
                exact (Prod.mk.inj (Result.ok_injective hcfg)).1.symm
            · rw [ite_eq_right hb1] at hcfg
              exact (Prod.mk.inj (Result.ok_injective hcfg)).1.symm
          | _ =>
            obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Result.ok_injective hSucc)
            exact ⟨rfl, rfl⟩
        | _ =>
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Result.ok_injective hSucc)
          exact ⟨rfl, rfl⟩
      | _ =>
        obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Result.ok_injective hSucc)
        exact ⟨rfl, rfl⟩
    rcases p with ⟨e1, v1⟩
    dsimp only at hkc ⊢
    cases e1; cases hkc.1; cases hkc.2; rfl
  obtain ⟨route, _, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : WorkerIotaRoute t ev c p.1 route := by
    by_cases ha : alreadySucc = true
    · cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_pos ha).symm.trans branch)).1
      rw [hSameEn]; exact ⟨WorkerKept.refl _, fixed⟩
    have run := (evalWith_dite_neg ha).symm.trans branch
    rw [hSameEn] at run
    obtain ⟨⟨r, next⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial⟩
    have keptP : WorkerKept p.1 next :=
      ⟨fun t ht h => (post.2.1 t ht h).2, fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2,
        (post.2.2.2 _ rfl).2⟩
    have fixed := post.1.2
    cases r with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact keptP
    | Ok _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨keptP, fixed⟩
  worker_iota_continue
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨node, _, run⟩ := bind_lift_ok run
  obtain ⟨route, _, branch, run⟩ := MBody.evalWith_bind_ok run
  have post := worker_iota_literal own t ev c hst k p.1 p.2 node calls ih _ _ _ branch legal fixed
  worker_iota_continue
  exact kept.thenProject (worker_iota_rule own t ev c hst x params motives minors rules k idx p
    calls ih _ _ _ run legal fixed)

private theorem worker_iota_recursor (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : WorkerIotaInput) (d : env.Decl)
    (params indices motives minors : Usize) (rules : alloc.vec.Vec env.Rule) (k : Bool) (ind : U32)
    (first : nbe.Engine) :
    MBodySpec (workerSpec own t ev c)
      (fun q out _ => AllReplies (LegalReply pureClosures own) q → TEUCFrame.holds t ev c first →
        WorkerKept x.1 first → WorkerInductName x.1 ind → ProjectKept x.2.1 x.1 out.2)
      (workerIotaRecursor x (.Ok d, first) d params indices motives minors rules k ind) := by
  intro calls ih q out rest run legal fixed found names
  have consumed := fun j y q₁ w q₂ r => (ih j y q₁ w q₂ r).1
  have kept : ProjectKept x.2.1 x.1 first := found.project
  unfold workerIotaRecursor at run
  obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨ls, _, run⟩ := bind_lift_ok run
  worker_iota_reject ((d.params.len != ls.len) = true)
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨idx, _, run⟩ := bind_lift_ok run
  iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨len, _, run⟩ := bind_lift_ok run
  worker_iota_reject (len ≤ idx)
  iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
  obtain ⟨route, _, branch, run⟩ := MBody.evalWith_bind_ok run
  have post : WorkerIotaRoute t ev c first route := by
    have kept := WorkerKept.refl first
    have run := branch
    worker_step_require (k = true)
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨str, _, run⟩ := bind_lift_ok run
    worker_iota_reject (str = true)
    obtain ⟨⟨r, last⟩, _, call, run⟩ := bind_call_ok run
    have post := (ih _ _ _ _ _ call).2 legal ⟨fixed, trivial, trivial, trivial⟩
    have kept : WorkerKept first last := ⟨fun t ht h => (post.2.1 t ht h).2,
      fun ctx ht hk h => (post.2.2.1 ctx ht hk h).2, (post.2.2.2 _ rfl).2⟩
    have fixed := post.1.2
    cases r
    case Ok opt => cases opt <;> worker_step_stop
    worker_step_stop
  have kept := found
  worker_iota_continue
  exact worker_iota_major own t ev c hst x params motives minors rules k ind idx p
    calls ih _ _ _ run legal fixed kept names

private theorem Worker.Engine.iota (own : Option InputId) (t : term.Terms) (ev : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t ev) (x : WorkerIotaInput) :
    MBodySpec (workerSpec own t ev c) (workerSpec own t ev c Engine.iota.index x) (members Engine.iota.index x) := by
  apply worker_step (ArbL014.Teuc.Engine.iota own t ev c hst x)
  intro calls ih q out rest run legal ready
  let en := x.1
  let n := x.2.1
  worker_projection_frame
  rw [show members Engine.iota.index = Engine.iota.member from member_eq% Engine.iota.index] at run
  unfold Engine.iota.member at run
  worker_decl_read ready.1 with (exact found.project)
  dsimp only at run
  cases kind : d.kind <;> rw [kind] at run
  case Recursor params indices motives minors rules k ind =>
    refine worker_iota_recursor own t ev c hst x d params indices motives minors rules k ind first
      calls ih _ _ _ run legal fixed found ?_
    intro ctx ht hk h
    have hd : DeclNamesIn ctx.count d := (nbe.Engine.decl.names_kept ctx _ _ _ src ht hk h).1
    unfold DeclNamesIn at hd
    rw [kind] at hd
    exact hd.2.2.1
  all_goals
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact found.project

-- Match each generated owner to its worker proof in the balanced member table.
open Lean Meta Elab Tactic in
local elab "worker_dispatch " args:ident,+ : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let params ← args.getElems.mapM fun arg => return mkFVar (← getFVarId arg)
    let target ← goal.getType
    let motive := mkLambda `i .default target.bindingDomain! target.bindingBody!
    let table ← buildMemberTable motive fun owner => do
      let workerName := owner.replacePrefix `Leap.Host.Twin.Body.Kernel.nbe `Worker
      let proof ← resolveGlobalConstNoOverload (mkIdent workerName)
      return mkAppN (mkConst proof) params
    goal.assign table
    replaceMainGoal []

private theorem worker_member_steps (own : Option InputId) (t : term.Terms) (e : env.Environment)
    (c : synthetic.Context) (hst : StaticTransferWF t e) (i : _) (x : In i) :
    MBodySpec (workerSpec own t e c) (workerSpec own t e c i x) (members i x) := by
  revert x i
  worker_dispatch own, t, e, c, hst

private theorem worker_run (own : Option InputId) (t : term.Terms) (e : env.Environment) (c : synthetic.Context)
    (hst : StaticTransferWF t e)
    (i : _) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature)
    (run : (Body.mutual members i x).eval (Body.mutual members i x).entry q = Result.ok (w, rest)) :
    workerSpec own t e c i x q w rest :=
  Body.mutual_spec (spec := workerSpec own t e c) members
    (worker_member_steps own t e c hst) i x q w rest run

end WorkerSteps

theorem same_names_key {en en' : nbe.Engine}
    (eq : (en'.env, en'.known, en'.context, en'.params, en'.locals) =
      (en.env, en.known, en.context, en.params, en.locals)) : NamesKey.of en' = NamesKey.of en :=
  congrArg (fun t : env.Environment × nbe.Known × synthetic.Context × alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Option U32) =>
    NamesKey.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1) eq

open Leap.Host.Twin.Body.Kernel.nbe
open Layered.Stateful.EvalPollSim.WF

/-- Worker pre-verdict physical run frame for `nbe.Engine.eval en env1 e`.
A returning run reads the packed node for `e` before polling. The output preserves `en.t`. -/
theorem engine_eval_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.eval.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.eval.index (en, env1, e) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params, en.locals) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker pre-verdict physical run frame for `nbe.Engine.infer en check1 env1 e`.
Leaves `en.t` unchanged; makes no
blanket `nbe.V` slot claim. -/
theorem engine_infer_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {check1 : Bool} {env1 : nbe.EnvId}
    {e : U32} {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer en check1 env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.infer en check1 env1 e).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.infer.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.infer.index (en, check1, env1, e) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params, en.locals) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker pre-verdict physical run frame for `nbe.Engine.conv_types en x y`.
Leaves `en.t` unchanged. -/
theorem engine_conv_types_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {x y : nbe.V}
    {res : core.result.Result Bool nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types en x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types en x y).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.conv_types.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.conv_types.index (en, x, y) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params, en.locals) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker pre-verdict physical run frame for `nbe.Engine.conv_entry en x y`.
Leaves `en.t` unchanged. -/
theorem engine_conv_entry_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {x y : nbe.V}
    {res : core.result.Result Bool nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_entry en x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_entry en x y).entry used =
      .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.conv_entry.eq_body] at hrun
  rw [Engine.conv_entry_loop.eq_body] at hrun
  let t₀ := en.t
  let ev₀ := en.env
  let c₀ := en.context
  have hst : StaticTransferWF t₀ ev₀ := WF.EvalTransferWF.toStatic hwf
  let spec (_ : Unit) (p : nbe.Engine × nbe.V × nbe.V × env.Environment × synthetic.Context)
      (start : Cursor pureSignature) (out : core.result.Result Bool nbe.Fail × nbe.Engine)
      (finish : Cursor pureSignature) :=
    (∃ pre, start = pre ++ finish) ∧
      (AllReplies (LegalReply pureClosures own) start → TEUCFrame.holds t₀ ev₀ c₀ p.1 →
        TEUCFrame.holds t₀ ev₀ c₀ out.2 ∧ WorkerKept p.1 out.2)
  have hmain : TEUCFrame.holds t₀ ev₀ c₀ en' ∧ WorkerKept en en' := by
    apply (Body.mutual_spec (spec := spec) _ ?_ ()
      (en, x, y, en.env, en.context) used (res, en') ([]) hrun).2 hleg (teuc_of_evalTransferWF en hwf)
    intro _ p calls ih start value finish run
    rcases p with ⟨self, x, y, e, c⟩
    rcases value with ⟨rv, en_out⟩
    have consumed := fun j a q w mid d => (ih j a q w mid d).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro legal fixed
    dsimp only at run
    obtain ⟨b, _, run⟩ := bind_lift_ok run
    cases b with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
      exact ⟨fixed, WorkerKept.refl _⟩
    | false =>
      obtain ⟨⟨r0, self1⟩, mid0, scRun, run⟩ := bind_body_ok run
      have scSrc := Ext.same_closure_src (evalTransferWF_of_teuc hst fixed) legal scRun
      have fixed1 := (WF.nbe.Engine.same_closure.teuc_wf t₀ ev₀ c₀ _ _ _ _ fixed scSrc).2
      have kept1 : WorkerKept self self1 :=
        ⟨fun t ht h => (nbe.Engine.same_closure.phys_kept t _ _ _ _ scSrc ht h).2,
          fun ctx ht hk h => (nbe.Engine.same_closure.names_kept ctx _ _ _ _ scSrc ht hk h).2,
          (nbe.Engine.same_closure.key_kept _ _ _ _ _ scSrc rfl).2⟩
      obtain ⟨_, cut0⟩ := body_prefix _ _ scRun
      have legal0 := allReplies_suffix (cut0 ▸ legal)
      cases r0 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
        exact ⟨fixed1, kept1⟩
      | Ok val0 =>
        cases val0 with
        | true =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
          exact ⟨fixed1, kept1⟩
        | false =>
          iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
          obtain ⟨b1, _, run⟩ := bind_lift_ok run
          obtain ⟨s, mid1, step1, run⟩ := MBody.evalWith_bind_ok run
          obtain ⟨_, cut1⟩ := member_prefix consumed _ _ step1
          have legal1 := allReplies_suffix (cut1 ▸ legal0)
          have hs1 : s.elim (fun e2 => TEUCFrame.holds t₀ ev₀ c₀ e2 ∧ WorkerKept self1 e2)
              (fun s' => s'.elim (fun t => TEUCFrame.holds t₀ ev₀ c₀ t.1 ∧ WorkerKept self1 t.1)
                (fun p => TEUCFrame.holds t₀ ev₀ c₀ p.2 ∧ WorkerKept self1 p.2)) := by
            clear run
            cases b1 with
            | false =>
              cases Result.ok_injective (MBody.evalWith_lift_ok step1).1
              exact ⟨fixed1, WorkerKept.refl _⟩
            | true =>
              obtain ⟨_, _, step1⟩ := bind_lift_ok step1
              obtain ⟨b2, _, step1⟩ := bind_lift_ok step1
              cases b2 with
              | false =>
                cases Result.ok_injective (MBody.evalWith_lift_ok step1).1
                exact ⟨fixed1, WorkerKept.refl _⟩
              | true =>
                obtain ⟨⟨r1, self2⟩, _, stRun, step1⟩ := bind_body_ok step1
                rw [Engine.step.eq_body] at stRun
                obtain ⟨te, p1, n1, k1⟩ := (worker_run own t₀ ev₀ c₀ hst Engine.step.index
                  (self1, x, false) mid0 (r1, self2) _ stRun).2 legal0 ⟨fixed1, trivial, trivial⟩
                have k12 : WorkerKept self1 self2 :=
                  ⟨fun t ht h => (p1 t ht h).2, fun ctx ht hk h => (n1 ctx ht hk h).2, (k1 _ rfl).2⟩
                cases r1 with
                | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok step1).1; exact ⟨te.2, k12⟩
                | Ok o1 => cases o1 <;> (cases Result.ok_injective (MBody.evalWith_lift_ok step1).1; exact ⟨te.2, k12⟩)
          cases s with
          | inr s1 =>
            cases s1 with
            | inr p =>
              cases Result.ok_injective (MBody.evalWith_lift_ok run).1
              exact ⟨hs1.1, kept1.trans hs1.2⟩
            | inl t =>
              rcases t with ⟨e2, v2, v3, e', c'⟩
              obtain ⟨f', k'⟩ := (ih () (e2, v2, v3, e', c') mid1 (rv, en_out) finish (MBody.evalWith_call_ok run)).2
                legal1 hs1.1
              exact ⟨f', (kept1.trans hs1.2).trans k'⟩
          | inl self2 =>
            obtain ⟨fixed2, kept12⟩ := hs1
            have kept2 := kept1.trans kept12
            iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
            obtain ⟨b2, _, run⟩ := bind_lift_ok run
            obtain ⟨s1, mid2, step2, run⟩ := MBody.evalWith_bind_ok run
            obtain ⟨_, cut2⟩ := member_prefix consumed _ _ step2
            have legal2 := allReplies_suffix (cut2 ▸ legal1)
            have hs2 : s1.elim (fun e3 => TEUCFrame.holds t₀ ev₀ c₀ e3 ∧ WorkerKept self2 e3)
                (fun s' => s'.elim (fun t => TEUCFrame.holds t₀ ev₀ c₀ t.1 ∧ WorkerKept self2 t.1)
                  (fun p => TEUCFrame.holds t₀ ev₀ c₀ p.2 ∧ WorkerKept self2 p.2)) := by
              clear run
              cases b2 with
              | false =>
                cases Result.ok_injective (MBody.evalWith_lift_ok step2).1
                exact ⟨fixed2, WorkerKept.refl _⟩
              | true =>
                obtain ⟨_, _, step2⟩ := bind_lift_ok step2
                obtain ⟨b3, _, step2⟩ := bind_lift_ok step2
                cases b3 with
                | false =>
                  cases Result.ok_injective (MBody.evalWith_lift_ok step2).1
                  exact ⟨fixed2, WorkerKept.refl _⟩
                | true =>
                  obtain ⟨⟨r1, self3⟩, _, stRun, step2⟩ := bind_body_ok step2
                  rw [Engine.step.eq_body] at stRun
                  obtain ⟨te, p2, n2, k2⟩ := (worker_run own t₀ ev₀ c₀ hst Engine.step.index
                    (self2, y, false) mid1 (r1, self3) _ stRun).2 legal1 ⟨fixed2, trivial, trivial⟩
                  have k23 : WorkerKept self2 self3 :=
                    ⟨fun t ht h => (p2 t ht h).2, fun ctx ht hk h => (n2 ctx ht hk h).2, (k2 _ rfl).2⟩
                  cases r1 with
                  | Err _ => cases Result.ok_injective (MBody.evalWith_lift_ok step2).1; exact ⟨te.2, k23⟩
                  | Ok o1 => cases o1 <;> (cases Result.ok_injective (MBody.evalWith_lift_ok step2).1; exact ⟨te.2, k23⟩)
            cases s1 with
            | inr s2 =>
              cases s2 with
              | inr p =>
                cases Result.ok_injective (MBody.evalWith_lift_ok run).1
                exact ⟨hs2.1, kept2.trans hs2.2⟩
              | inl t =>
                rcases t with ⟨e3, v4, v5, e', c'⟩
                obtain ⟨f', k'⟩ := (ih () (e3, v4, v5, e', c') mid2 (rv, en_out) finish (MBody.evalWith_call_ok run)).2
                  legal2 hs2.1
                exact ⟨f', (kept2.trans hs2.2).trans k'⟩
            | inl self3 =>
              obtain ⟨fixed3, kept23⟩ := hs2
              have kept3 := kept2.trans kept23
              have finishConv : ∀ {eCur qCur}, TEUCFrame.holds t₀ ev₀ c₀ eCur → WorkerKept self eCur →
                  AllReplies (LegalReply pureClosures own) qCur →
                  (MBody.ofBody (Engine.conv eCur x y)).evalWith calls
                    (MBody.ofBody (Engine.conv eCur x y)).entry qCur = Result.ok ((rv, en_out), finish) →
                  TEUCFrame.holds t₀ ev₀ c₀ en_out ∧ WorkerKept self en_out := by
                intro eCur qCur fCur kCur legCur hcv
                have hcv' := MBody.evalWith_ofBody_ok hcv
                rw [Engine.conv.eq_body] at hcv'
                obtain ⟨te, pC, nC, kC⟩ := (worker_run own t₀ ev₀ c₀ hst Engine.conv.index
                  (eCur, x, y) qCur (rv, en_out) finish hcv').2 legCur ⟨fCur, trivial, trivial⟩
                exact ⟨te.2, kCur.trans ⟨fun t ht h => (pC t ht h).2,
                  fun ctx ht hk h => (nC ctx ht hk h).2, (kC _ rfl).2⟩⟩
              obtain ⟨⟨b3, self4⟩, mid3, soaRun, run⟩ := bind_body_ok run
              have soaSrc := Ext.same_opaque_atom_src (evalTransferWF_of_teuc hst fixed3) legal2 soaRun
              have fixed4 := (WF.nbe.Engine.same_opaque_atom.teuc_wf t₀ ev₀ c₀ _ _ _ _ fixed3 soaSrc).2
              have kept4 : WorkerKept self self4 := kept3.trans
                ⟨fun t ht h => (nbe.Engine.same_opaque_atom.phys_kept t _ _ _ _ soaSrc ht h).2,
                  fun ctx ht hk h => (nbe.Engine.same_opaque_atom.names_kept ctx _ _ _ _ soaSrc ht hk h).2,
                  (nbe.Engine.same_opaque_atom.key_kept _ _ _ _ _ soaSrc rfl).2⟩
              obtain ⟨_, cut3⟩ := body_prefix _ _ soaRun
              have legal3 := allReplies_suffix (cut3 ▸ legal2)
              clear scRun scSrc step1 step2 soaRun soaSrc cut0 cut1 cut2 cut3
              cases b3 with
              | true => exact finishConv fixed4 kept4 legal3 run
              | false =>
                obtain ⟨⟨r1, self5⟩, mid4, c1Run, run⟩ := bind_body_ok run
                have c1Src := Ext.check_proj_opaque_src (evalTransferWF_of_teuc hst fixed4) legal3 c1Run
                have fixed5 := (WF.nbe.Engine.check_proj_opaque.teuc_wf t₀ ev₀ c₀ _ _ _ fixed4 c1Src).2
                have kept5 : WorkerKept self self5 := kept4.trans
                  ⟨fun t ht h => (nbe.Engine.check_proj_opaque.phys_kept t _ _ _ c1Src ht h).2,
                    fun ctx ht hk h => (nbe.Engine.check_proj_opaque.names_kept ctx _ _ _ c1Src ht hk h).2,
                    (nbe.Engine.check_proj_opaque.key_kept _ _ _ _ c1Src rfl).2⟩
                obtain ⟨_, cut4⟩ := body_prefix _ _ c1Run
                have legal4 := allReplies_suffix (cut4 ▸ legal3)
                clear c1Run c1Src cut4
                cases r1 with
                | Err _ =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
                  exact ⟨fixed5, kept5⟩
                | Ok _ =>
                  obtain ⟨⟨r2, self6⟩, mid5, c2Run, run⟩ := bind_body_ok run
                  have c2Src := Ext.check_proj_opaque_src (evalTransferWF_of_teuc hst fixed5) legal4 c2Run
                  have fixed6 := (WF.nbe.Engine.check_proj_opaque.teuc_wf t₀ ev₀ c₀ _ _ _ fixed5 c2Src).2
                  have kept6 : WorkerKept self self6 := kept5.trans
                    ⟨fun t ht h => (nbe.Engine.check_proj_opaque.phys_kept t _ _ _ c2Src ht h).2,
                      fun ctx ht hk h => (nbe.Engine.check_proj_opaque.names_kept ctx _ _ _ c2Src ht hk h).2,
                      (nbe.Engine.check_proj_opaque.key_kept _ _ _ _ c2Src rfl).2⟩
                  obtain ⟨_, cut5⟩ := body_prefix _ _ c2Run
                  have legal5 := allReplies_suffix (cut5 ▸ legal4)
                  clear c2Run c2Src cut5
                  cases r2 with
                  | Err _ =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
                    exact ⟨fixed6, kept6⟩
                  | Ok _ =>
                    iterate 7 obtain ⟨_, _, run⟩ := bind_lift_ok run
                    obtain ⟨cheap, _, run⟩ := bind_lift_ok run
                    cases cheap with
                    | true => exact finishConv fixed6 kept6 legal5 run
                    | false =>
                      obtain ⟨_, _, run⟩ := bind_lift_ok run
                      obtain ⟨b5, _, run⟩ := bind_lift_ok run
                      cases b5 with
                      | true => exact finishConv fixed6 kept6 legal5 run
                      | false =>
                        obtain ⟨⟨r3, self7⟩, mid6, spRun, run⟩ := bind_body_ok run
                        obtain ⟨_, cut6⟩ := body_prefix _ _ spRun
                        have legal6 := allReplies_suffix (cut6 ▸ legal5)
                        rw [Engine.static_proof.eq_body] at spRun
                        obtain ⟨te7, p7, n7, k7⟩ := (worker_run own t₀ ev₀ c₀ hst Engine.static_proof.index
                          (self6, x) mid5 (r3, self7) mid6 spRun).2 legal5 ⟨fixed6, trivial⟩
                        have fixed7 := te7.2
                        have kept7 : WorkerKept self self7 := kept6.trans
                          ⟨fun t ht h => (p7 t ht h).2, fun ctx ht hk h => (n7 ctx ht hk h).2, (k7 _ rfl).2⟩
                        clear spRun cut6 te7 p7 n7 k7
                        cases r3 with
                        | Err _ =>
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
                          exact ⟨fixed7, kept7⟩
                        | Ok _ =>
                          obtain ⟨b6, _, run⟩ := bind_lift_ok run
                          cases b6 with
                          | false => exact finishConv fixed7 kept7 legal6 run
                          | true =>
                            obtain ⟨⟨r4, self8⟩, mid7, ifcRun, run⟩ := bind_body_ok run
                            obtain ⟨_, cut7⟩ := body_prefix _ _ ifcRun
                            have legal7 := allReplies_suffix (cut7 ▸ legal6)
                            rw [Engine.infer_for_conv.eq_body] at ifcRun
                            obtain ⟨te8, p8, n8, k8⟩ := (worker_run own t₀ ev₀ c₀ hst Engine.infer_for_conv.index
                              (self7, x) mid6 (r4, self8) mid7 ifcRun).2 legal6 ⟨fixed7, trivial⟩
                            have fixed8 := te8.2
                            have kept8 : WorkerKept self self8 := kept7.trans
                              ⟨fun t ht h => (p8 t ht h).2, fun ctx ht hk h => (n8 ctx ht hk h).2, (k8 _ rfl).2⟩
                            clear ifcRun cut7 te8 p8 n8 k8
                            cases r4 with
                            | Err _ =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok run).1)
                              exact ⟨fixed8, kept8⟩
                            | Ok _ => exact finishConv fixed8 kept8 legal7 run
  obtain ⟨teuc, kept⟩ := hmain
  exact worker_fixed_post hwf hp teuc
    (same_names_key kept.2.2)
    (kept.1 en.t hp.terms hp.keeps)
    (fun key held => kept.2.1 ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held)

/-- Worker physical run frame for `nbe.Engine.lam_domain en v` on an arbitrary returning legal
run. Leaves `en.t` unchanged. -/
theorem engine_lam_domain_worker_phys_runP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain en v).entry q = .ok ((res, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.lam_domain.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.lam_domain.index (en, v) q (res, en') rest hrun).2 hleg
    ⟨teuc_of_evalTransferWF en hwf, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params, en.locals) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker physical run frame for `nbe.Engine.apply en f a` on an arbitrary returning legal run.
Leaves `en.t` unchanged. -/
theorem engine_apply_worker_phys_runP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {f a : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply en f a).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply en f a).entry q = .ok ((res, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.apply.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.apply.index (en, f, a) q (res, en') rest hrun).2 hleg
    ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params, en.locals) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker physical run frame for `nbe.Engine.apply_spine en f sp` on an arbitrary returning legal run.
Leaves `en.t` unchanged. -/
theorem engine_apply_spine_worker_phys_runP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {f : nbe.V} {sp : U32} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_spine en f sp).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_spine en f sp).entry q = .ok ((res, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.apply_spine.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.apply_spine.index (en, f, sp) q (res, en') rest hrun).2 hleg
    ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params, en.locals) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker physical run frame for `nbe.Engine.instantiate en p a` on an arbitrary returning legal
run. Leaves `en.t` unchanged. -/
theorem engine_instantiate_worker_phys_runP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {p0 a : nbe.V} {res : core.result.Result nbe.V nbe.Fail}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate en p0 a).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate en p0 a).entry q = .ok ((res, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.instantiate.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context
    (WF.EvalTransferWF.toStatic hwf) Engine.instantiate.index (en, p0, a) q (res, en') rest hrun).2 hleg
    ⟨teuc_of_evalTransferWF en hwf, trivial, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params, en.locals) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

/-- Worker pre-verdict physical run frame for `nbe.Engine.ty_value en ty`
(called by `nbe.diagnostic.exception_loop0`).
Splits `.Value` (identity) vs `.Term`, delegating `.Term` directly to
`engine_eval_worker_phys_runP` with no caller expression-bound premise and no change to `TyAt`.
Leaves `en.t` unchanged; makes no blanket `nbe.V` slot claim. -/
theorem engine_ty_value_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {ty : nbe.Ty}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value en ty).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value en ty).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t ∧
      (∀ v, ty = .Value v → res = .Ok v ∧ en' = en) := by
  cases ty with
  | Value v =>
    rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at hrun
    obtain ⟨calls, _, hstep⟩ := Body.mutual_local_run _ hrun
    change (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Value v)).evalWith calls
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Value v)).entry used =
      .ok ((res, en'), []) at hstep
    unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member at hstep
    dsimp only at hstep
    obtain ⟨heq, _⟩ := MBody.evalWith_lift_ok hstep
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective heq)
    exact ⟨⟨⟨hp, TermsPrefix.refl _, rfl, rfl, id⟩, id, hwf, rfl⟩, rfl,
      fun _ hv => ⟨congrArg core.result.Result.Ok (nbe.Ty.Value.inj hv), rfl⟩⟩
  | Term env1 e =>
    rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.eq_body] at hrun
    obtain ⟨calls, hcalls, hstep⟩ := Body.mutual_local_run _ hrun
    change (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Term env1 e)).evalWith calls
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member (en, .Term env1 e)).entry used =
      .ok ((res, en'), []) at hstep
    unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.member at hstep
    dsimp only at hstep
    have hcall := hcalls Twin.Body.Kernel.nbe.Engine.eval.index (en, env1, e) _ _ _
      (MBody.evalWith_call_ok hstep)
    obtain ⟨hpost, ht⟩ := engine_eval_worker_phys_runP (rows := rows) hwf hp hleg
      (by rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.eq_body]; exact hcall)
    exact ⟨hpost, ht, fun _ hv => by cases hv⟩

/-- Worker pre-verdict physical run frame for `nbe.Engine.whnf en v`
(called by `Checker.reduce` → `weak_head` in `query_loop_simP`).
Leaves `en.t` unchanged; makes no blanket `nbe.V` slot claim. -/
theorem engine_whnf_worker_phys_runP {own : Option InputId} {used : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {v : nbe.V}
    {res : core.result.Result nbe.V nbe.Fail}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hleg : AllReplies (LegalReply pureClosures own) used)
    (hrun : (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), [])) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Engine.whnf.eq_body] at hrun
  obtain ⟨teuc, p, n, k⟩ := (worker_run own en.t en.env en.context (WF.EvalTransferWF.toStatic hwf)
    Engine.whnf.index (en, v) used (res, en') ([]) hrun).2 hleg
      ⟨teuc_of_evalTransferWF en hwf, trivial⟩
  exact worker_fixed_post hwf hp teuc.2
    (same_names_key (k (en.env, en.known, en.context, en.params, en.locals) rfl).2)
    (p en.t hp.terms hp.keeps).2
    (fun key held => (n ⟨en.t, NamesKey.of en, rows⟩ hp.terms key held).2)

end Layered.Stateful.EvalPollSim
