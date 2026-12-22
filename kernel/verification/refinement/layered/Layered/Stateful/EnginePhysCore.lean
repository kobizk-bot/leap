import LeapRefinement.Fixpoint
import Layered.Stateful.EngineRegionPhys
import Model.ProofParts

/-!
# Term handles across the evaluator's mutual fixpoint

The phys frames of `Layered.Stateful.EnginePhysFrame`, carried through the generated mutual
evaluator block by its partial fixpoint induction: each component's body keeps the carriers in
range given that every component it calls does. Callbacks run through `Engine::guarded` and
`Engine::under` are covered by unwinding the callback's body.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms Layered.Check Layered.Stateful

instance : KeepsPhys nbe.Engine.conv_lambdas.closure := ⟨fun t c => KeepsPhys.keeps t c.2.2.1⟩
instance : KeepsPhys nbe.Engine.conv_pis.closure := ⟨fun t c => KeepsPhys.keeps t c.2.2.1⟩
instance : KeepsPhys nbe.Engine.conv_structure_eta.closure := ⟨fun t c => KeepsPhys.keeps t c.2.2.2.2.2.1⟩
instance : KeepsPhys nbe.Engine.eval_memo.closure := ⟨fun t c => KeepsPhys.keeps t c.2⟩
instance : KeepsPhys nbe.Engine.eval_memo.closure_1 := ⟨fun t c => KeepsPhys.keeps t c.2⟩
instance : KeepsPhys nbe.Engine.eval_memo_keyed.closure := ⟨fun t c => KeepsPhys.keeps t c.2⟩
instance : KeepsPhys nbe.Engine.eval_memo_keyed.closure_1 := ⟨fun t c => KeepsPhys.keeps t c.2⟩
instance : KeepsPhys nbe.reduction.Engine.scoped_eval.closure := ⟨fun t c => KeepsPhys.keeps t c.2⟩
instance : KeepsPhys nbe.Engine.infer.closure :=
  ⟨fun t c => c.2.1.val < termLen t.scope ∧ KeepsPhys.keeps t c.2.2⟩
instance : KeepsPhys nbe.Engine.infer.closure_1 :=
  ⟨fun t c => c.2.2.1.val < termLen t.scope ∧ KeepsPhys.keeps t c.2.2.2⟩
instance : KeepsPhys nbe.Engine.infer.closure_2 :=
  ⟨fun t c => c.2.2.1.val < termLen t.scope ∧ KeepsPhys.keeps t c.2.2.2⟩
instance : KeepsPhys nbe.Engine.infer_compound.closure_2 :=
  ⟨fun t c => c.2.2.val < termLen t.scope⟩
instance : KeepsPhys nbe.Engine.checked_type.closure.closure_1 :=
  ⟨fun t c => c.2.val < termLen t.scope⟩
instance : KeepsPhys nbe.diagnostic.Engine.diagnostic_context.closure :=
  ⟨fun t c => KeepsPhys.keeps t (c : nbe.Engine)⟩

/-- A guarded callback keeps the evaluator state in range when the callback does. -/
theorem guarded_keeps_phys {α β : Type} [KeepsPhys α] {t : term.Terms}
    {f : core.ops.function.FnOnce β nbe.Engine (core.result.Result α nbe.Fail × nbe.Engine)}
    {en : nbe.Engine} {action : β} {out : core.result.Result α nbe.Fail × nbe.Engine}
    (call : nbe.Engine.guarded f en action = .ok out) (ht : TermsPhysOK t)
    (keep : ∀ (input : nbe.Engine) (output : core.result.Result α nbe.Fail × nbe.Engine),
      KeepsPhys.keeps t input → f.call_once action input = .ok output → KeepsPhys.keeps t output)
    (hen : KeepsPhys.keeps t en) : KeepsPhys.keeps t out := by
  unfold nbe.Engine.guarded at call
  simp only [lift, bind_ok] at call
  obtain ⟨het, hcore⟩ := hen
  split at call
  · obtain ⟨⟨f1, self1⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have := Kernel.nbe.Engine.fail_depth_limit.phys_kept t _ _ failed ht ⟨het, hcore⟩
    exact ⟨trivial, this.2⟩
  · obtain ⟨⟨r, self1⟩, ran, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine (fun h => ⟨h.1, h.2⟩) (keep _ _ ?_ ran)
    exact ⟨het, hcore⟩

/-- A callback run under a fresh binder keeps the evaluator state in range when the callback does. -/
theorem under_keeps_phys {α β : Type} [KeepsPhys α] {t : term.Terms}
    {f : core.ops.function.FnOnce β (nbe.Engine × nbe.V) (core.result.Result α nbe.Fail × nbe.Engine)}
    {en : nbe.Engine} {dom : nbe.V} {action : β} {out : core.result.Result α nbe.Fail × nbe.Engine}
    (call : nbe.Engine.under f en dom action = .ok out) (ht : TermsPhysOK t)
    (keep : ∀ (input : nbe.Engine) (x : nbe.V) (output : core.result.Result α nbe.Fail × nbe.Engine),
      KeepsPhys.keeps t input → f.call_once action (input, x) = .ok output → KeepsPhys.keeps t output)
    (hen : KeepsPhys.keeps t en) : KeepsPhys.keeps t out := by
  unfold nbe.Engine.under at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨x, self1⟩, made, call⟩ := bind_eq_ok call
  have h1 := Kernel.nbe.Engine.fresh.phys_kept t _ _ _ _ made ht hen
  obtain ⟨⟨r, self2⟩, ran, call⟩ := bind_eq_ok call
  obtain ⟨het1, hcore1⟩ := h1.2
  have h2 : KeepsPhys.keeps t (r, self2) := keep _ _ _ ?_ ran
  rotate_left
  · exact ⟨het1, hcore1⟩
  obtain ⟨b, -, call⟩ := bind_eq_ok call
  obtain ⟨het2, hcore2⟩ := h2.2
  split at call
  · obtain ⟨⟨u, self3⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have h3 := Kernel.nbe.diagnostic.Engine.binder_failure.phys_kept t _ _ _ failed ht ⟨het2, hcore2⟩
    exact ⟨h2.1, h3.2⟩
  · cases Result.ok_injective call
    exact ⟨h2.1, het2, hcore2⟩



/-- `phys_bind` carrying a property `P` every branch of the bound value establishes. -/
theorem phys_bind_inv {α β : Type} [KeepsPhys α] [KeepsPhys β] {t : term.Terms} {a : Result α}
    {k : α → Result β} {out : β} (P : α → Prop) (call : Aeneas.Std.bind a k = .ok out)
    (bound : ∀ v, a = .ok v → KeepsPhys.keeps t v ∧ P v)
    (then_ : ∀ v, KeepsPhys.keeps t v → P v → k v = .ok out → KeepsPhys.keeps t out) :
    KeepsPhys.keeps t out := by
  obtain ⟨v, h, h'⟩ := bind_eq_ok call
  obtain ⟨hk, hp⟩ := bound v h
  exact then_ v hk hp h'

open Lean Elab Meta Command Tactic

/-- The components of a right-nested tuple. -/
partial def physTupleComponents (e : Expr) : List Expr :=
  if e.isAppOfArity ``Prod.mk 4 then e.appFn!.appArg! :: physTupleComponents e.appArg! else [e]

/-- What every returning branch of a joined `Sum`-valued value fixes about its `inl` tuple: the
`U32` components that are the same outer term in all of them (a handle passed through the join).
`none` when there is no such component, or a branch returns a value that is no `Sum` literal. -/
def physJoinInvariant (x : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType x)
  unless ty.isAppOf ``Result do return none
  let α := ty.appArg!
  let αw ← whnfR α
  unless αw.isAppOfArity ``Sum 2 do return none
  let leaves ← IO.mkRef (#[] : Array (List Expr))
  let bad ← IO.mkRef false
  let visit : IO Unit := x.forEach fun e => do
    if e.isAppOfArity ``Result.ok 2 then
      let v := e.appArg!
      if v.isAppOfArity ``Sum.inl 3 then leaves.modify (·.push (physTupleComponents v.appArg!))
      else unless v.isAppOfArity ``Sum.inr 3 do bad.set true
  visit
  if ← bad.get then return none
  let ls ← leaves.get
  let some first := ls[0]? | return none
  let mut picks : Array (Nat × Expr) := #[]
  for i in [:first.length] do
    let c := first[i]!
    if c.hasLooseBVars then continue
    unless ls.all fun l => l.length == first.length && l[i]! == c do continue
    unless (← whnfR (← inferType c)).isAppOf ``UScalar do continue
    picks := picks.push (i, c)
  if picks.isEmpty then return none
  withLocalDeclD `v α fun v => do
    let f ← withLocalDeclD `tup αw.appFn!.appArg! fun tup => do
      let mut body := mkConst ``True
      for (i, c) in picks.reverse do
        let eq ← mkEq (← physTupleProj tup i) c
        body ← if body.isConstOf ``True then pure eq else mkAppM ``And #[eq, body]
      mkLambdaFVars #[tup] body
    let g ← withLocalDeclD `_r αw.appArg! fun rr => mkLambdaFVars #[rr] (mkConst ``True)
    mkLambdaFVars #[v] (← mkAppOptM ``Sum.elim #[none, none, some (mkSort .zero), some f, some g, some v])

/-- The frame for a component, instantiated at its getter or at the function in the
admissibility motive. The getter selects the handle premises in both places. -/
def corePhysFrameType (getter : Name) (fn : Expr) : MetaM Expr := do
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  physFrameType getter fn (Array.replicate arity false)

elab "core_phys_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs => do
    let fn := mkApp (mkConst getter) fs
    let pred ← corePhysFrameType getter fn
    let value ← mkLambdaFVars #[fs] pred
    addDecl (.defnDecl {
      «name» := getter ++ `phys_frame
      levelParams := []
      type := ← inferType value
      value := value
      hints := .regular 0
      safety := .safe })

run_cmd do
  let names ← liftCoreM Layered.Check.EvaluatorFrame.evaluatorComponents
  liftTermElabM do
    EvaluatorFrame.declareFrames `CorePhysFrames names corePhysFrameType EvaluatorFrame.contextualAdm

/-- The phys frame of a call inside the evaluator block: the component's frame from `frames`, or a
helper's proved frame. -/
def physCoreFrameOf (frames : Expr) (fn : Expr) (args : Array Expr) (t : Expr) :
    MetaM (Option (Expr × Array Expr)) := do
  if let some n := fn.constName? then
    if (`Proof.Core).isPrefixOf n then
      return some (← EvaluatorFrame.getterFrame n frames, #[t] ++ args.extract 1 args.size)
  physFrameOf none none fn args t

/-- Where a goal deferred to a later part of a step theorem resumes. -/
private inductive CorePhysStage where
  /-- the walk of the body, with `fuel` steps left -/
  | walk (fuel : Nat)
  /-- recording the facts of a returned case from the `done`-th call of its recording order on; the
  hypotheses at the positions `skip` are no calls of the case, and `callbacks` tells a case of the
  body from one of a callback -/
  | facts (callbacks : Bool) (skip : List Nat) (done : Nat)
  /-- closing a carrier obligation from step `step` of `closePhysCore` on -/
  | close (callbacks : Bool) (step : Nat)
  /-- closing one piece of a carrier obligation from the alternative `alt` of `closePhysLeaf` on -/
  | leaf (alt : Nat)

/-- The goal `P` of a later part, marked with the stage it resumes at. -/
private def CorePhysStaged (stage : CorePhysStage) (P : Prop) : Prop :=
  Function.const CorePhysStage P stage

/-- The marked goal of a stage. -/
private def CorePhysStage.mark (stage : CorePhysStage) (P : Expr) : Expr :=
  let s := match stage with
    | .walk fuel => mkApp (mkConst ``CorePhysStage.walk) (toExpr fuel)
    | .facts callbacks skip done =>
      mkApp3 (mkConst ``CorePhysStage.facts) (toExpr callbacks) (toExpr skip) (toExpr done)
    | .close callbacks step =>
      mkApp2 (mkConst ``CorePhysStage.close) (toExpr callbacks) (toExpr step)
    | .leaf alt => mkApp (mkConst ``CorePhysStage.leaf) (toExpr alt)
  mkApp2 (mkConst ``CorePhysStaged) s P

/-- The stage and goal of a marked goal. -/
private def CorePhysStage.ofMarked (e : Expr) : MetaM (CorePhysStage × Expr) := do
  let e := e.consumeMData
  unless e.isAppOfArity ``CorePhysStaged 2 do throwError "expected a marked goal: {e}"
  let s := e.appFn!.appArg!
  let nat (e : Expr) : MetaM Nat := do
    let some n := e.nat? | throwError "expected a number: {e}"
    return n
  let bool (e : Expr) : Bool := e.isConstOf ``Bool.true
  let args := s.getAppArgs
  let stage ← match s.getAppFn.constName? with
    | some ``CorePhysStage.walk => pure (.walk (← nat args[0]!))
    | some ``CorePhysStage.facts =>
      let some (_, skip) := args[1]!.listLit? | throwError "expected positions: {args[1]!}"
      pure (.facts (bool args[0]!) (← skip.mapM nat) (← nat args[2]!))
    | some ``CorePhysStage.close => pure (.close (bool args[0]!) (← nat args[1]!))
    | some ``CorePhysStage.leaf => pure (.leaf (← nat args[0]!))
    | _ => throwError "expected a stage: {s}"
  return (stage, e.appArg!)

/-- Defer the main goal, generalized over its local context and marked with the stage it resumes
at, to the next part. -/
def deferCoreGoal (parts : Model.ProofParts.ProofParts) (stage : CorePhysStage) : TacticM Unit := do
  let g ← getMainGoal
  let g ← g.replaceTargetDefEq (stage.mark (← instantiateMVars (← g.getType)))
  parts.defer #[] g
  replaceMainGoal []

/-- The hypothesis naming the returned call of a case: `call` in a case of the body, `callback` in
one of a callback. -/
def physCaseCall (callbacks : Bool) : Ident :=
  mkIdent (if callbacks then `call else `callback)

/-- The alternatives of `phys_close_leaf`, in its order; the last also closes the equations of a
rebuilt closure's fixed fields by `rfl`. -/
def physLeafAlternatives : TacticM (Array Syntax) := do
  return #[
    ← `(tactic| assumption),
    ← `(tactic| exact True.intro),
    ← `(tactic| rfl),
    ← `(tactic| exact ⟨_, by assumption⟩),
    ← `(tactic| with_reducible solve_by_elim (maxDepth := 3)),
    ← `(tactic| with_reducible solve_by_elim (maxDepth := 5) [VecTermsIn.update,
      StoreTermsIn.vecTermsIn, StoreTermsIn.localsIn]),
    ← `(tactic| (split <;> simp only [implies_true, forall_const, true_and, and_true,
      KeepsPhys.keeps] <;> done)),
    ← `(tactic| (dsimp only; with_reducible solve_by_elim (maxDepth := 6)
      [vecTermsIn_index_mut_update, locals_push_in, StoreTermsIn.vecTermsIn,
        StoreTermsIn.localsIn])),
    ← `(tactic| with_reducible solve_by_elim (maxDepth := 6) [And.left, And.right, Eq.symm,
      SliceIn.mem]),
    ← `(tactic| phys_bufIn),
    ← `(tactic| phys_arith),
    ← `(tactic| (intro c hc; rcases c with ⟨_, _, _, _⟩; dsimp only at hc ⊢; first | exact hc |
      (casesm* _ ∧ _; repeat' first | assumption | rfl | apply And.intro)))]

/-- A proof of `target` by a hypothesis that concludes it, possibly as a conjunct and after premises
that are hypotheses themselves. -/
partial def physLeafForward (target : Expr) : MetaM (Option Expr) := do
  let hyps := (← getLCtx).foldl (init := #[]) fun hs ld =>
    if ld.isImplementationDetail then hs else hs.push ld
  let rec close (fuel : Nat) (ty pf : Expr) : MetaM (Option Expr) := do
    if fuel == 0 then return none
    let ty := ty.consumeMData
    if ty.isAppOfArity ``And 2 then
      if let some p ← close (fuel - 1) ty.appFn!.appArg! (mkProj ``And 0 pf) then return some p
      return ← close (fuel - 1) ty.appArg! (mkProj ``And 1 pf)
    if ty.isArrow then
      let some h ← hyps.findM? (fun ld => withReducible (isDefEq ld.type ty.bindingDomain!))
        | return none
      return ← close (fuel - 1) ty.bindingBody! (mkApp pf h.toExpr)
    if ← withReducible (isDefEq ty target) then return some pf
    return none
  for ld in hyps do
    unless ← isProp ld.type do continue
    if let some pf ← close 8 (← instantiateMVars ld.type) ld.toExpr then return some pf
  return none

/-- Close a goal by `physLeafForward`, also after rewriting it with one of the branch equations. -/
def physLeafByFacts : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  if let some pf ← physLeafForward target then
    closeMainGoal `phys_leaf_facts pf
    return
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars ld.type).eq? | continue
    if rhs.isAppOf ``Result.ok || lhs.isFVar then continue
    let saved ← saveState
    try
      let r ← g.rewrite target ld.toExpr
      let g' ← g.replaceTargetEq r.eNew r.eqProof
      if let some pf ← g'.withContext (physLeafForward r.eNew) then
        g'.assign pf
        replaceMainGoal []
        return
      saved.restore
    catch _ => saved.restore
  throwError "no hypothesis concludes the goal"

/-- The order in which `closePhysLeaf` tries the alternatives of `phys_close_leaf` on `target`:
a closure rebuilder or a slot vector update is closed by an alternative after long failing
searches, so it is tried first. -/
def physLeafOrder (target : Expr) : Array Nat :=
  let target := target.consumeMData
  let slots := target.isForall && target.bindingBody!.isForall &&
    target.bindingBody!.bindingDomain!.isConstOf ``Kernel.nbe.Slot
  let rebuilder := target.isForall && match target.bindingDomain!.constName? with
    | some (.str _ s) => s.startsWith "closure"
    | _ => false
  let all := (List.range 12).toArray
  if slots then #[7] ++ all.filter (· != 7)
  else if rebuilder then #[11] ++ all.filter (· != 11)
  else all

/-- Close one piece of a carrier obligation by a hypothesis that concludes it, or by
`phys_close_leaf`, from the `alt`-th alternative of `physLeafOrder` on, each alternative a step of
the part. -/
def closePhysLeaf (parts : Model.ProofParts.ProofParts) (alt : Nat) : TacticM Unit := do
  if alt == 0 then
    let saved ← saveState
    try
      physLeafByFacts
      return
    catch _ => saved.restore
  let alts ← physLeafAlternatives
  let order := physLeafOrder (← instantiateMVars (← getMainTarget))
  for i in [alt:order.size] do
    unless ← parts.takeStep do
      deferCoreGoal parts (.leaf i)
      return
    let saved ← saveState
    try
      evalTactic alts[order[i]!]!
      return
    catch _ => saved.restore
  let shown ← withMainContext do ppGoal (← getMainGoal)
  let decl ← Term.getDeclName?
  throwError "[{decl}] phys goal not closed:\n{shown}"

/-- The steps of `phys_close` on a returned case: its alternatives before the last, then the steps
of its last alternative, which leave the pieces of the obligation to `phys_close_leaf`. -/
def physCloseSteps : TacticM (Array Syntax) := do
  return #[
    ← `(tactic| first
      | (intro f hf
         first
         | exact failure_str_fact _ hf
         | exact failure_string_fact _ hf
         | (apply failure_error_fact _ hf; phys_close_core)
         | (apply failure_same_fact _ hf; phys_close_core))
      | phys_direct
      | assumption
      | phys_bool_absurd
      | phys_arith
      | phys_bufIn
      | with_reducible rfl),
    ← `(tactic| phys_clear_calls),
    ← `(tactic| try phys_subst_small),
    ← `(tactic| try phys_split_pairs),
    ← `(tactic| phys_unfold_rel),
    ← `(tactic| try casesm* _ ∧ _, ∃ _, _),
    ← `(tactic| try phys_subst_small),
    ← `(tactic| try phys_subst_fields),
    ← `(tactic| try casesm* _ ∧ _, ∃ _, _),
    ← `(tactic| repeat' first | assumption | rfl | apply And.intro)]

/-- Close a carrier obligation from the facts recorded about the calls of its case, from step
`step` on: step 0 exposes the returned value of a case (`callbacks` tells a case of the body from
one of a callback), the step `i + 1` runs the `i`-th of `physCloseSteps`, each a step of the part,
and the pieces they leave are closed one by one. An obligation that is no returned value starts at
step 1. -/
def closePhysCore (parts : Model.ProofParts.ProofParts) (callbacks : Bool) (step : Nat) :
    TacticM Unit := do
  let steps ← physCloseSteps
  let start ← saveState
  for i in [step:steps.size + 1] do
    if (← getGoals).isEmpty then return
    if i == 0 then
      exposePhysReturn (physCaseCall callbacks)
      physApplyBackFrames
      continue
    unless ← parts.takeStep do
      deferCoreGoal parts (.close callbacks i)
      return
    let saved ← saveState
    try evalTactic steps[i - 1]!
    catch _ =>
      -- the first step fails over to the others; a later one fails `phys_close`
      saved.restore
      if i != 1 then
        start.restore
        let residue ← physResidue (← getMainGoal)
        let decl ← Term.getDeclName?
        throwError "[{decl}] phys goal not closed:{residue}"
      continue
    if i == 1 then return
  for g in ← getGoals do
    setGoals [g]
    closePhysLeaf parts 0
  setGoals []

mutual

/-- Record what the frames of the body's returned calls conclude, including callbacks, from the
`done`-th call of the recording order on, each call a step of the part; `false` when the goal is
deferred. -/
partial def physCoreFacts (parts : Model.ProofParts.ProofParts) (frames : Expr) (callbacks : Bool)
    (t ht : Expr) (skip : Array FVarId) (done : Nat) : TacticM Bool := do
  let hyps ← withMainContext do return (← getLCtx).getFVarIds
  let step : FVarId → TacticM Unit := fun h => do
    let info ← withMainContext do
      let some ld := (← getLCtx).find? h | return none
      let ty ← instantiateMVars ld.type
      let some (_, lhs, rhs) := ty.eq? | return none
      unless rhs.isAppOf ``Result.ok do return none
      return some (lhs.consumeMData, rhs)
    let some (lhs, rhs) := info | return
    let head := lhs.getAppFn.constName?.getD .anonymous
    if callbacks && (head == ``nbe.Engine.guarded || head == ``nbe.Engine.under) then
      physCallback parts frames (head == ``nbe.Engine.under) h ht
      return
    let frame ← withMainContext do physCoreFrameOf frames lhs.getAppFn lhs.getAppArgs t
    if let some (frame, args) := frame then
      -- each premise of the frame is an obligation of its own
      physRecordFact (mkApp3 (mkAppN frame args) rhs.appArg! (.fvar h) ht) fun _ =>
        closePhysCore parts callbacks 1
    -- a fact lemma adds what the frame does not say: for a call without a frame, or one whose
    -- frame leaves out a handle range it returns
    if frame.isNone || physFactWithFrameHeads.contains head then
      physAddCallFact lhs t h
  -- a call's frame may need what a call listed after it in the context concludes (a case split
  -- moves the facts it depends on to the end), so the calls are taken in dependency order: after
  -- each call whose returned variables occur in its arguments
  let pending ← withMainContext do
    hyps.filterM fun h => do
      if skip.contains h then return false
      let some (_, lhs, rhs) := (← h.getDecl).type.eq? | return false
      return rhs.isAppOf ``Result.ok && !lhs.isAppOf ``Result.ok && !lhs.isAppOf ``Aeneas.Std.bind
  let edges ← withMainContext do
    -- Tuple destructuring can introduce fresh names related to a call's result by an
    -- equation. A later call can depend on one of those names instead of the result itself.
    let mut aliases : Array (FVarId × Array FVarId) := #[]
    for ld in ← getLCtx do
      let some (_, lhs, rhs) := ld.type.eq? | continue
      if lhs.isFVar && rhs.isAppOfArity ``Prod.mk 4 then
        aliases := aliases.push (lhs.fvarId!, (collectFVars {} rhs).fvarIds)
      else if rhs.isFVar && lhs.isAppOfArity ``Prod.mk 4 then
        aliases := aliases.push (rhs.fvarId!, (collectFVars {} lhs).fvarIds)
    pending.mapM fun h => do
      let some ld := (← getLCtx).find? h | return (h, #[], #[])
      let ty ← instantiateMVars ld.type
      let some (_, lhs, rhs) := ty.eq? | return (h, #[], #[])
      unless rhs.isAppOf ``Result.ok do return (h, #[], #[])
      -- the unwound remainder of the body (a `bind` chain) is no call, and has no order
      if lhs.isAppOf ``Aeneas.Std.bind then return (h, #[], #[])
      let mut defs := (collectFVars {} rhs).fvarIds
      let mut i := 0
      while i < defs.size do
        for (tuple, fields) in aliases do
          if tuple == defs[i]! then
            defs := defs ++ fields.filter (!defs.contains ·)
        i := i + 1
      return (h, (collectFVars {} lhs).fvarIds, defs)
  let mut order : Array FVarId := #[]
  let mut rest := edges
  while !rest.isEmpty do
    let ready := rest.filter fun (h, uses, _) =>
      !(rest.any fun (h', _, defs) => h' != h && uses.any defs.contains)
    let next := if ready.isEmpty then #[rest[0]!] else ready
    order := order ++ next.map (·.1)
    rest := rest.filter fun (h, _, _) => !order.contains h
  for i in [done:order.size] do
    unless ← parts.takeStep do
      let positions ← withMainContext do
        let ids := (← getLCtx).getFVarIds
        return (List.range ids.size).filter fun j => skip.contains ids[j]!
      deferCoreGoal parts (.facts callbacks positions i)
      return false
    step order[i]!
  return true

/-- A callback's result keeps the carriers: unwind its body and close it from its calls' frames. -/
partial def physCallback (parts : Model.ProofParts.ProofParts) (frames : Expr) (under : Bool)
    (h : FVarId) (ht : Expr) : TacticM Unit := do
  let lem := if under then ``under_keeps_phys else ``guarded_keeps_phys
  let proof ← withMainContext do mkAppM lem #[.fvar h, ht]
  let g ← getMainGoal
  let (newGoal, keep, hen) ← withMainContext do
    let ty ← inferType proof
    let (mvars, _, concl) ← forallMetaTelescope ty
    let factName ← mkFreshUserName `physCallback
    let g' ← g.assert factName concl (mkAppN proof mvars)
    let (_, g'') ← g'.intro1P
    return (g'', mvars[0]!.mvarId!, mvars[1]!.mvarId!)
  setGoals [hen]
  evalTactic (← `(tactic| phys_close))
  setGoals [keep]
  -- the callback's own steps are new; the enclosing body's steps are not its business
  let outer ← keep.withContext do return (← getLCtx).getFVarIds
  let callback := physCaseCall false
  if under then
    evalTactic (← `(tactic| intro input x output hin $callback:ident))
  else
    evalTactic (← `(tactic| intro input output hin $callback:ident))
  evalTactic (← `(tactic| core_opaque (try dsimp only at $callback:ident)))
  evalTactic (← `(tactic| unwind $callback:ident))
  let goals ← getGoals
  for goal in goals do
    setGoals [goal]
    finishPhysCore parts frames false outer 0
  setGoals [newGoal]

/-- Close one returned case, from the `done`-th call of its recording order on. -/
partial def finishPhysCore (parts : Model.ProofParts.ProofParts) (frames : Expr) (callbacks : Bool)
    (skip : Array FVarId) (done : Nat) : TacticM Unit := do
  let call := physCaseCall callbacks
  if done == 0 then
    if ← EvaluatorFrame.closeImpossible call then return
  let (t, ht) ← withMainContext do
    let mut found := none
    for ld in ← getLCtx do
      let ty ← instantiateMVars ld.type
      if ty.isAppOf ``Layered.Stateful.TermsPhysOK then found := some (ty.appArg!, ld.toExpr)
    let some r := found | throwError "no TermsPhysOK hypothesis"
    pure r
  if ← physCoreFacts parts frames callbacks t ht skip done then
    closePhysCore parts callbacks 0

end

/-- The private theorem holding part `i` of the generated theorem `thm`. -/
def corePartName (env : Environment) (thm : Name) (i : Nat) : Name :=
  mkPrivateName env (.num (thm ++ `corePart) i)

/-- Add the next part of the generated theorem `thm`. The first part runs `start` on the statement,
a later one runs `resume` on the first goal the previous part left pending. Goals left at the end of
the part's step become `continuation` premises of the part; the part without any adds `thm`
itself. -/
def elabCorePart (thm : Name) (statement : TermElabM Term)
    (start resume : Model.ProofParts.ProofParts → TacticM Unit) : TermElabM Unit :=
  Term.withDeclName thm do
    let env ← getEnv
    let mut part := 0
    while env.contains (corePartName env thm part) do part := part + 1
    -- every part takes one step: the walk, recording a call's facts or a step of a close
    let steps ← IO.mkRef 1
    let parts : Model.ProofParts.ProofParts := ⟨some steps, ← IO.mkRef #[]⟩
    let prove (tac : TacticM Unit) (target : Expr) : TermElabM Expr := do
      let proof ← mkFreshExprSyntheticOpaqueMVar target
      let open_ ← Tactic.run proof.mvarId! (Tactic.withoutRecover tac)
      Term.synthesizeSyntheticMVarsNoPostponing
      unless open_.isEmpty do throwError "{thm}: a proof part left {open_.length} goals open"
      instantiateMVars proof
    let (target, proof) ← if part == 0 then do
        let target ← instantiateMVars (← Term.elabType (← statement))
        Term.synthesizeSyntheticMVarsNoPostponing
        let target ← instantiateMVars target
        pure (target, ← prove (start parts) target)
      else do
        let prev := corePartName env thm (part - 1)
        let mut ty := (← getConstInfo prev).type
        let mut body := mkConst prev
        while ty.isForall && ty.bindingName! == `continuation do
          let premise := ty.bindingDomain!
          let arg ← if (← steps.get) == 0 then do
              let hole := mkFVar (← mkFreshFVarId)
              parts.deferred.modify (·.push (hole, premise))
              pure hole
            else prove (do
                let mut g ← getMainGoal
                while (← g.getType).consumeMData.isForall || (← g.getType).consumeMData.isLet do
                  g := (← g.intro1P).2
                replaceMainGoal [g]
                resume parts) premise
          body := mkApp body arg
          ty := ty.bindingBody!
        pure (ty, body)
    let deferred ← parts.deferred.get
    let mut type := target
    let mut value := proof.abstract (deferred.map Prod.fst)
    for (_, ty) in deferred.reverse do
      type := mkForall `continuation .implicit ty type
      value := mkLambda `continuation .implicit ty value
    if type.hasMVar || value.hasMVar then throwError "{thm}: open metavariables in a proof part"
    addDecl (.thmDecl {
      «name» := if deferred.isEmpty then thm else corePartName env thm part
      levelParams := [], type, value })

/-- Elaborate the parts of the generated theorem `thm`, each by its own command `part`, until the
theorem exists. A part that fails reports its error and ends the sequence. -/
def elabCoreParts (thm : Name) (part : Syntax) : CommandElabM Unit := do
  let mut i := 0
  while !(← getEnv).contains thm do
    elabCommand part
    if !(← getEnv).contains thm && !(← getEnv).contains (corePartName (← getEnv) thm i) then return
    i := i + 1

/-- Walk a component body: a bound branch first shows its value keeps the carriers, then the rest
continues from that fact. Each walk step is a step of the part. -/
partial def runCorePhys (parts : Model.ProofParts.ProofParts) (call : Ident) (frames : Expr)
    (fuel : Nat) : TacticM Unit := do
  if fuel == 0 then throwError "phys frame proof did not terminate"
  unless ← parts.takeStep do
    deferCoreGoal parts (.walk fuel)
    return
  let next ← withMainContext do
    let decl ← getLocalDeclFromUserName call.getId
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | return false
    let lhs := lhs.consumeMData
    let normalize := fun (e : Expr) =>
      let head := e.getAppFn.consumeMData
      match head with
      | .letE _ _ value body _ => (mkAppN (body.instantiate1 value) e.getAppArgs).headBeta.consumeMData
      | .lam .. => (mkAppN head e.getAppArgs).headBeta.consumeMData
      | _ => e
    let mut lhs' := normalize lhs
    for _ in [:10] do
      let step := normalize lhs'
      if step == lhs' then break
      lhs' := step
    if lhs' != lhs then
      let goal ← (← getMainGoal).changeLocalDecl decl.fvarId (← mkEq lhs' rhs)
      replaceMainGoal [goal]
    let lhs := lhs'
    unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do return false
    let x := (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
    let matcher ← isMatcherApp x
    unless x.isAppOf ``ite || x.isAppOf ``dite || matcher do return false
    -- A join with an outstanding branch invariant must establish it in each nested branch.
    unless (← getMainTarget).isAppOf ``KeepsPhys.keeps do return false
    let ty ← whnfR (← inferType x)
    unless ty.isAppOfArity ``Result 1 do return false
    let value := ty.appArg!
    -- Unwind control values and evaluator continuation tuples carrying raw term slices.
    -- The branch equations preserve the handle bounds that their types alone do not carry.
    let carriesTermSlice := value.find? fun e =>
      e.isAppOfArity ``Slice 1 &&
        (e.appArg!.isConstOf ``U32 || e.appArg!.isAppOfArity ``UScalar 1 &&
          e.appArg!.appArg!.isConstOf ``UScalarTy.U32)
    let optionHandle ←
      if value.isAppOfArity ``Option 1 then isDefEq value.appArg! (mkConst ``U32)
      else pure false
    if !carriesTermSlice.isSome && !optionHandle && !(matcher && value.isConstOf ``Bool) then
      match ← physJoinInvariant x with
      | some p =>
        let ps ← Term.exprToSyntax p
        evalTactic (← `(tactic| refine phys_bind_inv $ps $call ?_ ?_))
      | none => evalTactic (← `(tactic| refine phys_bind $call ?_ ?_))
      return true
    return false
  if next then
    match ← getGoals with
    | [left, right] =>
      setGoals [left]
      evalTactic (← `(tactic| clear $call:ident; intro boundValue $call:ident))
      runCorePhys parts call frames (fuel - 1)
      let leftGoals ← getGoals
      setGoals [right]
      let frame := mkIdent (← mkFreshUserName `joinedFrame)
      -- the join carries its frame, and the invariant of its branches when it has one
      let hasInv ← withMainContext do
        let ty ← whnfR (← getMainTarget)
        let .forallE _ _ b1 _ := ty | return false
        let .forallE _ _ b2 _ := b1 | return false
        let .forallE _ d3 _ _ := b2 | return false
        return !(d3.isAppOf ``Eq)
      if hasInv then
        let inv := mkIdent (← mkFreshUserName `joinedInv)
        evalTactic (← `(tactic| clear $call:ident; intro boundValue $frame:ident $inv:ident $call:ident))
      else
        evalTactic (← `(tactic| clear $call:ident; intro boundValue $frame:ident $call:ident))
      evalTactic (← `(tactic| try simp only [keeps_pair, keeps_inl, keeps_inr] at $frame:ident))
      evalTactic (← `(tactic| try casesm* KeepsPhys.keeps _ _ ∧ _))
      runCorePhys parts call frames (fuel - 1)
      setGoals (leftGoals ++ (← getGoals))
    | _ => throwError "unexpected number of phys obligations"
  else
    let reduced ← advanceCarrier call
    if reduced then
      let goals ← getGoals
      let mut remaining := #[]
      for goal in goals do
        setGoals [goal]
        runCorePhys parts call frames (fuel - 1)
        remaining := remaining ++ (← getGoals).toArray
      setGoals remaining.toList
    else finishPhysCore parts frames true #[] 0

/-- Run `x` with the core block's aliases kept opaque and with the helpers that have a frame kept
as calls, so that their frames apply. -/
def withCorePhysUnfold {α : Type} (x : TacticM α) : TacticM α :=
  withCanUnfoldPred (fun cfg info => do
    if (`Proof.Core).isPrefixOf info.name && info.name != ``Proof.Core.Functions then
      return false
    if (← getEnv).contains (info.name ++ `phys_kept) then return false
    canUnfoldDefault cfg info) x

/-- Continue a goal deferred by an earlier part at the stage it is marked with. -/
def corePhysResume (parts : Model.ProofParts.ProofParts) : TacticM Unit := do
  let g ← getMainGoal
  let (stage, target) ← CorePhysStage.ofMarked (← instantiateMVars (← g.getType))
  let g ← g.replaceTargetDefEq target
  replaceMainGoal [g]
  let frames ← g.withContext do return (← getLocalDeclFromUserName `frames).toExpr
  withCorePhysUnfold do
    match stage with
    | .walk fuel => runCorePhys parts (physCaseCall true) frames fuel
    | .facts callbacks skip done =>
      let ids ← g.withContext do return (← getLCtx).getFVarIds
      finishPhysCore parts frames callbacks (skip.toArray.map (ids[·]!)) done
    | .close callbacks step => closePhysCore parts callbacks step
    | .leaf alt => closePhysLeaf parts alt

/-- The next part of `C.phys_step`: the first part unfolds the body and starts the walk, a later
one continues the first goal the previous part left pending. -/
elab "phys_core_part " n:ident : command => liftTermElabM do
  let component := n.getId
  let frame := mkIdent (component ++ `phys_frame)
  let body := mkIdent (component ++ `body)
  let eqBody := mkIdent (component ++ `eq_body)
  let fs := mkIdent `fs
  let frames := mkIdent `frames
  let call := mkIdent `call
  elabCorePart (component ++ `phys_step)
    (`(∀ {$fs : Proof.Core.Functions} ($frames : CorePhysFrames $fs), $frame (Proof.Core.body $fs)))
    (fun parts => do
      evalTactic (← `(tactic|
        (intro $fs $frames
         unfold $frame
         intro t
         intros
         name_phys_call $call
         rw [$eqBody:term] at $call:ident
         core_opaque dsimp only [$body:term] at $call:ident
         try simp only [scope_backend.PackedNode.binary, scope_backend.PackedNode.unary,
           scope_backend.PackedNode.impl.kind, core.option.Option.as_mut, core.option.Option.as_ref,
           core.option.Option.take] at $call:ident
         core_opaque expose_tuple_aliases)))
      let frames ← withMainContext do return (← getLocalDeclFromUserName `frames).toExpr
      withCorePhysUnfold (runCorePhys parts call frames 500))
    corePhysResume

elab "phys_core_steps " ns:ident* : command => do
  for n in ns do
    let getter := mkIdent n.getId
    elabCommand (← `(command| core_phys_type $getter))
    elabCoreParts (n.getId ++ `phys_step) (← `(command| phys_core_part $getter))

/-- Elaborate the step theorems of the `i`-th of `n` slices of the evaluator block. -/
elab "phys_core_slice " i:num n:num : command => do
  let comps ← liftCoreM Layered.Check.EvaluatorFrame.evaluatorComponents
  let k := (comps.size + n.getNat - 1) / n.getNat
  for c in comps.extract (i.getNat * k) ((i.getNat + 1) * k) do
    let id := mkIdent c
    elabCommand (← `(command| phys_core_steps $id:ident))
