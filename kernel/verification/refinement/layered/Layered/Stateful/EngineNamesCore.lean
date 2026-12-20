import Layered.Stateful.EngineRegionNames
import Model.ProofParts

/-! Name bounds across the evaluator’s mutual fixpoint. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms Layered.Check Layered.Stateful

derive_names_frame Kernel.nbe.Engine.binds_unused
derive_names_frame Kernel.nbe.Engine.absent_arguments
derive_names_frame Kernel.nbe.Engine.nat_predecessor
derive_names_frame Kernel.nbe.Engine.pi_uses_binder

instance : KeepsNames nbe.Engine.step.closure := ⟨fun c x => KeepsNames.keeps c x.1⟩
instance : KeepsNames nbe.Engine.value_type.closure := ⟨fun c x => KeepsNames.keeps c x.1⟩
instance : KeepsNames nbe.Engine.eval_memo.closure := ⟨fun c x => KeepsNames.keeps c x.2⟩
instance : KeepsNames nbe.Engine.eval_memo.closure_1 := ⟨fun c x => KeepsNames.keeps c x.2⟩
instance : KeepsNames nbe.Engine.eval_memo_keyed.closure := ⟨fun c x => KeepsNames.keeps c x.2⟩
instance : KeepsNames nbe.Engine.eval_memo_keyed.closure_1 := ⟨fun c x => KeepsNames.keeps c x.2⟩
instance : KeepsNames nbe.reduction.Engine.scoped_eval.closure := ⟨fun c x => KeepsNames.keeps c x.2⟩
instance : KeepsNames nbe.Engine.infer.closure := ⟨fun c x => KeepsNames.keeps c x.2.2⟩
instance : KeepsNames nbe.Engine.infer.closure_1 := ⟨fun c x => KeepsNames.keeps c x.2.2.2⟩
instance : KeepsNames nbe.Engine.infer.closure_2 := ⟨fun c x => KeepsNames.keeps c x.2.2.2⟩

/-- A guarded callback keeps the evaluator state in range when the callback does. -/
theorem guarded_keeps_names {α β : Type} [KeepsNames α] {t : NamesFrameContext}
    {f : core.ops.function.FnOnce β nbe.Engine (core.result.Result α nbe.Fail × nbe.Engine)}
    {en : nbe.Engine} {action : β} {out : core.result.Result α nbe.Fail × nbe.Engine}
    (call : nbe.Engine.guarded f en action = .ok out) (ht : TermsPhysOK t.t) (hk : NamesKeyOK t.rows t.t t.key)
    (keep : ∀ (input : nbe.Engine) (output : core.result.Result α nbe.Fail × nbe.Engine),
      KeepsNames.keeps t input → f.call_once action input = .ok output → KeepsNames.keeps t output)
    (hen : KeepsNames.keeps t en) : KeepsNames.keeps t out := by
  unfold nbe.Engine.guarded at call
  simp only [lift, bind_ok] at call
  obtain ⟨het, hcore⟩ := hen
  split at call
  · obtain ⟨⟨f1, self1⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have := Kernel.nbe.Engine.fail_depth_limit.names_kept t _ _ failed ht hk ⟨het, hcore⟩
    exact ⟨trivial, this.2⟩
  · obtain ⟨⟨r, self1⟩, ran, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine (fun h => ⟨h.1, h.2⟩) (keep _ _ ?_ ran)
    exact ⟨het, hcore⟩

/-- A callback run under a fresh binder keeps the evaluator state in range when the callback does. -/
theorem under_keeps_names {α β : Type} [KeepsNames α] {t : NamesFrameContext}
    {f : core.ops.function.FnOnce β (nbe.Engine × nbe.V) (core.result.Result α nbe.Fail × nbe.Engine)}
    {en : nbe.Engine} {dom : nbe.V} {action : β} {out : core.result.Result α nbe.Fail × nbe.Engine}
    (call : nbe.Engine.under f en dom action = .ok out) (ht : TermsPhysOK t.t) (hk : NamesKeyOK t.rows t.t t.key)
    (keep : ∀ (input : nbe.Engine) (x : nbe.V) (output : core.result.Result α nbe.Fail × nbe.Engine),
      KeepsNames.keeps t input → f.call_once action (input, x) = .ok output → KeepsNames.keeps t output)
    (hen : KeepsNames.keeps t en) : KeepsNames.keeps t out := by
  unfold nbe.Engine.under at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨x, self1⟩, made, call⟩ := bind_eq_ok call
  have h1 := Kernel.nbe.Engine.fresh.names_kept t _ _ _ _ made ht hk hen
  obtain ⟨⟨r, self2⟩, ran, call⟩ := bind_eq_ok call
  obtain ⟨het1, hcore1⟩ := h1.2
  have h2 : KeepsNames.keeps t (r, self2) := keep _ _ _ ?_ ran
  rotate_left
  · exact ⟨het1, hcore1⟩
  obtain ⟨b, -, call⟩ := bind_eq_ok call
  obtain ⟨het2, hcore2⟩ := h2.2
  split at call
  · obtain ⟨⟨u, self3⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have h3 := Kernel.nbe.diagnostic.Engine.binder_failure.names_kept t _ _ _ failed ht hk ⟨het2, hcore2⟩
    exact ⟨h2.1, h3.2⟩
  · cases Result.ok_injective call
    exact ⟨h2.1, het2, hcore2⟩



/-- `names_bind` carrying a property `P` every branch of the bound value establishes. -/
theorem names_bind_inv {α β : Type} [KeepsNames α] [KeepsNames β] {t : NamesFrameContext} {a : Result α}
    {k : α → Result β} {out : β} (P : α → Prop) (call : Aeneas.Std.bind a k = .ok out)
    (bound : ∀ v, a = .ok v → KeepsNames.keeps t v ∧ P v)
    (then_ : ∀ v, KeepsNames.keeps t v → P v → k v = .ok out → KeepsNames.keeps t out) :
    KeepsNames.keeps t out := by
  obtain ⟨v, h, h'⟩ := bind_eq_ok call
  obtain ⟨hk, hp⟩ := bound v h
  exact then_ v hk hp h'

open Lean Elab Meta Command Tactic

/-- Marks a call hypothesis whose frame facts have already been recorded. -/
def NamesFactDone (P : Prop) : Prop := P

/-- A goal deferred to a later part while recording call facts of a returned case. -/
def NamesFactsStage (P : Prop) : Prop := P

/-- A goal deferred to a later part for one unwound branch of a callback body. -/
def NamesCallbackStage (P : Prop) : Prop := P

/-- A goal deferred to a later part at the close of an unwound callback branch. -/
def NamesCallbackCloseStage (P : Prop) : Prop := P

/-- A call-frame premise obligation deferred to a later part. -/
def NamesObligStage (P : Prop) : Prop := P

/-- Clear already-recorded `NamesFactDone` call hypotheses except `Vec.index_mut` and `Vec.push`
which leaf slot closers may reference. -/
elab "names_clear_done_calls" : tactic => withMainContext do
  let mut toClear : Array FVarId := #[]
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    if ty.isAppOfArity ``NamesFactDone 1 then
      let inner := ty.appArg!
      if let some (_, lhs, _) := inner.eq? then
        if lhs.isAppOf ``alloc.vec.Vec.index_mut || lhs.isAppOf ``alloc.vec.Vec.push then
          continue
      toClear := toClear.push ld.fvarId
  for fid in toClear.reverse do
    try
      let g ← getMainGoal
      let g' ← g.tryClear fid
      replaceMainGoal [g']
    catch _ => pure ()


/-- Select the successful slot update whose writeback appears in the goal. -/
elab "names_slot_write" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless tgt.isAppOf ``SlotNamesIn do throwError "expected a slot name invariant"
  let writeback := tgt.appArg!.getAppFn
  for ld in ← getLCtx do
    let ty := if ld.type.isAppOfArity ``NamesFactDone 1 then ld.type.appArg! else ld.type
    let some (_, lhs, rhs) := ty.eq? | continue
    unless lhs.isAppOf ``alloc.vec.Vec.index_mut && rhs.isAppOf ``Result.ok do continue
    let x := rhs.appArg!
    unless x.isAppOf ``Prod.mk && x.appArg! == writeback do continue
    let step ← Term.exprToSyntax ld.toExpr
    evalTactic (← `(tactic| exact SlotNamesIn.update (by assumption) $step (by rfl)))
    return
  throwError "no successful slot writeback"


theorem decl_params_slice_names {N : Nat} {d : env.Decl} (h : DeclNamesIn N d) :
    SliceIn N d.params.deref := by
  intro p hp
  exact h.2.1 p (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hp)

private theorem decl_result_params_names {c : NamesFrameContext}
    {p : core.result.Result env.Decl nbe.Fail × nbe.Engine} {d : env.Decl}
    (h : KeepsNames.keeps c p) (e : p.1 = .Ok d) : SliceIn c.count d.params.deref := by
  have hd := (keeps_names_pair c p.1 p.2).mp h |>.1
  rw [e] at hd
  exact decl_params_slice_names hd

theorem slice_first_name_mem {s : Slice U32} {n : U32}
    (h : core.slice.Slice.first s = .ok (some n)) : n ∈ s.val :=
  List.mem_of_head? (Result.ok_injective h)


theorem slice_first_vec_name_mem {v : alloc.vec.Vec U32} {n : U32}
    (h : core.slice.Slice.first v.deref = .ok (some n)) : n ∈ v.val := by
  simpa [alloc.vec.Vec.deref, Slice.from_val] using slice_first_name_mem h

def namesCoreAddCallFact (call : Expr) (c : Expr) (h : FVarId) : TacticM Unit := do
  namesAddCallFact call c h
  if call.isAppOf ``core.slice.Slice.first then
    let saved ← saveState
    try
      let fact ← withMainContext do
        try mkAppM ``slice_first_vec_name_mem #[.fvar h]
        catch _ => mkAppM ``slice_first_name_mem #[.fvar h]
      namesRecordFact fact fun _ => do
        evalTactic (← `(tactic| assumption))
    catch _ => saved.restore

macro "names_closure_rebuild" : tactic =>
  `(tactic|
    (intro closure kept
     rcases closure with ⟨_, _, _, _⟩
     dsimp only at kept ⊢
     first | exact kept | (casesm* _ ∧ _; repeat' first | assumption | apply And.intro)
     done))



/-- Recover the proposition tested by a successful boolean comparison. -/
elab "names_decide_true" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless tgt.isAppOf ``Eq do throwError "expected an equality from a boolean test"
  for ld in ← getLCtx do
    let some (_, lhs, rhs) := ld.type.eq? | continue
    unless lhs.isAppOfArity ``decide 2 && rhs.isConstOf ``Bool.true do continue
    let p := lhs.getArg! 0
    unless ← isDefEq p tgt do continue
    closeMainGoal `names_decide_true (mkApp3 (mkConst ``of_decide_eq_true) p lhs.appArg! ld.toExpr)
    return
  throwError "no successful boolean test for the equality"

/-- Unfold name-invariant relations on the goal and only the hypotheses mentioning non-context
variables of the goal (filtering out `NamesFrameContext` so unrelated call facts are not unfolded). -/
elab "names_core_unfold_rel" : tactic => withMainContext do
  evalTactic (← `(tactic| try names_simp))
  let gs ← getGoals
  if gs.isEmpty then return
  withMainContext do
    let tgt ← instantiateMVars (← getMainTarget)
    let isNonCtx := fun (x : FVarId) => do
      return !(← inferType (.fvar x)).isConstOf ``NamesFrameContext
    let mut vars ← (collectFVars {} tgt).fvarIds.filterM isNonCtx
    -- Propagate through equalities, memberships, and tuple/result links so destructured
    -- components still unfold their enclosing DeclNamesIn / KeepsNames hypothesis.
    for _ in [:3] do
      let prevSize := vars.size
      for ld in ← getLCtx do
        if ld.isImplementationDetail then continue
        let ty ← instantiateMVars ld.type
        unless ← isProp ty do continue
        if ty.isAppOf ``NamesFactDone then continue
        let link := ty.isAppOf ``Eq || ty.isAppOf ``HEq || ty.isAppOf ``Membership.mem || ty.isAppOf ``SliceIn
        if !link then continue
        if (ty.find? fun e => e.isFVar && vars.contains e.fvarId!).isSome then
          for x in (collectFVars {} ty).fvarIds do
            if !vars.contains x && (← isNonCtx x) then
              vars := vars.push x
      if vars.size == prevSize then break
    let mut targets : Array Term := #[]
    for ld in ← getLCtx do
      if ld.isImplementationDetail then continue
      unless ← isProp ld.type do continue
      if ld.type.isAppOf ``NamesFactDone then continue
      if (ld.type.find? fun e => e.isFVar && vars.contains e.fvarId!).isSome then
        targets := targets.push (← Term.exprToSyntax ld.toExpr)
    unless targets.isEmpty do
      evalTactic (← `(tactic| try names_simp at $[$targets:term]*))

private theorem keeps_names_prod_iff {α β : Type} [KeepsNames α] [KeepsNames β]
    (c : NamesFrameContext) (p : α × β) :
    KeepsNames.keeps c p ↔ KeepsNames.keeps c p.1 ∧ KeepsNames.keeps c p.2 := Iff.rfl

/-- Split `KeepsNames.keeps c v` for tuple-typed writeback hypotheses, and apply any resulting
writeback function frame `KeepsNames.keeps c f` to arguments `x` where `f x` occurs in the goal. -/
elab "names_apply_back_frames" : tactic => withMainContext do
  let mut prodHyps : Array Term := #[]
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    unless ty.isAppOfArity ``KeepsNames.keeps 4 do continue
    let valTy ← whnfR (← inferType ty.appArg!)
    -- Only closure writebacks carry a name invariant. An iterator's range
    -- writeback does not require splitting the entire probe result.
    let writeback := valTy.find? fun e =>
      e.isForall && (e.bindingDomain!.isConstOf ``nbe.Engine.conv_lambdas.closure ||
        e.bindingDomain!.isConstOf ``nbe.Engine.conv_pis.closure ||
        e.bindingDomain!.isConstOf ``nbe.Engine.conv_structure_eta.closure)
    if valTy.isAppOfArity ``Prod 2 && writeback.isSome then
      prodHyps := prodHyps.push (← Term.exprToSyntax ld.toExpr)
  unless prodHyps.isEmpty do
    evalTactic (← `(tactic| try simp only [keeps_names_prod_iff] at $[$prodHyps:term]*))
    evalTactic (← `(tactic| try casesm* _ ∧ _))
  withMainContext do
    let tgt ← instantiateMVars (← getMainTarget)
    for ld in ← getLCtx do
      if ld.isImplementationDetail then continue
      let ty ← instantiateMVars ld.type
      unless ty.isAppOfArity ``KeepsNames.keeps 4 do continue
      let f := ty.appArg!
      unless (← whnfR (← inferType f)).isForall do continue
      let found ← IO.mkRef (#[] : Array Expr)
      forEachExpr tgt fun e => do
        if e.isApp then
          if ← withTransparency .reducible (isDefEq e.appFn! f) then
            found.modify (·.push e.appArg!)
      for x in ← found.get do
        let hb ← Term.exprToSyntax ld.toExpr
        let xs ← Term.exprToSyntax x
        evalTactic (← `(tactic| try have := $hb $xs (by assumption)))

/-- Unfold the frames of structure-eta closures, which carry the structure's name beside the engine,
after their writeback functions have been applied. -/
elab "names_unfold_closure_frames" : tactic => withMainContext do
  let mut targets : Array Term := #[]
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    unless ty.isAppOfArity ``KeepsNames.keeps 4 do continue
    if (← inferType ty.appArg!).isConstOf ``nbe.Engine.conv_structure_eta.closure then
      targets := targets.push (← Term.exprToSyntax ld.toExpr)
  unless targets.isEmpty do
    evalTactic (← `(tactic| try names_simp at $[$targets:term]*))

macro "names_core_normalize" : tactic =>
  `(tactic|
    (try phys_subst_small
     try names_split_pairs
     names_apply_back_frames
     names_unfold_closure_frames
     names_core_unfold_rel
     try casesm* _ ∧ _
     try phys_subst_small
     try phys_subst_fields
     try casesm* _ ∧ _
     try names_simp
     repeat' first | assumption | rfl | apply And.intro))

/-- Fast head-guarded non-normalizing closers for call-frame and return obligations.
Avoids unfolding `KeepsNames.keeps` against unrelated hypotheses or mismatched heads. -/
elab "names_core_fast" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let tgt := tgt.consumeMData
  -- 1. Syntactic/reducible assumption first (never unfolds `KeepsNames.keeps` across 50 hypotheses).
  let saved ← saveState
  try evalTactic (← `(tactic| with_reducible assumption)); return
  catch _ => saved.restore
  -- 2. `names_direct` only when the target is one of its relation heads and its carrier argument
  -- is not a giant struct/constructor literal.
  let directHead := tgt.isAppOf ``KeepsNames.keeps || tgt.isAppOf ``EngineNamesIn ||
    tgt.isAppOf ``ViewNamesIn || tgt.isAppOf ``StoreNamesIn
  let hasStructLit (e : Expr) : Bool :=
    (e.find? fun sub =>
      sub.isConstOf ``Kernel.nbe.Engine.mk || sub.isConstOf ``Kernel.nbe.Store.mk).isSome
  if directHead && tgt.isApp && !hasStructLit tgt.appArg! then
    let saved ← saveState
    try evalTactic (← `(tactic| names_direct)); return
    catch _ => saved.restore
  -- 3. `LT.lt`: `const_name_of_packed`
  if tgt.isAppOf ``LT.lt then
    let saved ← saveState
    try
      evalTactic (← `(tactic| exact const_name_of_packed (by assumption) (by assumption) (by assumption) (by assumption)))
      return
    catch _ => saved.restore
  -- 4. `SliceIn`: `decl_params_slice_names` / `decl_result_params_names`
  if tgt.isAppOf ``SliceIn then
    let saved ← saveState
    try evalTactic (← `(tactic| exact decl_params_slice_names (by assumption))); return
    catch _ => saved.restore
    let saved ← saveState
    try evalTactic (← `(tactic| exact decl_result_params_names ‹_› ‹_›)); return
    catch _ => saved.restore
  -- 5. `Eq`: `with_reducible rfl` / `names_decide_true`
  if tgt.isAppOf ``Eq then
    let saved ← saveState
    try evalTactic (← `(tactic| with_reducible rfl)); return
    catch _ => saved.restore
    let saved ← saveState
    try evalTactic (← `(tactic| names_decide_true)); return
    catch _ => saved.restore
  -- 6. Contradictory boolean hypotheses (`phys_bool_absurd`)
  evalTactic (← `(tactic| phys_bool_absurd))


macro "names_core_close" : tactic =>
  `(tactic| first
    | names_core_fast
    | (names_clear_done_calls; phys_clear_calls; names_core_normalize; all_goals first | names_slot_write | names_close_leaf | names_closure_rebuild))

/-- Close an obligation with `names_core_fast`, or defer it to a `NamesObligStage` part. -/
def namesCoreAssertFact (parts : Model.ProofParts.ProofParts) (proof : Expr) : TacticM Unit :=
  namesRecordFact proof fun _ => do
    let saved ← saveState
    try evalTactic (← `(tactic| names_core_fast))
    catch _ =>
      saved.restore
      let g ← getMainGoal
      let target := (← instantiateMVars (← g.getType)).consumeMData
      let g ← g.replaceTargetDefEq (mkApp (mkConst ``NamesObligStage) target)
      parts.defer #[] g
      replaceMainGoal []

/-- The frame for a component, instantiated at its getter or at the function in the
admissibility motive. The getter selects the handle premises in both places. -/
def coreNamesFrameType (getter : Name) (fn : Expr) : MetaM Expr := do
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  let frame ← nameFrameType getter fn (Array.replicate arity false)
  let positions := match getter with
    | `Proof.Core.eval_app_loop1 => [10]
    | `Proof.Core.eval_app_loop2 | `Proof.Core.eval_app_loop3 | `Proof.Core.eval_app_loop4 => [3]
    | `Proof.Core.eval_app_loop5_loop0 => [14]
    | _ => []
  if positions.isEmpty then return frame
  forallTelescope frame fun binders goal => do
    let len := mkApp (mkConst ``NamesFrameContext.count) binders[0]!
    let body ← positions.foldrM (fun i acc => do mkArrow (← physHandlePrem binders[i + 1]! len) acc) goal
    mkForallFVars binders body

elab "core_names_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs => do
    let fn := mkApp (mkConst getter) fs
    let pred ← coreNamesFrameType getter fn
    let value ← mkLambdaFVars #[fs] pred
    addDecl (.defnDecl {
      «name» := getter ++ `names_frame
      levelParams := []
      type := ← inferType value
      value := value
      hints := .regular 0
      safety := .safe })

run_cmd do
  let names ← liftCoreM Layered.Check.EvaluatorFrame.evaluatorComponents
  liftTermElabM do
    EvaluatorFrame.declareFrames `CoreNamesFrames names coreNamesFrameType EvaluatorFrame.contextualAdm

/-- The name frame of a call inside the evaluator block: the component's frame from `frames`, or a
helper's proved frame. -/
def namesCoreFrameOf (frames : Expr) (fn : Expr) (args : Array Expr) (t : Expr) :
    MetaM (Option (Expr × Array Expr)) := do
  if let some n := fn.constName? then
    if (`Proof.Core).isPrefixOf n then
      return some (← EvaluatorFrame.getterFrame n frames, #[t] ++ args.extract 1 args.size)
  namesFrameOf none none fn args t

/-- A goal deferred to a later part at the close of a returned case. -/
def NamesCloseStage (P : Prop) : Prop := P

/-- A goal deferred to a later part at one piece of a returned case's carrier obligation. -/
def NamesLeafStage (P : Prop) : Prop := P

/-- Defer the main goal, generalized over its local context, to the next part, marked with the
stage `marker` it resumes at. -/
def deferNamesCoreGoal (parts : Model.ProofParts.ProofParts) (marker : Option Name) : TacticM Unit := do
  let mut g ← getMainGoal
  let target := (← instantiateMVars (← g.getType)).consumeMData
  if let some m := marker then
    g ← g.replaceTargetDefEq (mkApp (mkConst m) target)
  else if target.isForall || target.isLet then throwError "deferred goal is a binder: {target}"
  parts.defer #[] g
  replaceMainGoal []

/-- `names_core_close`, except that the pieces its last alternative leaves to the leaf closers
remain as goals. -/
def namesCloseSplit : TacticM Unit := do
  let saved ← saveState
  try evalTactic (← `(tactic| names_core_fast))
  catch _ =>
    saved.restore
    evalTactic (← `(tactic| (names_clear_done_calls; phys_clear_calls; names_core_normalize)))

/-- Close one piece of a returned case's carrier obligation, as a step of its own. -/
def closeNamesLeaf (parts : Model.ProofParts.ProofParts) : TacticM Unit := do
  unless ← parts.takeStep do
    deferNamesCoreGoal parts ``NamesLeafStage
    return
  let saved ← saveState
  try evalTactic (← `(tactic| first | names_slot_write | names_close_leaf | names_closure_rebuild))
  catch _ =>
    saved.restore
    let shown ← withMainContext do ppGoal (← getMainGoal)
    let decl ← Term.getDeclName?
    throwError "[{decl}] name goal not closed:\n{shown}"

/-- The returned value of a case keeps the carriers, from the facts recorded about its calls. -/
def closeNamesCore (parts : Model.ProofParts.ProofParts) (call : Ident) : TacticM Unit := do
  exposeNamesReturn call
  let saved ← saveState
  try namesCloseSplit
  catch _ =>
    saved.restore
    let residue ← namesResidue (← getMainGoal)
    let decl ← Term.getDeclName?
    throwError "[{decl}] name goal not closed:{residue}"
  for g in ← getGoals do
    setGoals [g]
    closeNamesLeaf parts
  setGoals []

/-- Mark a hypothesis as already processed by `namesCoreFacts`. -/
def markNamesFactDone (h : FVarId) : TacticM Unit := do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← h.getDecl).type
  if ty.isAppOf ``NamesFactDone then return
  let g' ← g.changeLocalDecl h (mkApp (mkConst ``NamesFactDone) ty)
  replaceMainGoal [g']

/-- Record what the frames of the body's returned calls conclude, one call per proof step.
Returns `true` when every call in the current goal has been processed, `false` if the remaining
calls were deferred to a later part. -/
partial def namesCoreFactsStep (parts : Model.ProofParts.ProofParts) (frames : Expr) (callbacks : Bool)
    (t ht hk : Expr) (deferStage : Name) : TacticM Bool := do
  let hyps ← withMainContext do return (← getLCtx).getFVarIds
  let pending ← withMainContext do
    hyps.filterM fun h => do
      let ty ← instantiateMVars (← h.getDecl).type
      if ty.isAppOf ``NamesFactDone then return false
      let some (_, lhs, rhs) := ty.eq? | return false
      return rhs.isAppOf ``Result.ok && !lhs.isAppOf ``Result.ok && !lhs.isAppOf ``Aeneas.Std.bind
  if pending.isEmpty then return true
  let edges ← withMainContext do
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
      if lhs.isAppOf ``Aeneas.Std.bind then return (h, #[], #[])
      let mut defs := (collectFVars {} rhs).fvarIds
      let mut i := 0
      while i < defs.size do
        for (tuple, parts) in aliases do
          if tuple == defs[i]! then
            defs := defs ++ parts.filter (!defs.contains ·)
        i := i + 1
      return (h, (collectFVars {} lhs).fvarIds, defs)
  let ready := edges.filter fun (h, uses, _) =>
    !(edges.any fun (h', _, defs) => h' != h && uses.any defs.contains)
  let (h, _, _) := if ready.isEmpty then edges[0]! else ready[0]!
  let info ← withMainContext do
    let some ld := (← getLCtx).find? h | return none
    let ty ← instantiateMVars ld.type
    let some (_, lhs, rhs) := ty.eq? | return none
    unless rhs.isAppOf ``Result.ok do return none
    return some (lhs.consumeMData, rhs)
  let some (lhs, rhs) := info | do
    markNamesFactDone h
    return false
  let head := lhs.getAppFn.constName?.getD .anonymous
  if callbacks && (head == ``nbe.Engine.guarded || head == ``nbe.Engine.under) then
    let under := head == ``nbe.Engine.under
    let lem := if under then ``under_keeps_names else ``guarded_keeps_names
    let proof ← withMainContext do mkAppM lem #[.fvar h, ht, hk]
    let g ← getMainGoal
    let (newGoal, keep, hen) ← withMainContext do
      let ty ← inferType proof
      let (mvars, _, concl) ← forallMetaTelescope ty
      let factName ← mkFreshUserName `namesCallback
      let g' ← g.assert factName concl (mkAppN proof mvars)
      let (_, g'') ← g'.intro1P
      return (g'', mvars[0]!.mvarId!, mvars[1]!.mvarId!)
    -- Mark outer call done on the continuation goal.
    setGoals [newGoal]
    markNamesFactDone h
    let newGoal ← getMainGoal
    setGoals [hen]
    let saved ← saveState
    try evalTactic (← `(tactic| names_core_fast))
    catch _ =>
      saved.restore
      deferNamesCoreGoal parts ``NamesObligStage
    setGoals [keep]
    -- Mark all outer call hypotheses as done in the callback goal so only the callback's own
    -- calls are processed when its unwound branches resume.
    let outerCalls ← withMainContext do
      (← getLCtx).getFVarIds.filterM fun x => do
        let ty ← instantiateMVars (← x.getDecl).type
        if ty.isAppOf ``NamesFactDone then return false
        let some (_, l, r) := ty.eq? | return false
        return r.isAppOf ``Result.ok && !l.isAppOf ``Result.ok && !l.isAppOf ``Aeneas.Std.bind
    for x in outerCalls do
      markNamesFactDone x
    let callback := mkIdent `callback
    if under then
      evalTactic (← `(tactic| intro input x output hin $callback:ident))
    else
      evalTactic (← `(tactic| intro input output hin $callback:ident))
    evalTactic (← `(tactic| core_opaque (try dsimp only at $callback:ident)))
    evalTactic (← `(tactic| unwind $callback:ident))
    let cbGoals ← getGoals
    for cbGoal in cbGoals do
      setGoals [cbGoal]
      deferNamesCoreGoal parts ``NamesCallbackStage
    setGoals [newGoal]
    if edges.size > 1 then
      deferNamesCoreGoal parts deferStage
      return false
    return true
  let frame ← withMainContext do namesCoreFrameOf frames lhs.getAppFn lhs.getAppArgs t
  if let some (frame, args) := frame then
    namesCoreAssertFact parts (mkApp4 (mkAppN frame args) rhs.appArg! (.fvar h) ht hk)
  namesCoreAddCallFact lhs t h
  markNamesFactDone h
  if edges.size > 1 then
    if ← parts.takeStep then
      namesCoreFactsStep parts frames callbacks t ht hk deferStage
    else
      deferNamesCoreGoal parts deferStage
      return false
  else
    return true

/-- Record the facts of one returned case of a component body; returns `true` when ready to close,
`false` when impossible (already closed) or when remaining calls were deferred. -/
def recordNamesCoreFacts (parts : Model.ProofParts.ProofParts) (call : Ident) (frames : Expr)
    (callbacks : Bool) (deferStage : Name) (checkImpossible : Bool := true) : TacticM Bool := do
  if checkImpossible then
    if ← EvaluatorFrame.closeImpossible call then return false
  let (t, ht, hk) ← namesFrameContext
  namesCoreFactsStep parts frames callbacks t ht hk deferStage

/-- The private theorem holding part `i` of the generated theorem `thm`. -/
def namesCorePartName (env : Environment) (thm : Name) (i : Nat) : Name :=
  mkPrivateName env (.num (thm ++ `corePart) i)

/-- The walk steps one part of a generated theorem takes before it defers the remaining goals. -/
def namesCorePartSteps : Nat := 1

/-- Add the next part of the generated theorem `thm`. The first part runs `start` on the statement,
a later one runs `resume` on the goals the previous part left pending while its step budget lasts.
Goals left at the end of the budget become `continuation` premises of the part; the part without
any adds `thm` itself. -/
def elabNamesCorePart (thm : Name) (statement : TermElabM Term)
    (start resume : Model.ProofParts.ProofParts → TacticM Unit) : TermElabM Unit :=
  Term.withDeclName thm do
    let env ← getEnv
    let mut part := 0
    while env.contains (namesCorePartName env thm part) do part := part + 1
    let steps ← IO.mkRef namesCorePartSteps
    let parts : Model.ProofParts.ProofParts := ⟨some steps, ← IO.mkRef #[]⟩
    let prove (tac : TacticM Unit) (target : Expr) : TermElabM Expr := do
      let proof ← mkFreshExprSyntheticOpaqueMVar target
      let open_ ← Tactic.run proof.mvarId! (Tactic.withoutRecover tac)
      Term.synthesizeSyntheticMVarsNoPostponing
      unless open_.isEmpty do throwError "{thm}: the walk left {open_.length} goals open"
      instantiateMVars proof
    let (target, proof) ← if part == 0 then do
        let target ← instantiateMVars (← Term.elabType (← statement))
        Term.synthesizeSyntheticMVarsNoPostponing
        let target ← instantiateMVars target
        pure (target, ← prove (start parts) target)
      else do
        let prev := namesCorePartName env thm (part - 1)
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
      «name» := if deferred.isEmpty then thm else namesCorePartName env thm part
      levelParams := [], type, value })

/-- Elaborate the parts of the generated theorem `thm`, each by its own command `part`, until the
theorem exists. A part that fails reports its error and ends the sequence. -/
def elabNamesCoreParts (thm : Name) (part : Syntax) : CommandElabM Unit := do
  let mut i := 0
  while !(← getEnv).contains thm do
    elabCommand part
    if !(← getEnv).contains thm && !(← getEnv).contains (namesCorePartName (← getEnv) thm i) then return
    i := i + 1

/-- Walk a component body: a bound branch first shows its value keeps the carriers, then the rest
continues from that fact. A walk step beyond the part's step budget defers its goal to the next
part. -/
partial def runCoreNames (parts : Model.ProofParts.ProofParts) (call : Ident) (frames : Expr) (fuel : Nat) :
    TacticM Unit := do
  if fuel == 0 then throwError "name frame proof did not terminate"
  unless ← parts.takeStep do
    deferNamesCoreGoal parts none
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
    unless (← getMainTarget).isAppOf ``KeepsNames.keeps do return false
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
    let projectionContinuation :=
      (← Term.getDeclName?) == some `Proof.Core.projection_type_loop0_loop0.names_step
    if !projectionContinuation && !carriesTermSlice.isSome && !optionHandle &&
        !(matcher && value.isConstOf ``Bool) then
      match ← physJoinInvariant x with
      | some p =>
        let ps ← Term.exprToSyntax p
        evalTactic (← `(tactic| refine names_bind_inv $ps $call ?_ ?_))
      | none => evalTactic (← `(tactic| refine names_bind $call ?_ ?_))
      return true
    return false
  if next then
    match ← getGoals with
    | [left, right] =>
      setGoals [left]
      evalTactic (← `(tactic| clear $call:ident; intro boundValue $call:ident))
      runCoreNames parts call frames (fuel - 1)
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
      evalTactic (← `(tactic| try simp only [keeps_names_pair, keeps_names_inl, keeps_names_inr] at $frame:ident))
      evalTactic (← `(tactic| try casesm* KeepsNames.keeps _ _ ∧ _))
      runCoreNames parts call frames (fuel - 1)
      setGoals (leftGoals ++ (← getGoals))
    | _ => throwError "unexpected number of name obligations"
  else
    let reduced ← advanceCarrier call
    if reduced then
      let goals ← getGoals
      let mut remaining := #[]
      for goal in goals do
        setGoals [goal]
        runCoreNames parts call frames (fuel - 1)
        remaining := remaining ++ (← getGoals).toArray
      setGoals remaining.toList
    else if ← recordNamesCoreFacts parts call frames true ``NamesFactsStage then
      -- the close is a step of its own: a goal deferred here resumes with its facts recorded
      if ← parts.takeStep then closeNamesCore parts call
      else deferNamesCoreGoal parts ``NamesCloseStage

/-- Run `x` with the core block's aliases kept opaque and with the helpers that have a frame kept
as calls, so that their frames apply. -/
def withCoreNamesUnfold {α : Type} (x : TacticM α) : TacticM α :=
  withCanUnfoldPred (fun cfg info => do
    if (`Proof.Core).isPrefixOf info.name && info.name != ``Proof.Core.Functions then
      return false
    if (← getEnv).contains (info.name ++ `names_kept) then return false
    canUnfoldDefault cfg info) x

/-- Walk the body behind `call`. -/
def coreNamesWalk (parts : Model.ProofParts.ProofParts) (call : Ident) : TacticM Unit := do
  let frames ← withMainContext do return (← getLocalDeclFromUserName `frames).toExpr
  withCoreNamesUnfold (runCoreNames parts call frames 500)

/-- Continue a deferred goal at the stage it is marked with. -/
def coreNamesResume (parts : Model.ProofParts.ProofParts) (call : Ident) : TacticM Unit := do
  let g ← getMainGoal
  let target := (← instantiateMVars (← g.getType)).consumeMData
  if target.isAppOfArity ``NamesFactsStage 1 then
    discard parts.takeStep
    replaceMainGoal [← g.replaceTargetDefEq target.appArg!]
    let frames ← withMainContext do return (← getLocalDeclFromUserName `frames).toExpr
    withCoreNamesUnfold do
      if ← recordNamesCoreFacts parts call frames true ``NamesFactsStage false then
        if ← parts.takeStep then closeNamesCore parts call
        else deferNamesCoreGoal parts ``NamesCloseStage
  else if target.isAppOfArity ``NamesCallbackStage 1 then
    discard parts.takeStep
    replaceMainGoal [← g.replaceTargetDefEq target.appArg!]
    let frames ← withMainContext do return (← getLocalDeclFromUserName `frames).toExpr
    let cbCall := mkIdent `callback
    withCoreNamesUnfold do
      if ← recordNamesCoreFacts parts cbCall frames false ``NamesCallbackStage true then
        if ← parts.takeStep then closeNamesCore parts cbCall
        else deferNamesCoreGoal parts ``NamesCallbackCloseStage
  else if target.isAppOfArity ``NamesCallbackCloseStage 1 then
    discard parts.takeStep
    replaceMainGoal [← g.replaceTargetDefEq target.appArg!]
    withCoreNamesUnfold (closeNamesCore parts (mkIdent `callback))
  else if target.isAppOfArity ``NamesObligStage 1 then
    discard parts.takeStep
    replaceMainGoal [← g.replaceTargetDefEq target.appArg!]
    withCoreNamesUnfold do
      let saved ← saveState
      try namesCloseSplit
      catch _ =>
        saved.restore
        let residue ← namesResidue (← getMainGoal)
        let decl ← Term.getDeclName?
        throwError "[{decl}] name obligation not discharged:{residue}"
      for g' in ← getGoals do
        setGoals [g']
        closeNamesLeaf parts
      setGoals []
  else if target.isAppOfArity ``NamesCloseStage 1 then
    discard parts.takeStep
    replaceMainGoal [← g.replaceTargetDefEq target.appArg!]
    withCoreNamesUnfold (closeNamesCore parts call)
  else if target.isAppOfArity ``NamesLeafStage 1 then
    replaceMainGoal [← g.replaceTargetDefEq target.appArg!]
    withCoreNamesUnfold (closeNamesLeaf parts)
  else coreNamesWalk parts call

/-- The next part of `C.names_step`: the first part unfolds the body and starts the walk, a later
one continues the walk on the goals the previous part left pending. -/
elab "names_core_part " n:ident : command => liftTermElabM do
  let component := n.getId
  let frame := mkIdent (component ++ `names_frame)
  let body := mkIdent (component ++ `body)
  let eqBody := mkIdent (component ++ `eq_body)
  let fs := mkIdent `fs
  let frames := mkIdent `frames
  let call := mkIdent `call
  elabNamesCorePart (component ++ `names_step)
    (`(∀ {$fs : Proof.Core.Functions} ($frames : CoreNamesFrames $fs), $frame (Proof.Core.body $fs)))
    (fun parts => do
      evalTactic (← `(tactic|
        (intro $fs $frames
         unfold $frame
         intro c
         intros
         name_phys_call $call
         rw [$eqBody:term] at $call:ident
         core_opaque dsimp only [$body:term] at $call:ident
         try simp only [scope_backend.PackedNode.binary, scope_backend.PackedNode.unary,
           scope_backend.PackedNode.impl.kind, scope_backend.PackedNode.extra_index, names_packed_kind_eq,
           names_packed_kind_ne, bind_ok, bind_tc_ok, decide_eq_true_eq, ne_eq, ite_not, core.option.Option.as_mut, core.option.Option.as_ref,
           core.option.Option.take] at $call:ident
         core_opaque expose_tuple_aliases)))
      coreNamesWalk parts call)
    (fun parts => coreNamesResume parts call)

elab "names_core_steps " ns:ident* : command => do
  for n in ns do
    let getter := mkIdent n.getId
    elabCommand (← `(command| core_names_type $getter))
    elabNamesCoreParts (n.getId ++ `names_step) (← `(command| names_core_part $getter))

/-- Elaborate the step theorems of the `i`-th of `n` slices of the evaluator block. -/
elab "names_core_slice " i:num n:num : command => do
  let comps ← liftCoreM Layered.Check.EvaluatorFrame.evaluatorComponents
  let k := (comps.size + n.getNat - 1) / n.getNat
  for c in comps.extract (i.getNat * k) ((i.getNat + 1) * k) do
    let id := mkIdent c
    elabCommand (← `(command| names_core_steps $id:ident))
