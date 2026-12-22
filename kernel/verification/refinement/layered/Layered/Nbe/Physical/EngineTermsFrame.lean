import Layered.Check.EvaluatorFrame
import LeapRefinement.Fixpoint
import Layered.Nbe.Physical.CoreBodies
import Layered.Nbe.Physical.CoreBodiesA1
import Layered.Nbe.Physical.CoreBodiesB
import Layered.Nbe.Physical.CoreBodiesC1
import Layered.Nbe.Physical.CoreBodiesC2
import Layered.Nbe.Physical.CoreBodiesD
import Layered.Nbe.Physical.CoreBodiesE
import Layered.Check.Unwind

/-! # Term-field preservation in the evaluator

The core evaluator changes its local evaluator state while retaining its
input terms. The induction ranges over the generated mutual fixpoint,
including closure captures, error payloads and callbacks that return an
engine. Each component's proof follows the extracted binds.
-/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Lean Elab Meta Command Tactic

/-- Returned engines and bare term stores, including those inside a product
or sum, retain the input terms. A returned closure preserves the same
property when supplied with a capture satisfying it. -/
class KeepsTerms (α : Type) where
  keeps : term.Terms → α → Prop

private instance (priority := low) keepsUntracked {α : Type} : KeepsTerms α := ⟨fun _ _ => True⟩
instance : KeepsTerms nbe.Engine := ⟨fun t e => e.t = t⟩
instance : KeepsTerms term.Terms := ⟨fun t out => out = t⟩
instance {α β} [KeepsTerms α] [KeepsTerms β] : KeepsTerms (α × β) :=
  ⟨fun t p => KeepsTerms.keeps t p.1 ∧ KeepsTerms.keeps t p.2⟩
instance {α β} [KeepsTerms α] [KeepsTerms β] : KeepsTerms (α ⊕ β) :=
  ⟨fun t => Sum.elim (KeepsTerms.keeps t) (KeepsTerms.keeps t)⟩

instance {α β} [KeepsTerms α] [KeepsTerms β] : KeepsTerms (α → β) :=
  ⟨fun t f => ∀ x, KeepsTerms.keeps t x → KeepsTerms.keeps t (f x)⟩
instance : KeepsTerms nbe.Engine.conv_lambdas.closure :=
  ⟨fun t c => c.2.2.1.t = t⟩
instance : KeepsTerms nbe.Engine.conv_pis.closure :=
  ⟨fun t c => c.2.2.1.t = t⟩
instance : KeepsTerms nbe.Engine.conv_structure_eta.closure :=
  ⟨fun t c => c.2.2.2.2.2.1.t = t⟩

private partial def engineInput (x : Expr) (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnf ty
  if ty.isConstOf ``nbe.Engine then return some x
  else if ty.isAppOfArity ``Prod 2 then
    if let some e ← engineInput (← mkAppM ``Prod.fst #[x]) ty.appFn!.appArg! then return some e
    else engineInput (← mkAppM ``Prod.snd #[x]) ty.appArg!
  else return none

private def frameParameters (fnName : Name) : MetaM (Array Bool) := do
  let fn ← mkConstWithFreshMVarLevels fnName
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  let fiName := fnName ++ `fixpoint_induct
  let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) fnName
    | return Array.replicate arity false
  if info.declNames.size != 1 then return Array.replicate arity false
  executeReservedNameAction fiName
  let fi ← mkConstWithFreshMVarLevels fiName
  let all ← forallTelescope (← inferType fn)
    fun xs _ => xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let fixed ← forallTelescope (← inferType fi) fun xs _ => do
    (xs.extract 0 (xs.size - 3)).mapM fun x => return (← x.fvarId!.getDecl).userName
  return all.map (fun x => fixed.contains x)

private def frameArgs (args : Array Expr) (parameters : Array Bool) : Array Expr :=
  let fixed := (args.zip parameters).filterMap fun (x, b) => if b then some x else none
  let rest := (args.zip parameters).filterMap fun (x, b) => if b then none else some x
  fixed ++ rest

/-- Check the result shape after unfolding generated type aliases so that
the fallback for ordinary values cannot hide a retained engine or store. -/
private partial def checkTermCarriers (ty : Expr) : MetaM Bool := do
  let shape ← whnf ty
  let carriesTerms ←
    if shape.isConstOf ``nbe.Engine || shape.isConstOf ``term.Terms then
      pure true
    else if shape.isAppOfArity ``Prod 2 || shape.isAppOfArity ``Sum 2 then
      let left ← checkTermCarriers shape.appFn!.appArg!
      let right ← checkTermCarriers shape.appArg!
      pure (left || right)
    else if shape.isForall then
      let domain ← checkTermCarriers shape.bindingDomain!
      let codomain ← withLocalDeclD `x shape.bindingDomain! fun x =>
        checkTermCarriers (shape.bindingBody!.instantiate1 x)
      pure (domain || codomain)
    else
      pure ((shape.find? fun e => e.isConstOf ``nbe.Engine || e.isConstOf ``term.Terms).isSome)
  if carriesTerms then
    let inst ← synthInstance (mkApp (mkConst ``KeepsTerms) ty)
    if inst.getAppFn.isConstOf ``keepsUntracked then
      throwError "term-field frame is missing a carrier in {ty}"
  return carriesTerms

private def frameType (fn : Expr) (parameters : Array Bool) : MetaM Expr := do
  forallTelescopeReducing (← inferType fn) fun xs result => do
    let mut foundInput := none
    for x in xs do
      if let some found ← engineInput x (← inferType x) then
        foundInput := some found
        break
    let some en := foundInput | throwError "engine input not found for {fn}"
    -- A helper that receives the engine fields as separate arguments rebuilds
    -- its returned engine from the explicit term store.
    let explicitTerms ← xs.findM? fun x => return (← whnf (← inferType x)).isConstOf ``term.Terms
    let t ← match explicitTerms with
      | some t => pure t
      | none => mkAppM ``nbe.Engine.t #[en]
    unless result.isAppOfArity ``Result 1 do
      throwError "expected evaluator result for {fn}, got {result}"
    discard <| checkTermCarriers result.appArg!
    withLocalDeclD `out result.appArg! fun out => do
      let eq ← mkEq (mkAppN fn xs) (← mkAppM ``Result.ok #[out])
      let keeps ← mkAppM ``KeepsTerms.keeps #[t, out]
      let implication ← mkArrow eq keeps
      mkForallFVars ((frameArgs xs parameters).push out) implication

elab "core_frame_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs => do
    let pred ← frameType (mkApp (mkConst getter) fs) (Array.replicate (← forallTelescope (← inferType (mkApp (mkConst getter) fs)) fun xs _ => pure xs.size) false)
    let declName := getter ++ `terms_frame
    let value ← mkLambdaFVars #[fs] pred
    let type ← inferType value
    addDecl (.defnDecl {
      «name» := declName
      levelParams := []
      type := type
      value := value
      hints := .regular 0
      safety := .safe })


open Lean.Order

open Layered.Check.EvaluatorFrame

run_cmd do
  let names ← liftCoreM evaluatorComponents
  liftTermElabM do
    declareFrames `CoreTermFrames names (fun _ f => do
      let arity ← forallTelescope (← inferType f) fun xs _ => pure xs.size
      frameType f (Array.replicate arity false)) pointAdm

elab "name_last_early " id:ident : tactic => withMainContext do
  let some last := (← getLCtx).getFVarIds.back? | throwError "empty local context"
  let g ← (← getMainGoal).rename last id.getId
  replaceMainGoal [g]

syntax "finish_atomic_core_frame " ident ident : tactic

private def collectCallbackFrame (h : LocalDecl) (head : Name) (args : Array Expr) (out : Expr)
    (frames : Ident) : TacticM Ident := do
  let en := args[3]!
  let lhs ← mkAppM ``nbe.Engine.t #[← mkAppM ``Prod.snd #[out]]
  let rhs ← mkAppM ``nbe.Engine.t #[en]
  let statement ← Term.exprToSyntax (← mkEq lhs rhs)
  let fresh := mkIdent (← mkFreshUserName `callbackFrame)
  let call := mkIdent h.userName
  let rule := mkIdent (if head == ``nbe.Engine.guarded then `Layered.Check.guarded_keeps_terms
    else `Layered.Check.under_keeps_terms)
  evalTactic (← `(tactic|
    have $fresh:ident : $statement := by
      refine $rule:ident ?_ $call:ident
      intros
      name_last_early callback
      core_opaque (try dsimp only at callback)
      unwind callback
      all_goals finish_atomic_core_frame callback $frames:ident))
  pure fresh

private def helperFrames (frames : Option Ident := none) (callbacks : Bool := true) (localFrames : Array (Ident × Ident) := #[]) : TacticM (Array Ident) := withMainContext do
  let localFrames ← localFrames.mapM fun (f, ih) => do
    pure ((← getLocalDeclFromUserName f.getId).toExpr, (← getLocalDeclFromUserName ih.getId).toExpr)
  let env ← getEnv
  let frameHyp ← frames.mapM fun frameId => return (← getLocalDeclFromUserName frameId.getId).toExpr
  let hyps := (← getLCtx).getFVarIds
  let mut facts := #[]
  for h in hyps do
    let ty ← instantiateMVars (← h.getDecl).type
    let some (_, lhs, rhs) := ty.eq? | continue
    unless rhs.isAppOf ``Result.ok do continue
    let fn := lhs.consumeMData.getAppFn
    let mut args := lhs.getAppArgs
    if let some frameId := if callbacks then frames else none then
      if let some callee := fn.constName? then
        if callee == ``nbe.Engine.guarded || callee == ``nbe.Engine.under then
          let discovered ← collectCallbackFrame (← h.getDecl) callee args rhs.appArg! frameId
          facts := facts.push discovered
          continue
    let frame ← if let some (_, frame) := localFrames.find? fun (f, _) => f == fn then
        pure (some frame)
      else
      match fn.constName? with
      | none => pure none
      | some n =>
        if let some h := frameHyp.filter (fun _ => (`Proof.Core).isPrefixOf n) then
          args := args.extract 1 args.size
          pure (some (← getterFrame n h))
        else
          let frameName := n ++ `terms_kept
          if env.contains frameName then
            args := frameArgs args (← frameParameters n)
            pure (some (mkConst frameName fn.constLevels!))
          else pure none
    let some frame := frame | continue
    let proof := mkApp2 (mkAppN frame args) rhs.appArg! (.fvar h)
    let type ← inferType proof
    let localName ← mkFreshUserName `termFrame
    let g ← (← getMainGoal).assert localName type proof
    let (_, g) ← g.intro1P
    replaceMainGoal [g]
    facts := facts.push (mkIdent localName)
  return facts

private theorem keepOutput {α : Type} [KeepsTerms α] {x y : α}
    (t : term.Terms) (h : ok x = ok y) (hx : KeepsTerms.keeps t x) :
    KeepsTerms.keeps t y := by
  cases Result.ok_injective h
  exact hx

private def exposeReturn (call : Ident) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let decl ← getLocalDeclFromUserName call.getId
  let some (_, lhs, rhs) := decl.type.eq? | return
  let lhs := lhs.headBeta.consumeMData
  unless lhs.isAppOf ``Result.ok do
    evalTactic (← `(tactic| try cases Result.ok_injective $call:ident))
    return
  let target ← g.getType
  if target.isAppOf ``KeepsTerms.keeps && target.appArg! == rhs.appArg! then
    let pf := mkAppN (mkConst ``keepOutput)
      #[target.getArg! 0, target.getArg! 1, lhs.appArg!, rhs.appArg!, target.getArg! 2, decl.toExpr]
    let m ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appFn! lhs.appArg!)
    g.assign (mkApp pf m)
    replaceMainGoal [m.mvarId!]
  else
    evalTactic (← `(tactic| cases Result.ok_injective $call:ident))

private def finishTermFrames (call : Ident) (frames : Option Ident := none) (callbacks : Bool := true) (localFrames : Array (Ident × Ident) := #[]) : TacticM Unit := do
  if ← closeImpossible call then return
  let facts ← helperFrames frames callbacks localFrames
  let facts ← withMainContext do
    let mut result := #[]
    for ld in ← getLCtx do
      if ld.userName.toString.startsWith "joinedFrame" then
        result := result.push (mkIdent ld.userName)
    return result ++ facts
  exposeReturn call
  if ← closeEdges ``KeepsTerms.keeps facts then return
  let casesAt ← constructorFacts
  evalTactic (← `(tactic| simp only [KeepsTerms.keeps, true_and, and_true, Sum.elim_inl, Sum.elim_inr,
    Prod.fst, Prod.snd, $[$casesAt:ident],*] at $[$facts]* ⊢))
  unless (← getUnsolvedGoals).isEmpty do
    withMainContext do
      let mut equalities := #[]
      let mut shapes := #[]
      for f in facts do
        let ld ← getLocalDeclFromUserName f.getId
        if let some (ty, _, _) := ld.type.eq? then
          if ty.isConstOf ``term.Terms then
            equalities := equalities.push f
          else
            shapes := shapes.push f
        else
          shapes := shapes.push f
      unless equalities.isEmpty do
        evalTactic (← `(tactic| try simp only [$[$equalities:ident],*] at $[$shapes]* ⊢))
  unless (← getUnsolvedGoals).isEmpty do
    try
      evalTactic (← `(tactic|
        first
        | assumption
        | (simp only [$[$facts:ident],*] <;> (repeat' constructor) <;> assumption)
        | (repeat' first
             | assumption
             | rfl
             | apply True.intro
             | apply And.intro
             | (rintro ⟨_, _, _, _⟩ held; exact held)
             | intro
           done)
        | (obtain ⟨introKeep, _, _, backKeep⟩ := $(facts.back?.getD (mkIdent `unknown)):ident
           exact backKeep _ introKeep)
        | solve_by_elim only [Eq.refl, True.intro, And.intro, $[$facts:ident],*]))
    catch _ =>
      withMainContext do
        let target ← getMainTarget
        let mut detail := #[]
        for ld in ← getLCtx do
          if casesAt.any (fun n => n.getId == ld.userName) || facts.any (fun n => n.getId == ld.userName) then
            detail := detail.push ld.type
        let callType := (← getLocalDeclFromUserName call.getId).type
        let lhs := (callType.eq?.map fun (_, lhs, _) => lhs.consumeMData).getD callType
        let head := lhs.getAppFn
        let arg := lhs.getAppArgs[lhs.getAppNumArgs - 2]?
        let argHead := arg.map fun x => x.consumeMData.getAppFn
        throwError "term-frame goal {target}; call head: {head}; bound head: {argHead}; frame facts: {detail}"

elab_rules : tactic
  | `(tactic| finish_atomic_core_frame $call:ident $frames:ident) =>
    finishTermFrames call (some frames) false

elab "expose_tuple_aliases" : tactic => withMainContext do
  let locals := (← getLCtx).getFVarIds
  for fvar in locals do
    let decl ← fvar.getDecl
    if let some n := decl.type.getAppFn.constName? then
      if n.toString.endsWith ".closure" || n.toString.contains ".closure_" then
        let type ← whnf decl.type
        if type.isAppOf ``Prod then
          let g ← (← getMainGoal).changeLocalDecl fvar type
          replaceMainGoal [g]

private theorem kept_bind {α β} [KeepsTerms α] [KeepsTerms β]
    {t : term.Terms} {a : Result α} {k : α → Result β} {out : β}
    (call : Aeneas.Std.bind a k = ok out)
    (bound : ∀ v, a = ok v → KeepsTerms.keeps t v)
    (then_ : ∀ v, KeepsTerms.keeps t v → k v = ok out → KeepsTerms.keeps t out) :
    KeepsTerms.keeps t out := by
  obtain ⟨v, h, h'⟩ := bind_eq_ok call
  exact then_ v (bound v h) h'

private def runCoreFrame (call : Ident) (frames : Option Ident) (localFrames : Array (Ident × Ident)) : TacticM Unit :=
  walk call (do evalTactic (← `(tactic| refine kept_bind $call:ident ?_ ?_)))
    (finishTermFrames call frames true localFrames) 500

elab "joined_frame " call:ident " from " frames:ident : tactic =>
  runCoreFrame call (some frames) #[]

macro "core_frame_close " call:ident " from " frames:ident : tactic =>
  `(tactic| (core_opaque (expose_tuple_aliases; joined_frame $call:ident from $frames:ident)))

elab "name_last " id:ident : tactic => withMainContext do
  let some last := (← getLCtx).getFVarIds.back? | throwError "empty local context"
  let g ← (← getMainGoal).rename last id.getId
  replaceMainGoal [g]

elab "walk_terms_frame " call:ident : tactic => runCoreFrame call none #[]
elab "walk_terms_loop " call:ident loop:ident ih:ident : tactic =>
  runCoreFrame call none #[(loop, ih)]

elab "helper_frame_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  let levels := (← getConstInfo getter).levelParams
  let pred ← frameType (mkConst getter (levels.map mkLevelParam)) (← frameParameters getter)
  addDecl (.defnDecl {
    «name» := getter ++ `TermsFrame
    levelParams := levels
    type := mkSort .zero
    value := pred
    hints := .regular 0
    safety := .safe })

elab "intro_fixed_frame " n:ident : tactic => withMainContext do
  let declName ← realizeGlobalConstNoOverloadWithInfo n
  let n := (← frameParameters declName).count true
  let (_, g) ← (← getMainGoal).introN n
  replaceMainGoal [g]

open Layered.Check



/-- Derive the term-field frame using partial induction for recursive helpers. -/
elab "derive_terms_frame " fn:ident : command => do
  let declName ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let frameType := mkIdent (declName ++ `TermsFrame)
  let theoremName := mkIdent (declName ++ `terms_kept)
  let recursive ← liftTermElabM do
    let env ← getEnv
    Leap.Refinement.Fixpoint.singletonFixpoint env declName
  elabCommand (← `(command| helper_frame_type $fn))
  if recursive then
    elabCommand (← `(command|
      theorem $theoremName:ident : $frameType := by
        unfold $frameType
        intro_fixed_frame $fn
        partial_induct $fn
        intro loop ih
        intros
        name_last call
        walk_terms_loop call loop ih))
  else
    elabCommand (← `(command|
      theorem $theoremName:ident : $frameType := by
        unfold $frameType
        intros
        name_last call
        unfold $fn at call
        walk_terms_frame call))

derive_terms_frame Kernel.nbe.region.Engine.insert_nat_id
derive_terms_frame Kernel.nbe.region.Engine.insert_head
derive_terms_frame Kernel.nbe.region.Engine.set_whnf
derive_terms_frame Kernel.nbe.region.Engine.set_red
derive_terms_frame Kernel.nbe.region.Engine.insert_literal
derive_terms_frame Kernel.nbe.region.Engine.insert_subst_id
derive_terms_frame Kernel.nbe.region.Engine.insert_var
derive_terms_frame Kernel.nbe.region.Engine.insert_sort
derive_terms_frame Kernel.nbe.region.Engine.insert_eval_region
derive_terms_frame Kernel.nbe.region.Engine.insert_closure
derive_terms_frame Kernel.nbe.region.Engine.insert_unfolded
derive_terms_frame Kernel.nbe.region.Engine.record_congruence_region
derive_terms_frame Kernel.nbe.region.Engine.insert_conv_verdict
derive_terms_frame Kernel.nbe.region.Engine.insert_prop
derive_terms_frame Kernel.nbe.region.Engine.insert_checked
derive_terms_frame Kernel.nbe.region.Engine.insert_type
derive_terms_frame Kernel.nbe.region.Engine.insert_infer
derive_terms_frame Kernel.nbe.region.Engine.record_expensive_whnf

derive_terms_frame Kernel.nbe.reduction.ReductionCheckpoint.restore
derive_terms_frame Kernel.nbe.Engine.whnf_walk_loop0
derive_terms_frame Kernel.nbe.Engine.whnf_walk_loop1
derive_terms_frame Kernel.nbe.Engine.nat_from_whnf_loop1
derive_terms_frame Kernel.nbe.Engine.fail
derive_terms_frame Kernel.nbe.Engine.heartbeat
derive_terms_frame Kernel.nbe.Engine.charge_probe
derive_terms_frame Kernel.nbe.Engine.fail_depth_limit
derive_terms_frame Kernel.nbe.Engine.level_eq
derive_terms_frame Kernel.nbe.Engine.fail_str
derive_terms_frame Kernel.nbe.Engine.push
derive_terms_frame Kernel.nbe.Engine.nat
derive_terms_frame Kernel.nbe.Engine.neutral_apply_head_inner
derive_terms_frame Kernel.nbe.Engine.neutral_apply_head_scratch
derive_terms_frame Kernel.nbe.Engine.neutral_apply_head
derive_terms_frame Kernel.nbe.Engine.neutral_apply_slice_inner
derive_terms_frame Kernel.nbe.Engine.neutral_apply_slice_scratch
derive_terms_frame Kernel.nbe.Engine.neutral_apply_slice
derive_terms_frame Kernel.nbe.Engine.apply_many_loop0_loop0
derive_terms_frame Kernel.nbe.diagnostic.Engine.diagnostic'
derive_terms_frame Kernel.nbe.Engine.fail_lookup
derive_terms_frame Kernel.nbe.Engine.lookup
derive_terms_frame Kernel.nbe.Engine.intern_frame_one_inner
derive_terms_frame Kernel.nbe.Engine.intern_frame_one_scratch
derive_terms_frame Kernel.nbe.Engine.intern_frame_one
derive_terms_frame Kernel.nbe.Engine.intern_frame_inner
derive_terms_frame Kernel.nbe.Engine.intern_frame_scratch
derive_terms_frame Kernel.nbe.Engine.intern_frame
derive_terms_frame Kernel.nbe.Engine.prune_pushed
derive_terms_frame Kernel.nbe.Engine.extend_inner
derive_terms_frame Kernel.nbe.Engine.extend_scratch
derive_terms_frame Kernel.nbe.Engine.extend
derive_terms_frame Kernel.nbe.Engine.eval_under_args_mut_loop
derive_terms_frame Kernel.nbe.Engine.prune
derive_terms_frame Kernel.nbe.Engine.masked_key
derive_terms_frame Kernel.nbe.Engine.exact_vars
derive_terms_frame Kernel.nbe.Engine.complete_env_loop0
derive_terms_frame Kernel.nbe.Engine.complete_env
derive_terms_frame Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_terms_frame Kernel.nbe.Engine.sparse_key_loop1
derive_terms_frame Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_terms_frame Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_terms_frame Kernel.nbe.Engine.sparse_frame
derive_terms_frame Kernel.nbe.Engine.prune_sparse_loop0
derive_terms_frame Kernel.nbe.Engine.prune_sparse
derive_terms_frame Kernel.nbe.Engine.sparse_key
derive_terms_frame Kernel.nbe.Engine.fast_key_env_slow
derive_terms_frame Kernel.nbe.Engine.fast_key_env_inline
derive_terms_frame Kernel.nbe.Engine.neutral_proj
derive_terms_frame Kernel.nbe.Engine.unknown_decl
derive_terms_frame Kernel.nbe.Engine.decl
derive_terms_frame Kernel.nbe.Engine.never_zero
derive_terms_frame Kernel.nbe.Engine.projection_error
derive_terms_frame Kernel.nbe.Engine.import_level
derive_terms_frame Kernel.nbe.Engine.subst_level
derive_terms_frame Kernel.nbe.Engine.sort
derive_terms_frame Kernel.nbe.Engine.const_levels_loop
derive_terms_frame Kernel.nbe.Engine.list
derive_terms_frame Kernel.nbe.Engine.const_levels
derive_terms_frame Kernel.nbe.Engine.subst_list_loop
derive_terms_frame Kernel.nbe.Engine.subst_list
derive_terms_frame Kernel.nbe.Engine.check_constant
derive_terms_frame Kernel.nbe.Engine.impl.known
derive_terms_frame Kernel.nbe.Engine.constant
derive_terms_frame Kernel.nbe.Engine.named
derive_terms_frame Kernel.nbe.Engine.impl.string_expansion_supported
derive_terms_frame Kernel.nbe.Engine.string_type
derive_terms_frame Kernel.nbe.Engine.fresh
derive_terms_frame Kernel.nbe.diagnostic.Engine.binder_failure
derive_terms_frame Kernel.nbe.Engine.closed_loop
derive_terms_frame Kernel.nbe.Engine.closed
derive_terms_frame Kernel.nbe.diagnostic.Engine.source_binder
derive_terms_frame Kernel.nbe.diagnostic.Engine.replace_invalid_proj
derive_terms_frame Kernel.nbe.Engine.take_error_if_msg
derive_terms_frame Kernel.nbe.Engine.infer_compound_loop1_loop0
derive_terms_frame Kernel.nbe.Engine.binds_unused
derive_terms_frame Kernel.nbe.Engine.literal
derive_terms_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_terms_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_terms_frame Kernel.nbe.Engine.conv_loop
derive_terms_frame Kernel.nbe.Engine.same_closure
derive_terms_frame Kernel.nbe.Engine.nat_predecessor
derive_terms_frame Kernel.nbe.Engine.levels_eq_loop
derive_terms_frame Kernel.nbe.Engine.levels_eq
derive_terms_frame Kernel.nbe.Engine.same_head
derive_terms_frame Kernel.nbe.Engine.apply_stuck
derive_terms_frame Kernel.nbe.Engine.check_proj_opaque
derive_terms_frame Kernel.nbe.Engine.same_opaque_atom_loop
derive_terms_frame Kernel.nbe.Engine.same_opaque_atom
derive_terms_frame Kernel.nbe.Engine.neutral_apply
derive_terms_frame Kernel.nbe.Engine.nat_constructor
derive_terms_frame Kernel.nbe.Engine.value_type_expected
derive_terms_frame Kernel.nbe.Engine.subst_root
derive_terms_frame Kernel.nbe.Engine.string_parts
derive_terms_frame Kernel.nbe.Engine.absent_arguments
derive_terms_frame Kernel.nbe.Engine.absent_pair_loop
derive_terms_frame Kernel.nbe.Engine.absent_pair
derive_terms_frame Kernel.nbe.Engine.congruent_chain_loop0_loop0
derive_terms_frame Kernel.nbe.Engine.congruent_chain_loop0
derive_terms_frame Kernel.nbe.Engine.congruent_chain
derive_terms_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_terms_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_terms_frame Kernel.nbe.Engine.pi_uses_binder
derive_terms_frame Kernel.nbe.Engine.eval_const_head
derive_terms_frame Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_terms_frame Kernel.nbe.Engine.major_function_expected
derive_terms_frame Kernel.nbe.Engine.native_count
derive_terms_frame Kernel.nbe.Engine.oversized_nat
derive_terms_frame Kernel.nbe.Engine.finish_increment_pending_loop
derive_terms_frame Kernel.nbe.Engine.finish_increment_pending

derive_terms_frame Kernel.nbe.region.Engine.truncate_to_frame
derive_terms_frame Kernel.nbe.region.Engine.exit_conv_region_loop
derive_terms_frame Kernel.nbe.region.Engine.exit_conv_region
derive_terms_frame Kernel.nbe.region.Engine.stamp_region_whnf_on_exit
derive_terms_frame Kernel.nbe.region.Engine.set_domain
derive_terms_frame Kernel.nbe.region.Engine.reinstall_plan_loop0_loop0
derive_terms_frame Kernel.nbe.region.Engine.reinstall_plan_loop0
derive_terms_frame Kernel.nbe.region.Engine.reinstall_plan_loop1
derive_terms_frame Kernel.nbe.region.Engine.reinstall_plan
derive_terms_frame Kernel.nbe.region.Engine.transfer_region_loop3
derive_terms_frame Kernel.nbe.region.Engine.transfer_region_loop4
derive_terms_frame Kernel.nbe.region.Engine.transfer_region
derive_terms_frame Kernel.nbe.region.Engine.exit_whnf_region_loop0
derive_terms_frame Kernel.nbe.region.Engine.exit_whnf_region_loop1
derive_terms_frame Kernel.nbe.region.Engine.exit_whnf_region
derive_terms_frame Kernel.nbe.region.Engine.checkpoint_region
derive_terms_frame Kernel.nbe.region.Engine.open_region
derive_terms_frame Kernel.nbe.region.Engine.maybe_open_region
derive_terms_frame Kernel.nbe.Engine.whnf_walk_inner_loop0_loop0
derive_terms_frame Kernel.nbe.Engine.conv_inner_loop0_loop0


namespace Layered.Check
private theorem guarded_keeps_terms {α β : Type}
    {f : core.ops.function.FnOnce β nbe.Engine (core.result.Result α nbe.Fail × nbe.Engine)}
    {en out : nbe.Engine} {action : β} {r : core.result.Result α nbe.Fail}
    (keep : ∀ (input output : nbe.Engine) result,
      f.call_once action input = ok (result, output) → output.t = input.t)
    (call : nbe.Engine.guarded f en action = ok (r, out)) : out.t = en.t := by
  unfold nbe.Engine.guarded at call
  simp only [lift, bind_ok] at call
  split at call
  · obtain ⟨⟨_, _⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    simpa only [KeepsTerms.keeps, true_and] using nbe.Engine.fail_depth_limit.terms_kept _ _ failed
  · obtain ⟨⟨_, _⟩, ran, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    simpa only [] using keep _ _ _ ran


private theorem under_keeps_terms {α β : Type}
    {f : core.ops.function.FnOnce β (nbe.Engine × nbe.V) (core.result.Result α nbe.Fail × nbe.Engine)}
    {en out : nbe.Engine} {action : β} {r : core.result.Result α nbe.Fail} {dom : nbe.V}
    (keep : ∀ (input output : nbe.Engine) arg result,
      f.call_once action (input, arg) = ok (result, output) → output.t = input.t)
    (call : nbe.Engine.under f en dom action = ok (r, out)) : out.t = en.t := by
  unfold nbe.Engine.under at call
  obtain ⟨⟨_, fresh⟩, made, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨r, ran⟩, evaluated, call⟩ := bind_eq_ok call
  have kept : ran.t = en.t := (keep _ _ _ _ evaluated).trans ((nbe.Engine.fresh.terms_kept _ _ _ _ made).2)
  unwind call
  all_goals first
    | (cases Result.ok_injective call; exact kept)
    | (cases Result.ok_injective call
       refine Eq.trans ?_ kept
       have failed := nbe.diagnostic.Engine.binder_failure.terms_kept _ _ _
         ‹nbe.diagnostic.Engine.binder_failure _ _ = ok _›
       simp only [KeepsTerms.keeps, true_and] at failed
       exact failed)

end Layered.Check

/- Read the flattened evaluator bodies from the same fixpoint metadata as
the induction principle, keeping each recursive call opaque. Each step unwinds
a whole component body. -/
run_cmd do
  let components ← liftTermElabM do return ← evaluatorComponents
  for component in components do
    let getter := mkIdent component
    unless (← getEnv).contains (component ++ `body) do
      elabCommand (← `(command| core_component_body $getter))
    elabCommand (← `(command| core_frame_type $getter))
    let body := mkIdent (component ++ `body)
    let eqBody := mkIdent (component ++ `eq_body)
    let frame := mkIdent (component ++ `terms_frame)
    let step := mkIdent (component ++ `terms_step)
    elabCommand (← `(command|
      theorem $step:ident {fs : Proof.Core.Functions} (frames : CoreTermFrames fs) :
          $frame (Proof.Core.body fs) := by
        unfold $frame
        intros
        name_last call
        rw [$eqBody:term] at call
        core_opaque dsimp only [$body:term] at call
        core_frame_close call from frames))

elab "assemble_term_frames " frames:ident : tactic => do
  assemble (← evaluatorComponents) `terms_step frames

namespace Layered.Check

private theorem evaluator_keeps_terms : CoreTermFrames Proof.Core.functions := by
  apply Proof.Core.induct CoreTermFrames CoreTermFrames.admissible
  intro fs frames
  unfold CoreTermFrames
  assemble_term_frames frames

open Lean Elab Tactic Meta in
elab "terms_from_core " call:ident : tactic => withMainContext do
  let h ← getLocalDeclFromUserName call.getId
  let some (_, lhs, rhs) := h.type.eq? | throwError "expected evaluator equation"
  let n := lhs.getAppFn.constName?.getD .anonymous
  let names ← evaluatorComponents
  let some i := names.idxOf? n | throwError "expected evaluator call"
  let proof := mkApp2 (mkAppN (frameProjection i names.size (mkConst ``evaluator_keeps_terms))
    (lhs.getAppArgs.extract 1 lhs.getAppNumArgs)) rhs.appArg! h.toExpr
  let result := mkProj ``And 1 proof
  let goal ← getMainGoal
  goal.assign result
  replaceMainGoal []

theorem engine_infer_terms_frame {input output : nbe.Engine} {checked : Bool}
    {envId : nbe.EnvId} {term : U32} {result : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.infer input checked envId term = ok (result, output)) : output.t = input.t := by
  rw [← Proof.Core.infer.eq_functions] at call
  terms_from_core call

theorem engine_whnf_terms_frame {input output : nbe.Engine} {value : nbe.V}
    {result : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.whnf input value = ok (result, output)) : output.t = input.t := by
  rw [← Proof.Core.whnf.eq_functions] at call
  terms_from_core call

end Layered.Check

