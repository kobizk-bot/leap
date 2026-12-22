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

/-! # Verdict-field preservation during inductive checking

The checker bodies used by inductive generation preserve the native verdict
table, its context key and the store generation. The evaluator induction tracks these fields in
engines, bare stores and captured state. The checker frames apply on both
kernel verdicts.
-/

namespace EngineVerdictProof

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Lean Elab Meta Command Tactic

/-- The native verdict table, its context key and the store generation. -/
abbrev verdictFields (s : nbe.Store) := (s.native, s.verdict_known, s.generation)

universe u v

class KeepsVerdicts (α : Type u) where
  keeps : nbe.Store → α → Prop

private instance (priority := low) keepsVerdictsUntracked {α : Type u} : KeepsVerdicts α := ⟨fun _ _ => True⟩
instance : KeepsVerdicts nbe.Engine := ⟨fun t e => verdictFields e.s = verdictFields t⟩
instance : KeepsVerdicts check.Checker := ⟨fun t ck => verdictFields ck.en.s = verdictFields t⟩
instance : KeepsVerdicts nbe.Store := ⟨fun t out => verdictFields out = verdictFields t⟩
instance {α : Type u} {β : Type v} [KeepsVerdicts α] [KeepsVerdicts β] : KeepsVerdicts (α × β) :=
  ⟨fun t p => KeepsVerdicts.keeps t p.1 ∧ KeepsVerdicts.keeps t p.2⟩
instance {α : Type u} {β : Type v} [KeepsVerdicts α] [KeepsVerdicts β] : KeepsVerdicts (α ⊕ β) :=
  ⟨fun t => Sum.elim (KeepsVerdicts.keeps t) (KeepsVerdicts.keeps t)⟩

instance {α : Type u} {β : Type v} [KeepsVerdicts α] [KeepsVerdicts β] : KeepsVerdicts (α → β) :=
  ⟨fun t f => ∀ x, KeepsVerdicts.keeps t x → KeepsVerdicts.keeps t (f x)⟩
instance : KeepsVerdicts nbe.Engine.conv_lambdas.closure :=
  ⟨fun t c => verdictFields c.2.2.1.s = verdictFields t⟩
instance : KeepsVerdicts nbe.Engine.conv_pis.closure :=
  ⟨fun t c => verdictFields c.2.2.1.s = verdictFields t⟩
instance : KeepsVerdicts nbe.Engine.conv_structure_eta.closure :=
  ⟨fun t c => verdictFields c.2.2.2.2.2.1.s = verdictFields t⟩

private partial def engineInput (x : Expr) (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnf ty
  if ty.isConstOf ``nbe.Engine then return some x
  else if ty.isConstOf ``check.Checker then return some (← mkAppM ``check.Checker.en #[x])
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
private partial def checkVerdictCarriers (ty : Expr) : MetaM Bool := do
  let shape ← whnf ty
  let carriesVerdicts ←
    if shape.isConstOf ``nbe.Engine || shape.isConstOf ``nbe.Store || shape.isConstOf ``check.Checker then
      pure true
    else if shape.isAppOfArity ``Prod 2 || shape.isAppOfArity ``Sum 2 then
      let left ← checkVerdictCarriers shape.appFn!.appArg!
      let right ← checkVerdictCarriers shape.appArg!
      pure (left || right)
    else if shape.isForall then
      let domain ← checkVerdictCarriers shape.bindingDomain!
      let codomain ← withLocalDeclD `x shape.bindingDomain! fun x =>
        checkVerdictCarriers (shape.bindingBody!.instantiate1 x)
      pure (domain || codomain)
    else
      pure ((shape.find? fun e => e.isConstOf ``nbe.Engine || e.isConstOf ``nbe.Store || e.isConstOf ``check.Checker).isSome)
  if carriesVerdicts then
    let inst ← synthInstance (← mkAppM ``KeepsVerdicts #[ty])
    if inst.getAppFn.isConstOf ``keepsVerdictsUntracked then
      throwError "verdict-field frame is missing a carrier in {ty}"
  return carriesVerdicts

private def frameType (fn : Expr) (parameters : Array Bool) : MetaM Expr := do
  forallTelescopeReducing (← inferType fn) fun xs result => do
    let mut foundInput := none
    for x in xs do
      if let some found ← engineInput x (← inferType x) then
        foundInput := some found
        break
    -- A helper that receives the engine fields as separate arguments rebuilds
    -- its returned engine from the explicit store.
    let explicitStore ← xs.findM? fun x => return (← whnf (← inferType x)).isConstOf ``nbe.Store
    let t ← match explicitStore with
      | some t => pure t
      | none =>
        let some en := foundInput | throwError "store input not found for {fn}"
        mkAppM ``nbe.Engine.s #[en]
    unless result.isAppOfArity ``Result 1 do
      throwError "expected evaluator result for {fn}, got {result}"
    discard <| checkVerdictCarriers result.appArg!
    withLocalDeclD `out result.appArg! fun out => do
      let eq ← mkEq (mkAppN fn xs) (← mkAppM ``Result.ok #[out])
      let keeps ← mkAppM ``KeepsVerdicts.keeps #[t, out]
      let implication ← mkArrow eq keeps
      mkForallFVars ((frameArgs xs parameters).push out) implication

elab "core_verdict_frame_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs => do
    let pred ← frameType (mkApp (mkConst getter) fs) (Array.replicate (← forallTelescope (← inferType (mkApp (mkConst getter) fs)) fun xs _ => pure xs.size) false)
    let declName := getter ++ `verdicts_frame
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
    declareFrames `CoreVerdictFrames names (fun _ f => do
      let arity ← forallTelescope (← inferType f) fun xs _ => pure xs.size
      frameType f (Array.replicate arity false)) pointAdm

elab "verdict_name_last_early " id:ident : tactic => withMainContext do
  let some last := (← getLCtx).getFVarIds.back? | throwError "empty local context"
  let g ← (← getMainGoal).rename last id.getId
  replaceMainGoal [g]

syntax "finish_atomic_core_verdict_frame " ident ident : tactic
syntax "finish_telescope_callback " ident : tactic

private def collectCallbackFrame (h : LocalDecl) (head : Name) (args : Array Expr) (out : Expr)
    (frames : Ident) : TacticM Ident := do
  let en := args[3]!
  let lhs ← mkAppM ``nbe.Engine.s #[← mkAppM ``Prod.snd #[out]]
  let rhs ← mkAppM ``nbe.Engine.s #[en]
  let statement ← Term.exprToSyntax (← mkEq (← mkAppM ``verdictFields #[lhs]) (← mkAppM ``verdictFields #[rhs]))
  let fresh := mkIdent (← mkFreshUserName `callbackFrame)
  let call := mkIdent h.userName
  let rule := mkIdent (if head == ``nbe.Engine.guarded then `EngineVerdictProof.guarded_keeps_verdicts
    else `EngineVerdictProof.under_keeps_verdicts)
  evalTactic (← `(tactic|
    have $fresh:ident : $statement := by
      refine $rule:ident ?_ $call:ident
      intros
      verdict_name_last_early callback
      core_opaque (try dsimp only at callback)
      unwind callback
      all_goals finish_atomic_core_verdict_frame callback $frames:ident))
  pure fresh

elab "expose_verdict_callback " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, rhs) := decl.type.eq? | throwError "expected callback equation"
  let lhs' ← whnfR lhs
  let goal ← (← getMainGoal).changeLocalDecl decl.fvarId (← mkEq lhs' rhs)
  replaceMainGoal [goal]

private def collectTelescopeFrame (h : LocalDecl) (args : Array Expr) (out : Expr) :
    TacticM Ident := do
  let ck := args[2]!
  let projection := fun checker => do
    let en ← mkAppM ``check.Checker.en #[checker]
    mkAppM ``verdictFields #[← mkAppM ``nbe.Engine.s #[en]]
  let lhs ← projection (← mkAppM ``Prod.snd #[out])
  let rhs ← projection ck
  let statement ← Term.exprToSyntax (← mkEq lhs rhs)
  let fresh := mkIdent (← mkFreshUserName `telescopeFrame)
  let call := mkIdent h.userName
  let rule := mkIdent `EngineVerdictProof.telescope_keeps_verdicts
  evalTactic (← `(tactic|
    have $fresh:ident : $statement := by
      refine $rule:ident ?_ $call:ident
      intro capture ck i dom body out callback
      expose_verdict_callback callback
      unwind callback
      all_goals finish_telescope_callback callback))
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
    if callbacks && fn.constName? == some ``check.Checker.telescope then
      let discovered ← collectTelescopeFrame (← h.getDecl) args rhs.appArg!
      facts := facts.push discovered
      continue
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
          let frameName := n ++ `verdicts_kept
          if env.contains frameName then
            args := frameArgs args (← frameParameters n)
            pure (some (mkConst frameName fn.constLevels!))
          else pure none
    let some frame := frame | continue
    let proof := mkApp2 (mkAppN frame args) rhs.appArg! (.fvar h)
    let type ← inferType proof
    let localName ← mkFreshUserName `verdictFrame
    let g ← (← getMainGoal).assert localName type proof
    let (_, g) ← g.intro1P
    replaceMainGoal [g]
    facts := facts.push (mkIdent localName)
  return facts

private theorem keepOutput {α : Type u} [KeepsVerdicts α] {x y : α}
    (t : nbe.Store) (h : ok x = ok y) (hx : KeepsVerdicts.keeps t x) :
    KeepsVerdicts.keeps t y := by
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
  if target.isAppOf ``KeepsVerdicts.keeps && target.appArg! == rhs.appArg! then
    let pf := mkAppN (mkConst ``keepOutput lhs.getAppFn.constLevels!)
      #[target.getArg! 0, target.getArg! 1, lhs.appArg!, rhs.appArg!, target.getArg! 2, decl.toExpr]
    let m ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appFn! lhs.appArg!)
    g.assign (mkApp pf m)
    replaceMainGoal [m.mvarId!]
  else
    evalTactic (← `(tactic| cases Result.ok_injective $call:ident))

private def finishVerdictFrames (call : Ident) (frames : Option Ident := none) (callbacks : Bool := true) (localFrames : Array (Ident × Ident) := #[]) : TacticM Unit := do
  if ← closeImpossible call then return
  let facts ← helperFrames frames callbacks localFrames
  let facts ← withMainContext do
    let mut result := #[]
    for ld in ← getLCtx do
      if ld.userName.toString.startsWith "joinedFrame" then
        result := result.push (mkIdent ld.userName)
    return result ++ facts
  exposeReturn call
  if ← closeEdges ``KeepsVerdicts.keeps facts then return
  let casesAt ← constructorFacts
  evalTactic (← `(tactic| simp only [KeepsVerdicts.keeps, true_and, and_true, Sum.elim_inl, Sum.elim_inr,
    Prod.fst, Prod.snd, $[$casesAt:ident],*] at $[$facts]* ⊢))
  unless (← getUnsolvedGoals).isEmpty do
    withMainContext do
      let mut equalities := #[]
      let mut shapes := #[]
      for f in facts do
        let ld ← getLocalDeclFromUserName f.getId
        if let some (_, lhs, _) := ld.type.eq? then
          if lhs.isAppOf ``verdictFields then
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
        | (simp only [verdictFields, Prod.mk.injEq] at $[$facts]* ⊢
           simp only [$[$facts:ident],*]
           all_goals repeat' first | apply True.intro | apply And.intro | intro)
        | solve_by_elim only [Eq.refl, Eq.trans, True.intro, And.intro, $[$facts:ident],*]))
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
        throwError "verdict frame goal {target}; call head: {head}; bound head: {argHead}; frame facts: {detail}"

elab_rules : tactic
  | `(tactic| finish_telescope_callback $call:ident) =>
    finishVerdictFrames call none false
  | `(tactic| finish_atomic_core_verdict_frame $call:ident $frames:ident) =>
    finishVerdictFrames call (some frames) false

elab "verdict_expose_tuple_aliases" : tactic => withMainContext do
  let locals := (← getLCtx).getFVarIds
  for fvar in locals do
    let decl ← fvar.getDecl
    if let some n := decl.type.getAppFn.constName? then
      if n.toString.endsWith ".closure" || n.toString.contains ".closure_" then
        let type ← whnf decl.type
        if type.isAppOf ``Prod then
          let g ← (← getMainGoal).changeLocalDecl fvar type
          replaceMainGoal [g]

private theorem kept_bind {α β : Type u} [KeepsVerdicts α] [KeepsVerdicts β]
    {t : nbe.Store} {a : Result α} {k : α → Result β} {out : β}
    (call : Aeneas.Std.bind a k = ok out)
    (bound : ∀ v, a = ok v → KeepsVerdicts.keeps t v)
    (then_ : ∀ v, KeepsVerdicts.keeps t v → k v = ok out → KeepsVerdicts.keeps t out) :
    KeepsVerdicts.keeps t out := by
  obtain ⟨v, h, h'⟩ := bindEqOk call
  exact then_ v (bound v h) h'

def runCoreVerdictFrame (call : Ident) (frames : Option Ident) (fuel : Nat)
    (localFrames : Array (Ident × Ident) := #[]) : TacticM Unit :=
  walk call (do evalTactic (← `(tactic| refine kept_bind $call:ident ?_ ?_)))
    (finishVerdictFrames call frames true localFrames) fuel

elab "walk_verdict_frame " call:ident : tactic => runCoreVerdictFrame call none 500
elab "walk_verdict_loop " call:ident loop:ident ih:ident : tactic =>
  runCoreVerdictFrame call none 500 #[(loop, ih)]

elab "joined_verdict_frame " call:ident " from " frames:ident : tactic =>
  runCoreVerdictFrame call (some frames) 500

macro "core_verdict_frame_close " call:ident " from " frames:ident : tactic =>
  `(tactic| (core_opaque (verdict_expose_tuple_aliases; joined_verdict_frame $call:ident from $frames:ident)))

elab "verdict_name_last " id:ident : tactic => withMainContext do
  let some last := (← getLCtx).getFVarIds.back? | throwError "empty local context"
  let g ← (← getMainGoal).rename last id.getId
  replaceMainGoal [g]

elab "helper_verdict_frame_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  let levels := (← getConstInfo getter).levelParams
  let pred ← frameType (mkConst getter (levels.map mkLevelParam)) (← frameParameters getter)
  addDecl (.defnDecl {
    «name» := getter ++ `VerdictsFrame
    levelParams := levels
    type := mkSort .zero
    value := pred
    hints := .regular 0
    safety := .safe })

elab "intro_fixed_verdict_frame " n:ident : tactic => withMainContext do
  let declName ← realizeGlobalConstNoOverloadWithInfo n
  let n := (← frameParameters declName).count true
  let (_, g) ← (← getMainGoal).introN n
  replaceMainGoal [g]

open Layered.Check

/-- Prove the verdict-field frame of a non-mutual helper. A recursive
helper uses its generated partial fixpoint induction. Each frame unwinds one
extracted body. -/
elab "derive_verdicts_frame " fn:ident : command => do
  let declName ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let frameType := mkIdent (declName ++ `VerdictsFrame)
  let theoremName := mkIdent (declName ++ `verdicts_kept)
  let recursive ← liftTermElabM do
    let env ← getEnv
    Leap.Refinement.Fixpoint.singletonFixpoint env declName
  elabCommand (← `(command| helper_verdict_frame_type $fn))
  if recursive then
    elabCommand (← `(command|
      theorem $(mkIdent (`_root_ ++ theoremName.getId)):ident : $frameType := by
        unfold $frameType
        intro_fixed_verdict_frame $fn
        partial_induct $fn
        intro loop ih
        intros
        verdict_name_last call
        walk_verdict_loop call loop ih))
  else
    elabCommand (← `(command|
      theorem $(mkIdent (`_root_ ++ theoremName.getId)):ident : $frameType := by
        unfold $frameType
        intros
        verdict_name_last call
        unfold $fn at call
        walk_verdict_frame call))

derive_verdicts_frame Kernel.nbe.Store.record_congruence
derive_verdicts_frame Kernel.nbe.reduction.Engine.scoped_whnf_loop
derive_verdicts_frame Kernel.nbe.reduction.ReductionCheckpoint.restore
derive_verdicts_frame Kernel.nbe.region.Engine.insert_nat_id
derive_verdicts_frame Kernel.nbe.region.Engine.insert_head
derive_verdicts_frame Kernel.nbe.region.Engine.set_whnf
derive_verdicts_frame Kernel.nbe.region.Engine.set_red
derive_verdicts_frame Kernel.nbe.region.Engine.insert_literal
derive_verdicts_frame Kernel.nbe.region.Engine.insert_subst_id
derive_verdicts_frame Kernel.nbe.region.Engine.insert_var
derive_verdicts_frame Kernel.nbe.region.Engine.insert_sort
derive_verdicts_frame Kernel.nbe.region.Engine.insert_eval_region
derive_verdicts_frame Kernel.nbe.region.Engine.insert_closure
derive_verdicts_frame Kernel.nbe.region.Engine.insert_unfolded
derive_verdicts_frame Kernel.nbe.region.Engine.record_congruence_region
derive_verdicts_frame Kernel.nbe.region.Engine.insert_conv_verdict
derive_verdicts_frame Kernel.nbe.region.Engine.insert_prop
derive_verdicts_frame Kernel.nbe.region.Engine.insert_checked
derive_verdicts_frame Kernel.nbe.region.Engine.insert_type
derive_verdicts_frame Kernel.nbe.region.Engine.insert_infer
derive_verdicts_frame Kernel.nbe.Engine.whnf_walk_loop0
derive_verdicts_frame Kernel.nbe.region.Engine.record_expensive_whnf
derive_verdicts_frame Kernel.nbe.Engine.whnf_walk_loop1
derive_verdicts_frame Kernel.nbe.Engine.nat_from_whnf_loop1
derive_verdicts_frame Kernel.nbe.Engine.fail
derive_verdicts_frame Kernel.nbe.Engine.heartbeat
derive_verdicts_frame Kernel.nbe.Engine.charge_probe
derive_verdicts_frame Kernel.nbe.Engine.fail_depth_limit
derive_verdicts_frame Kernel.nbe.Engine.level_eq
derive_verdicts_frame Kernel.nbe.Engine.fail_str
derive_verdicts_frame Kernel.nbe.Engine.push
derive_verdicts_frame Kernel.nbe.Engine.nat
derive_verdicts_frame Kernel.nbe.Engine.neutral_apply_head_inner
derive_verdicts_frame Kernel.nbe.Engine.neutral_apply_head_scratch
derive_verdicts_frame Kernel.nbe.Engine.neutral_apply_head
derive_verdicts_frame Kernel.nbe.Engine.neutral_apply_slice_inner
derive_verdicts_frame Kernel.nbe.Engine.neutral_apply_slice_scratch
derive_verdicts_frame Kernel.nbe.Engine.neutral_apply_slice
derive_verdicts_frame Kernel.nbe.Engine.apply_stuck
derive_verdicts_frame Kernel.nbe.Engine.apply_many_loop0_loop0
derive_verdicts_frame Kernel.nbe.diagnostic.Engine.diagnostic'
derive_verdicts_frame Kernel.nbe.Engine.fail_lookup
derive_verdicts_frame Kernel.nbe.Engine.lookup
derive_verdicts_frame Kernel.nbe.Engine.intern_frame_one_inner
derive_verdicts_frame Kernel.nbe.Engine.intern_frame_one_scratch
derive_verdicts_frame Kernel.nbe.Engine.intern_frame_one
derive_verdicts_frame Kernel.nbe.Engine.intern_frame_inner
derive_verdicts_frame Kernel.nbe.Engine.intern_frame_scratch
derive_verdicts_frame Kernel.nbe.Engine.intern_frame
derive_verdicts_frame Kernel.nbe.Engine.prune_pushed
derive_verdicts_frame Kernel.nbe.Engine.extend_inner_loop
derive_verdicts_frame Kernel.nbe.Engine.extend_inner
derive_verdicts_frame Kernel.nbe.Engine.extend_scratch
derive_verdicts_frame Kernel.nbe.Engine.extend
derive_verdicts_frame Kernel.nbe.Engine.eval_under_args_mut_loop
derive_verdicts_frame Kernel.nbe.Engine.prune
derive_verdicts_frame Kernel.nbe.Engine.masked_key
derive_verdicts_frame Kernel.nbe.Engine.exact_vars_loop0
derive_verdicts_frame Kernel.nbe.Engine.exact_vars
derive_verdicts_frame Kernel.nbe.Engine.complete_env_loop0
derive_verdicts_frame Kernel.nbe.Engine.complete_env_loop1
derive_verdicts_frame Kernel.nbe.Engine.complete_env
derive_verdicts_frame Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_verdicts_frame Kernel.nbe.Engine.sparse_key_loop1
derive_verdicts_frame Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_verdicts_frame Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_verdicts_frame Kernel.nbe.Engine.sparse_frame
derive_verdicts_frame Kernel.nbe.Engine.prune_sparse_loop0
derive_verdicts_frame Kernel.nbe.Engine.prune_sparse
derive_verdicts_frame Kernel.nbe.Engine.sparse_key
derive_verdicts_frame Kernel.nbe.Engine.fast_key_env_slow
derive_verdicts_frame Kernel.nbe.Engine.fast_key_env_inline
derive_verdicts_frame Kernel.nbe.Engine.neutral_proj
derive_verdicts_frame Kernel.nbe.Engine.unknown_decl
derive_verdicts_frame Kernel.nbe.Engine.decl
derive_verdicts_frame Kernel.nbe.Engine.never_zero
derive_verdicts_frame Kernel.nbe.Engine.projection_error
derive_verdicts_frame Kernel.nbe.Engine.import_level
derive_verdicts_frame Kernel.nbe.Engine.subst_level
derive_verdicts_frame Kernel.nbe.Engine.sort
derive_verdicts_frame Kernel.nbe.Engine.const_levels_loop
derive_verdicts_frame Kernel.nbe.Engine.list
derive_verdicts_frame Kernel.nbe.Engine.const_levels
derive_verdicts_frame Kernel.nbe.Engine.subst_list_loop
derive_verdicts_frame Kernel.nbe.Engine.subst_list
derive_verdicts_frame Kernel.nbe.Engine.check_constant
derive_verdicts_frame Kernel.nbe.Engine.impl.known
derive_verdicts_frame Kernel.nbe.Engine.constant
derive_verdicts_frame Kernel.nbe.Engine.named
derive_verdicts_frame Kernel.nbe.Engine.impl.string_expansion_supported
derive_verdicts_frame Kernel.nbe.Engine.string_type
derive_verdicts_frame Kernel.nbe.Engine.fresh
derive_verdicts_frame Kernel.nbe.diagnostic.Engine.binder_failure
derive_verdicts_frame Kernel.nbe.Engine.closed_loop_loop
derive_verdicts_frame Kernel.nbe.Engine.closed_loop
derive_verdicts_frame Kernel.nbe.Engine.closed
derive_verdicts_frame Kernel.nbe.diagnostic.Engine.source_binder
derive_verdicts_frame Kernel.nbe.diagnostic.Engine.replace_invalid_proj
derive_verdicts_frame Kernel.nbe.Engine.take_error_if_msg
derive_verdicts_frame Kernel.nbe.Engine.infer_compound_loop1_loop0
derive_verdicts_frame Kernel.nbe.Engine.binds_unused
derive_verdicts_frame Kernel.nbe.Engine.literal
derive_verdicts_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_verdicts_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_verdicts_frame Kernel.nbe.Engine.conv_loop
derive_verdicts_frame Kernel.nbe.Engine.same_closure
derive_verdicts_frame Kernel.nbe.Engine.nat_predecessor
derive_verdicts_frame Kernel.nbe.Engine.levels_eq_loop
derive_verdicts_frame Kernel.nbe.Engine.levels_eq
derive_verdicts_frame Kernel.nbe.Engine.same_head
derive_verdicts_frame Kernel.nbe.Engine.check_proj_opaque
derive_verdicts_frame Kernel.nbe.Engine.same_opaque_atom_loop
derive_verdicts_frame Kernel.nbe.Engine.same_opaque_atom
derive_verdicts_frame Kernel.nbe.Engine.neutral_apply
derive_verdicts_frame Kernel.nbe.Engine.nat_constructor
derive_verdicts_frame Kernel.nbe.Engine.value_type_expected
derive_verdicts_frame Kernel.nbe.Engine.subst_root
derive_verdicts_frame Kernel.nbe.Engine.string_parts
derive_verdicts_frame Kernel.nbe.Engine.absent_arguments
derive_verdicts_frame Kernel.nbe.Engine.absent_pair_loop
derive_verdicts_frame Kernel.nbe.Engine.absent_pair
derive_verdicts_frame Kernel.nbe.Engine.congruent_chain_loop0_loop0
derive_verdicts_frame Kernel.nbe.Engine.congruent_chain_loop0
derive_verdicts_frame Kernel.nbe.Engine.congruent_chain
derive_verdicts_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_verdicts_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_verdicts_frame Kernel.nbe.Engine.pi_uses_binder
derive_verdicts_frame Kernel.nbe.Engine.eval_const_head
derive_verdicts_frame Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_verdicts_frame Kernel.nbe.Engine.major_function_expected
derive_verdicts_frame Kernel.nbe.Engine.native_count
derive_verdicts_frame Kernel.nbe.Engine.oversized_nat
derive_verdicts_frame Kernel.nbe.Engine.finish_increment_pending_loop
derive_verdicts_frame Kernel.nbe.Engine.finish_increment_pending
derive_verdicts_frame Kernel.nbe.region.Engine.truncate_to_frame
derive_verdicts_frame Kernel.nbe.region.Engine.exit_conv_region_loop
derive_verdicts_frame Kernel.nbe.region.Engine.exit_conv_region
derive_verdicts_frame Kernel.nbe.region.Engine.stamp_region_whnf_on_exit
derive_verdicts_frame Kernel.nbe.region.Engine.set_domain
derive_verdicts_frame Kernel.nbe.region.Engine.reinstall_plan_loop0_loop0
derive_verdicts_frame Kernel.nbe.region.Engine.reinstall_plan_loop0
derive_verdicts_frame Kernel.nbe.region.Engine.reinstall_plan_loop1
derive_verdicts_frame Kernel.nbe.region.Engine.reinstall_plan
derive_verdicts_frame Kernel.nbe.region.Engine.transfer_region_loop2
derive_verdicts_frame Kernel.nbe.region.Engine.transfer_region_loop3
derive_verdicts_frame Kernel.nbe.region.Engine.transfer_region_loop4
derive_verdicts_frame Kernel.nbe.region.Engine.transfer_region
derive_verdicts_frame Kernel.nbe.region.Engine.exit_whnf_region_loop0
derive_verdicts_frame Kernel.nbe.region.Engine.exit_whnf_region_loop1
derive_verdicts_frame Kernel.nbe.region.Engine.exit_whnf_region
derive_verdicts_frame Kernel.nbe.region.Engine.checkpoint_region
derive_verdicts_frame Kernel.nbe.region.Engine.open_region
derive_verdicts_frame Kernel.nbe.region.Engine.maybe_open_region
derive_verdicts_frame Kernel.nbe.Engine.whnf_walk_inner_loop0_loop0
derive_verdicts_frame Kernel.nbe.Engine.conv_inner_loop0_loop0

private theorem guarded_keeps_verdicts {α β : Type}
    {f : core.ops.function.FnOnce β nbe.Engine (core.result.Result α nbe.Fail × nbe.Engine)}
    {en out : nbe.Engine} {action : β} {r : core.result.Result α nbe.Fail}
    (keep : ∀ (input output : nbe.Engine) result,
      f.call_once action input = ok (result, output) → verdictFields output.s = verdictFields input.s)
    (call : nbe.Engine.guarded f en action = ok (r, out)) : verdictFields out.s = verdictFields en.s := by
  unfold nbe.Engine.guarded at call
  simp only [lift, bind_ok] at call
  split at call
  · obtain ⟨⟨_, _⟩, failed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    simpa only [KeepsVerdicts.keeps, true_and] using nbe.Engine.fail_depth_limit.verdicts_kept _ _ failed
  · obtain ⟨⟨_, _⟩, ran, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    simpa only [] using keep _ _ _ ran

private theorem under_keeps_verdicts {α β : Type}
    {f : core.ops.function.FnOnce β (nbe.Engine × nbe.V) (core.result.Result α nbe.Fail × nbe.Engine)}
    {en out : nbe.Engine} {action : β} {r : core.result.Result α nbe.Fail} {dom : nbe.V}
    (keep : ∀ (input output : nbe.Engine) arg result,
      f.call_once action (input, arg) = ok (result, output) → verdictFields output.s = verdictFields input.s)
    (call : nbe.Engine.under f en dom action = ok (r, out)) : verdictFields out.s = verdictFields en.s := by
  unfold nbe.Engine.under at call
  obtain ⟨⟨_, fresh⟩, made, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨r, ran⟩, evaluated, call⟩ := bind_eq_ok call
  have kept : verdictFields ran.s = verdictFields en.s := (keep _ _ _ _ evaluated).trans ((nbe.Engine.fresh.verdicts_kept _ _ _ _ made).2)
  unwind call
  all_goals first
    | (cases Result.ok_injective call; exact kept)
    | (cases Result.ok_injective call
       refine Eq.trans ?_ kept
       have failed := nbe.diagnostic.Engine.binder_failure.verdicts_kept _ _ _
         ‹nbe.diagnostic.Engine.binder_failure _ _ = ok _›
       simp only [KeepsVerdicts.keeps, true_and] at failed
       exact failed)

/- Read the flattened evaluator bodies from the same fixpoint metadata as
the induction principle, keeping each recursive call opaque. Each step unwinds
a whole component body. -/
run_cmd do
  let components ← liftTermElabM do return ← evaluatorComponents
  for component in components do
    let getter := mkIdent component
    unless (← getEnv).contains (component ++ `body) do
      elabCommand (← `(command| core_component_body $getter))
    elabCommand (← `(command| core_verdict_frame_type $getter))
    let body := mkIdent (component ++ `body)
    let eqBody := mkIdent (component ++ `eq_body)
    let frame := mkIdent (component ++ `verdicts_frame)
    let step := mkIdent (component ++ `verdicts_step)
    elabCommand (← `(command|
      theorem $(mkIdent (`_root_ ++ step.getId)):ident {fs : Proof.Core.Functions} (frames : CoreVerdictFrames fs) :
          $frame (Proof.Core.body fs) := by
        unfold $frame
        intros
        verdict_name_last call
        rw [$eqBody:term] at call
        core_opaque dsimp only [$body:term] at call
        core_verdict_frame_close call from frames))

elab "assemble_verdict_frames " frames:ident : tactic => do
  assemble (← evaluatorComponents) `verdicts_step frames

-- The induction hypothesis and conclusion are both the full component tuple.
private theorem evaluator_keeps_verdicts : CoreVerdictFrames Proof.Core.functions := by
  apply Proof.Core.induct CoreVerdictFrames CoreVerdictFrames.admissible
  intro fs frames
  assemble_verdict_frames frames

elab "verdict_projection " getter:ident : tactic => withMainContext do
  let names ← evaluatorComponents
  let some i := names.idxOf? getter.getId | throwError "expected evaluator component"
  closeMainGoal `verdict_projection (frameProjection i names.size (mkConst ``evaluator_keeps_verdicts))

elab "derive_evaluator_verdict_frame " fn:ident : command => do
  let source := fn.getId
  let getter := mkIdent (`Proof.Core ++ source.replacePrefix `Kernel.nbe.Engine .anonymous)
  let eq := mkIdent (getter.getId ++ `eq_functions)
  let frame := mkIdent (source ++ `CoreVerdictFrame)
  let thm := mkIdent (`_root_ ++ source ++ `verdicts_kept)
  liftTermElabM do
    let pred ← frameType (mkConst source) (Array.replicate
      (← forallTelescope (← inferType (mkConst source)) fun xs _ => pure xs.size) false)
    addDecl (.defnDecl {
      «name» := frame.getId
      levelParams := []
      type := mkSort .zero
      value := pred
      hints := .regular 0
      safety := .safe })
  elabCommand (← `(command|
    theorem $thm:ident : $frame := by
      unfold $frame
      rw [← $eq]
      verdict_projection $getter))

elab "walk_mutual_verdicts " h:ident fs:ident* : tactic => do
  let rec pairs : List Ident → TacticM (Array (Ident × Ident))
    | [] => pure #[]
    | fn :: ih :: rest => return #[(fn, ih)] ++ (← pairs rest)
    | _ => throwError "expected a function and its frame"
  runCoreVerdictFrame h none 500 (← pairs fs.toList)

derive_evaluator_verdict_frame Kernel.nbe.Engine.eval
derive_evaluator_verdict_frame Kernel.nbe.Engine.infer
derive_evaluator_verdict_frame Kernel.nbe.Engine.whnf
derive_evaluator_verdict_frame Kernel.nbe.Engine.conv
derive_evaluator_verdict_frame Kernel.nbe.Engine.conv_types
derive_evaluator_verdict_frame Kernel.nbe.Engine.sort_level
derive_evaluator_verdict_frame Kernel.nbe.Engine.apply
derive_evaluator_verdict_frame Kernel.nbe.Engine.apply_spine
derive_evaluator_verdict_frame Kernel.nbe.Engine.instantiate
derive_evaluator_verdict_frame Kernel.nbe.Engine.source_sort_level
derive_evaluator_verdict_frame Kernel.nbe.Engine.ty_value
derive_evaluator_verdict_frame Kernel.nbe.Engine.lam_domain
derive_evaluator_verdict_frame Kernel.nbe.Engine.is_prop_type
derive_evaluator_verdict_frame Kernel.nbe.Engine.type_level
derive_evaluator_verdict_frame Kernel.nbe.Engine.value_type
derive_evaluator_verdict_frame Kernel.nbe.Engine.checked_type
derive_evaluator_verdict_frame Kernel.nbe.Engine.local
derive_verdicts_frame Kernel.nbe.Engine.export_level
derive_verdicts_frame Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0

private abbrev QuoteVerdictOut := core.result.Result U32 nbe.Fail × nbe.Engine
private abbrev QuoteVerdictLoopOut := (nbe.Engine × U32) ⊕ QuoteVerdictOut

theorem _root_.Kernel.nbe.Engine.quote.verdicts_kept :
    ∀ en v out, nbe.Engine.quote en v = .ok out →
      KeepsVerdicts.keeps en.s out := by
  let Q := fun (f : nbe.Engine → nbe.V → Result QuoteVerdictOut) =>
    ∀ en v out, f en v = .ok out → KeepsVerdicts.keeps en.s out
  let C := fun (f : nbe.Engine.quote.closure → nbe.Engine → Result QuoteVerdictOut) =>
    ∀ v en out, f v en = .ok out → KeepsVerdicts.keeps en.s out
  let B := fun (f : nbe.Engine → nbe.V → nbe.V → Result QuoteVerdictOut) =>
    ∀ en v x out, f en v x = .ok out → KeepsVerdicts.keeps en.s out
  let L := fun (f : core.ops.range.Range Usize → nbe.Engine → U32 → U32 → Result QuoteVerdictLoopOut) =>
    ∀ iter en e start out, f iter en e start = .ok out → KeepsVerdicts.keeps en.s out
  refine nbe.Engine.quote.fixpoint_induct Q C B L
    (by unfold Q; admissible_call_eq_ok) (by unfold C; admissible_call_eq_ok)
    (by unfold B; admissible_call_eq_ok) (by unfold L; admissible_call_eq_ok) ?_ ?_ ?_ ?_
  · intro call ih en v out h
    obtain ⟨r, output⟩ := out
    refine ⟨trivial, guarded_keeps_verdicts (fun input output result run => ?_) h⟩
    exact (ih v input (result, output) run).2
  · intro quote body loop ihQuote ihBody ihLoop v en out h
    walk_mutual_verdicts h quote ihQuote body ihBody loop ihLoop
  · intro quote ih en v x out h
    walk_mutual_verdicts h quote ih
  · intro quote loop ihQuote ihLoop iter en e start out h
    walk_mutual_verdicts h quote ihQuote loop ihLoop

derive_verdicts_frame Kernel.nbe.Engine.take_failure
derive_verdicts_frame Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0
derive_verdicts_frame Kernel.nbe.diagnostic.diagnostic_expr_loop0
derive_verdicts_frame Kernel.nbe.diagnostic.diagnostic_expr
derive_verdicts_frame Kernel.nbe.diagnostic.diagnostic_term
derive_verdicts_frame Kernel.nbe.diagnostic.build_diagnostic
derive_verdicts_frame Kernel.nbe.diagnostic.Engine.restore_diagnostic_state
derive_verdicts_frame Kernel.nbe.diagnostic.exception_loop0_loop0
derive_verdicts_frame Kernel.nbe.diagnostic.exception_loop0
derive_verdicts_frame Kernel.nbe.diagnostic.exception

derive_verdicts_frame Kernel.nbe.diagnostic.verdict
derive_verdicts_frame Kernel.nbe.Engine.level_of_sort
derive_verdicts_frame Kernel.nbe.Engine.infer_term
derive_verdicts_frame Kernel.nbe.Engine.type_expected
derive_verdicts_frame Kernel.nbe.Engine.push_local
helper_verdict_frame_type Kernel.nbe.Engine.conv_entry_loop
derive_evaluator_verdict_frame Kernel.nbe.Engine.step
derive_evaluator_verdict_frame Kernel.nbe.Engine.static_proof
derive_evaluator_verdict_frame Kernel.nbe.Engine.infer_for_conv

theorem _root_.Kernel.nbe.Engine.conv_entry_loop.verdicts_kept :
    Kernel.nbe.Engine.conv_entry_loop.VerdictsFrame := by
  unfold Kernel.nbe.Engine.conv_entry_loop.VerdictsFrame
  partial_induct Kernel.nbe.Engine.conv_entry_loop
  intro loop ih self x y e ctx out call
  obtain ⟨b, -, call⟩ := bind_eq_ok call
  cases b with
  | true => cases Result.ok_injective call; exact ⟨trivial, rfl⟩
  | false =>
    obtain ⟨⟨rSc, e1⟩, hsc, call⟩ := bind_eq_ok call
    have he1 := (Kernel.nbe.Engine.same_closure.verdicts_kept self x y (rSc, e1) hsc).2
    cases rSc with
    | Err f => cases Result.ok_injective call; exact ⟨trivial, he1⟩
    | Ok bSc =>
      cases bSc with
      | true => cases Result.ok_injective call; exact ⟨trivial, he1⟩
      | false =>
        obtain ⟨_, -, call⟩ := bind_eq_ok call
        obtain ⟨_, -, call⟩ := bind_eq_ok call
        obtain ⟨b1, -, call⟩ := bind_eq_ok call
        obtain ⟨s, hs, call⟩ := bind_eq_ok call
        have hsV :
            (∀ e2, s = .inl e2 → verdictFields e2.s = verdictFields self.s) ∧
            (∀ e2 x2 y2 e' c', s = .inr (.inl (e2, x2, y2, e', c')) → verdictFields e2.s = verdictFields self.s) ∧
            (∀ r' e2, s = .inr (.inr (r', e2)) → verdictFields e2.s = verdictFields self.s) := by
          clear call
          cases b1 with
          | false =>
            cases Result.ok_injective hs
            refine ⟨?_, ?_, ?_⟩
            · intro _ hc; cases hc; exact he1
            · intro _ _ _ _ _ hc; cases hc
            · intro _ _ hc; cases hc
          | true =>
            obtain ⟨_, -, hs⟩ := bind_eq_ok hs
            obtain ⟨b2, -, hs⟩ := bind_eq_ok hs
            cases b2 with
            | false =>
              cases Result.ok_injective hs
              refine ⟨?_, ?_, ?_⟩
              · intro _ hc; cases hc; exact he1
              · intro _ _ _ _ _ hc; cases hc
              · intro _ _ hc; cases hc
            | true =>
              obtain ⟨⟨r1, e2⟩, hst, hs⟩ := bind_eq_ok hs
              have he2 := (Kernel.nbe.Engine.step.verdicts_kept e1 x false (r1, e2) hst).2.trans he1
              cases r1 with
              | Err f =>
                cases Result.ok_injective hs
                refine ⟨?_, ?_, ?_⟩
                · intro _ hc; cases hc
                · intro _ _ _ _ _ hc; cases hc
                · intro _ _ hc; cases hc; exact he2
              | Ok opt =>
                cases opt with
                | none =>
                  cases Result.ok_injective hs
                  refine ⟨?_, ?_, ?_⟩
                  · intro _ hc; cases hc; exact he2
                  · intro _ _ _ _ _ hc; cases hc
                  · intro _ _ hc; cases hc
                | some x2 =>
                  cases Result.ok_injective hs
                  refine ⟨?_, ?_, ?_⟩
                  · intro _ hc; cases hc
                  · intro _ _ _ _ _ hc; cases hc; exact he2
                  · intro _ _ hc; cases hc
        cases s with
        | inr s1 =>
          cases s1 with
          | inr p =>
            rcases p with ⟨r', e2⟩
            cases Result.ok_injective call
            exact ⟨trivial, hsV.2.2 r' e2 rfl⟩
          | inl t =>
            rcases t with ⟨e2, x2, y2, e', c'⟩
            exact ⟨trivial, (ih e2 x2 y2 e' c' out call).2.trans (hsV.2.1 e2 x2 y2 e' c' rfl)⟩
        | inl e2 =>
          have he2 := hsV.1 e2 rfl
          obtain ⟨_, -, call⟩ := bind_eq_ok call
          obtain ⟨_, -, call⟩ := bind_eq_ok call
          obtain ⟨b2, -, call⟩ := bind_eq_ok call
          obtain ⟨s1, hs1, call⟩ := bind_eq_ok call
          have hs1V :
              (∀ e3, s1 = .inl e3 → verdictFields e3.s = verdictFields self.s) ∧
              (∀ e3 x3 y3 e' c', s1 = .inr (.inl (e3, x3, y3, e', c')) → verdictFields e3.s = verdictFields self.s) ∧
              (∀ r' e3, s1 = .inr (.inr (r', e3)) → verdictFields e3.s = verdictFields self.s) := by
            clear call
            cases b2 with
            | false =>
              cases Result.ok_injective hs1
              refine ⟨?_, ?_, ?_⟩
              · intro _ hc; cases hc; exact he2
              · intro _ _ _ _ _ hc; cases hc
              · intro _ _ hc; cases hc
            | true =>
              obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
              obtain ⟨b3, -, hs1⟩ := bind_eq_ok hs1
              cases b3 with
              | false =>
                cases Result.ok_injective hs1
                refine ⟨?_, ?_, ?_⟩
                · intro _ hc; cases hc; exact he2
                · intro _ _ _ _ _ hc; cases hc
                · intro _ _ hc; cases hc
              | true =>
                obtain ⟨⟨r1, e3⟩, hst, hs1⟩ := bind_eq_ok hs1
                have he3 := (Kernel.nbe.Engine.step.verdicts_kept e2 y false (r1, e3) hst).2.trans he2
                cases r1 with
                | Err f =>
                  cases Result.ok_injective hs1
                  refine ⟨?_, ?_, ?_⟩
                  · intro _ hc; cases hc
                  · intro _ _ _ _ _ hc; cases hc
                  · intro _ _ hc; cases hc; exact he3
                | Ok opt =>
                  cases opt with
                  | none =>
                    cases Result.ok_injective hs1
                    refine ⟨?_, ?_, ?_⟩
                    · intro _ hc; cases hc; exact he3
                    · intro _ _ _ _ _ hc; cases hc
                    · intro _ _ hc; cases hc
                  | some y3 =>
                    cases Result.ok_injective hs1
                    refine ⟨?_, ?_, ?_⟩
                    · intro _ hc; cases hc
                    · intro _ _ _ _ _ hc; cases hc; exact he3
                    · intro _ _ hc; cases hc
          cases s1 with
          | inr s2 =>
            cases s2 with
            | inr p =>
              rcases p with ⟨r', e3⟩
              cases Result.ok_injective call
              exact ⟨trivial, hs1V.2.2 r' e3 rfl⟩
            | inl t =>
              rcases t with ⟨e3, x3, y3, e', c'⟩
              exact ⟨trivial, (ih e3 x3 y3 e' c' out call).2.trans (hs1V.2.1 e3 x3 y3 e' c' rfl)⟩
          | inl e3 =>
            have he3 := hs1V.1 e3 rfl
            obtain ⟨⟨b3, e4⟩, hsoa, call⟩ := bind_eq_ok call
            have he4 := (Kernel.nbe.Engine.same_opaque_atom.verdicts_kept e3 x y (b3, e4) hsoa).2.trans he3
            cases b3 with
            | true => exact ⟨trivial, (Kernel.nbe.Engine.conv.verdicts_kept e4 x y out call).2.trans he4⟩
            | false =>
              obtain ⟨⟨r1, e5⟩, hc1, call⟩ := bind_eq_ok call
              have he5 := (Kernel.nbe.Engine.check_proj_opaque.verdicts_kept e4 x (r1, e5) hc1).2.trans he4
              cases r1 with
              | Err f => cases Result.ok_injective call; exact ⟨trivial, he5⟩
              | Ok _ =>
                obtain ⟨⟨r2, e6⟩, hc2, call⟩ := bind_eq_ok call
                have he6 := (Kernel.nbe.Engine.check_proj_opaque.verdicts_kept e5 y (r2, e6) hc2).2.trans he5
                cases r2 with
                | Err f => cases Result.ok_injective call; exact ⟨trivial, he6⟩
                | Ok _ =>
                  obtain ⟨_, -, call⟩ := bind_eq_ok call
                  obtain ⟨_, -, call⟩ := bind_eq_ok call
                  obtain ⟨_, -, call⟩ := bind_eq_ok call
                  obtain ⟨_, -, call⟩ := bind_eq_ok call
                  obtain ⟨_, -, call⟩ := bind_eq_ok call
                  obtain ⟨_, -, call⟩ := bind_eq_ok call
                  obtain ⟨_, -, call⟩ := bind_eq_ok call
                  obtain ⟨cheap, -, call⟩ := bind_eq_ok call
                  cases cheap with
                  | true => exact ⟨trivial, (Kernel.nbe.Engine.conv.verdicts_kept e6 x y out call).2.trans he6⟩
                  | false =>
                    obtain ⟨_, -, call⟩ := bind_eq_ok call
                    obtain ⟨b5, -, call⟩ := bind_eq_ok call
                    cases b5 with
                    | true => exact ⟨trivial, (Kernel.nbe.Engine.conv.verdicts_kept e6 x y out call).2.trans he6⟩
                    | false =>
                      obtain ⟨⟨r3, e7⟩, hsp, call⟩ := bind_eq_ok call
                      have he7 := (Kernel.nbe.Engine.static_proof.verdicts_kept e6 x (r3, e7) hsp).2.trans he6
                      cases r3 with
                      | Err f => cases Result.ok_injective call; exact ⟨trivial, he7⟩
                      | Ok _ =>
                        obtain ⟨b6, -, call⟩ := bind_eq_ok call
                        cases b6 with
                        | false => exact ⟨trivial, (Kernel.nbe.Engine.conv.verdicts_kept e7 x y out call).2.trans he7⟩
                        | true =>
                          obtain ⟨⟨r4, e8⟩, hifc, call⟩ := bind_eq_ok call
                          have he8 := (Kernel.nbe.Engine.infer_for_conv.verdicts_kept e7 x (r4, e8) hifc).2.trans he7
                          cases r4 with
                          | Err f => cases Result.ok_injective call; exact ⟨trivial, he8⟩
                          | Ok _ => exact ⟨trivial, (Kernel.nbe.Engine.conv.verdicts_kept e8 x y out call).2.trans he8⟩
derive_verdicts_frame Kernel.nbe.Engine.conv_entry
derive_verdicts_frame Kernel.nbe.Engine.types_agree
derive_verdicts_frame Kernel.nbe.Engine.eval_term
derive_verdicts_frame Kernel.nbe.Engine.read_back
derive_verdicts_frame Kernel.nbe.Engine.weak_head
derive_verdicts_frame Kernel.nbe.Engine.is_sort_zero

private abbrev TelescopeFn (T : Type u) := core.ops.function.FnMut T
  (check.Checker × Usize × U32 × U32)
  (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker)

private abbrev TelescopeOut :=
  core.result.Result ((alloc.vec.Vec U32) × U32) (error_ast.Error error.Diagnostic) × check.Checker

private def TelescopeVerdicts {T : Type u} (f : TelescopeFn T) : Prop :=
  ∀ capture (ck : check.Checker) i dom body out,
    f.call_mut capture (ck, i, dom, body) = .ok out →
    verdictFields out.1.2.en.s = verdictFields ck.en.s

private theorem telescope_loop_keeps_verdicts {T : Type u} (f : TelescopeFn T)
    (keep : TelescopeVerdicts f) :
    ∀ (ck : check.Checker) next values body (out : TelescopeOut),
      check.Checker.telescope_loop f ck next values body = .ok out →
      KeepsVerdicts.keeps ck.en.s out := by
  partial_induct check.Checker.telescope_loop
  intro loop ih ck next values body out run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨nv, _, run⟩ := bind_eq_ok run
  cases nv <;> simp only at run
  all_goals try
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨trivial, rfl⟩
  obtain ⟨⟨domain, t⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨⟨r, checked⟩, next'⟩, checkedRun, run⟩ := bindEqOk run
  have kept : verdictFields checked.en.s = verdictFields ck.en.s := keep _ _ _ _ _ _ checkedRun
  cases r with
  | Err =>
    cases Result.ok_injective run
    exact ⟨trivial, kept⟩
  | Ok opt =>
    cases opt with
    | none =>
      obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨trivial, kept⟩
    | some v =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      exact ⟨trivial, (ih _ _ _ _ _ run).2.trans kept⟩

theorem telescope_keeps_verdicts {T : Type u} {f : TelescopeFn T}
    {ck : check.Checker} {body : U32} {next : T} {out : TelescopeOut}
    (keep : TelescopeVerdicts f) (run : check.Checker.telescope f ck body next = .ok out) :
    verdictFields out.2.en.s = verdictFields ck.en.s :=
  (telescope_loop_keeps_verdicts f keep ck next _ body out run).2

derive_verdicts_frame Kernel.check.Checker.infer_sort
derive_verdicts_frame Kernel.check.Checker.bind
derive_verdicts_frame Kernel.check.Checker.local
derive_verdicts_frame Kernel.inductive.unannotated
derive_verdicts_frame Kernel.inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.check.Checker.defeq
derive_verdicts_frame Kernel.check.Checker.certify
derive_verdicts_frame Kernel.check.Checker.reduce
derive_verdicts_frame Kernel.check.Checker.whnf
theorem _root_.Kernel.inductive.whnf_fields_loop.verdicts_kept :
    ∀ ck body (fields : alloc.vec.Vec U32) ev ctx (out : TelescopeOut),
      inductive.whnf_fields_loop ck body fields ev ctx = .ok out →
      KeepsVerdicts.keeps ck.en.s out := by
  partial_induct inductive.whnf_fields_loop
  intro loop ih ck body fields ev ctx out run
  obtain ⟨⟨r, middle⟩, walked, run⟩ := bind_eq_ok run
  have kept : verdictFields middle.en.s = verdictFields ck.en.s := by
    refine telescope_keeps_verdicts ?_ walked
    intro capture input i dom binder out run
    expose_verdict_callback run
    obtain ⟨⟨status, next, cap⟩, step, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact (inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.verdicts_kept _ _ _ step).2.1
  cases r with
  | Err err =>
    unwind run
    cases Result.ok_injective run
    exact ⟨trivial, kept⟩
  | Ok info =>
    obtain ⟨more, rest⟩ := info
    peel run as ⟨fields', added⟩
    peel run as ⟨reduced, whnf⟩
    obtain ⟨status, endCheck⟩ := reduced
    have post := (check.Checker.whnf.verdicts_kept _ _ _ whnf).2.trans kept
    cases status with
    | Err err =>
      unwind run
      cases Result.ok_injective run
      exact ⟨trivial, post⟩
    | Ok whnfBody =>
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at run
      peel run as ⟨node, read⟩
      cases node
      all_goals unwind run
      all_goals first
        | contradiction
        | exact ⟨trivial, (ih endCheck whnfBody fields' ev ctx _ run).2.trans post⟩
        | (cases Result.ok_injective run; exact ⟨trivial, post⟩)

derive_verdicts_frame Kernel.inductive.whnf_fields

theorem _root_.Kernel.inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.verdicts_kept (capture : inductive.RecursorApp.check_rule.closure)
    (args : check.Checker × Usize × U32 × U32) (out : _) (run : inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut capture args = ok out) :
    KeepsVerdicts.keeps args.1.en.s out := by
  obtain ⟨s, n⟩ := capture
  obtain ⟨ck, i, a, b⟩ := args
  unfold inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at run
  iterate 3 obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact ⟨trivial, trivial, rfl⟩
derive_verdicts_frame Kernel.inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnOnceTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.check.Checker.infer
derive_verdicts_frame Kernel.inductive.RecursorApp.check_rule
derive_verdicts_frame Kernel.inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnOnceTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.check.Checker.pi
derive_verdicts_frame Kernel.inductive.recursor_rules_preserve_types_loop
derive_verdicts_frame Kernel.inductive.recursor_rules_preserve_types
derive_verdicts_frame Kernel.inductive.ind_app
derive_verdicts_frame Kernel.check.Checker.checked_local
derive_verdicts_frame Kernel.inductive.param_locals_loop
derive_verdicts_frame Kernel.inductive.param_locals
derive_verdicts_frame Kernel.inductive.recursive_argument_loop
derive_verdicts_frame Kernel.inductive.recursive_argument
derive_verdicts_frame Kernel.inductive.expose_head
derive_verdicts_frame Kernel.inductive.positive_loop
derive_verdicts_frame Kernel.inductive.positive
derive_verdicts_frame Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.check.Checker.telescope01check_ctorclosure_loop
derive_verdicts_frame Kernel.check.Checker.telescope01check_ctorclosure
derive_verdicts_frame Kernel.inductive.check_ctor_loop
derive_verdicts_frame Kernel.inductive.check_ctor
derive_verdicts_frame Kernel.inductive.check_ctors_loop
derive_verdicts_frame Kernel.inductive.check_ctors
derive_verdicts_frame Kernel.inductive.Recursors.rule_loop
derive_verdicts_frame Kernel.inductive.Recursors.rule
derive_verdicts_frame Kernel.inductive.Recursors.rules_loop
derive_verdicts_frame Kernel.inductive.Recursors.rules
derive_verdicts_frame Kernel.inductive.Recursors.declarations_loop
derive_verdicts_frame Kernel.inductive.Recursors.declarations
derive_verdicts_frame Kernel.inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.minor_premise.closure.Insts.CoreOpsFunctionFnOnceTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnOnceTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.inductive.ctor_fields
derive_verdicts_frame Kernel.inductive.minor_premise_loop
derive_verdicts_frame Kernel.inductive.minor_premise
derive_verdicts_frame Kernel.inductive.minor_premises_loop
derive_verdicts_frame Kernel.inductive.minor_premises
derive_verdicts_frame Kernel.inductive.index_locals_loop
derive_verdicts_frame Kernel.inductive.index_locals
derive_verdicts_frame Kernel.inductive.instantiate_pis_loop
derive_verdicts_frame Kernel.inductive.instantiate_pis
derive_verdicts_frame Kernel.inductive.motive_info
derive_verdicts_frame Kernel.inductive.motive_infos_loop
derive_verdicts_frame Kernel.inductive.motive_infos
derive_verdicts_frame Kernel.inductive.binder_locals_loop
derive_verdicts_frame Kernel.inductive.binder_locals
derive_verdicts_frame Kernel.inductive.recursor_declarations
derive_verdicts_frame Kernel.check.Checker.is_prop
derive_verdicts_frame Kernel.inductive.has_unfixed_data_field_loop
derive_verdicts_frame Kernel.inductive.has_unfixed_data_field
derive_verdicts_frame Kernel.inductive.eliminates_only_into_prop
derive_verdicts_frame Kernel.inductive.type_former_telescope_loop
derive_verdicts_frame Kernel.inductive.type_former_telescope
derive_verdicts_frame Kernel.check.Checker.ensure_sort
derive_verdicts_frame Kernel.inductive.check_type_formers_loop
derive_verdicts_frame Kernel.inductive.check_type_formers
derive_verdicts_frame Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
derive_verdicts_frame Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnOnceTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_once
derive_verdicts_frame Kernel.inductive.check_ctor_param_domains_loop
derive_verdicts_frame Kernel.inductive.check_ctor_param_domains
derive_verdicts_frame Kernel.inductive.check_formers_and_domains
end EngineVerdictProof

namespace Layered.Check

open Aeneas Aeneas.Std Result Kernel EngineVerdictProof

/-- Opening parameter locals keeps the checker store's verdict payload, key and generation. -/
theorem param_locals_verdict_fields {ck ck' : check.Checker} {ty : U32} {count : Usize}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (run : inductive.param_locals ck ty count = .ok (r, ck')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known ∧
      ck'.en.s.generation = ck.en.s.generation := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.param_locals.verdicts_kept ck ty count (r, ck') run).2
  exact ⟨congrArg Prod.fst kept, congrArg (·.2.1) kept, congrArg (·.2.2) kept⟩

theorem check_formers_and_domains_verdict_fields {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize}
    {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (run : inductive.check_formers_and_domains ck inds ctors np params = .ok (r, ck', params')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known ∧
      ck'.en.s.generation = ck.en.s.generation := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.check_formers_and_domains.verdicts_kept ck inds ctors np params (r, ck', params') run).2.1
  exact ⟨congrArg Prod.fst kept, congrArg (·.2.1) kept, congrArg (·.2.2) kept⟩

theorem check_ctors_verdict_fields {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {res : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic)}
    (run : inductive.check_ctors ck ctors inds params levels res names fields = .ok (r, ck')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known ∧
      ck'.en.s.generation = ck.en.s.generation := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.check_ctors.verdicts_kept ck ctors inds params levels res names fields (r, ck') run).2
  exact ⟨congrArg Prod.fst kept, congrArg (·.2.1) kept, congrArg (·.2.2) kept⟩

theorem eliminates_only_into_prop_verdict_fields {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {params : Slice U32} {res : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (run : inductive.eliminates_only_into_prop ck inds ctors params res = .ok (r, ck')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known ∧
      ck'.en.s.generation = ck.en.s.generation := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.eliminates_only_into_prop.verdicts_kept ck inds ctors params res (r, ck') run).2
  exact ⟨congrArg Prod.fst kept, congrArg (·.2.1) kept, congrArg (·.2.2) kept⟩

theorem recursor_declarations_verdict_fields {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {isK : Bool} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)}
    (run : inductive.recursor_declarations ck inds ctors shapes recnames recps levels isK elim = .ok (r, ck')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known ∧
      ck'.en.s.generation = ck.en.s.generation := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.recursor_declarations.verdicts_kept ck inds ctors shapes recnames recps levels isK elim (r, ck') run).2
  exact ⟨congrArg Prod.fst kept, congrArg (·.2.1) kept, congrArg (·.2.2) kept⟩

theorem recursor_rules_preserve_types_verdict_fields {ck ck' : check.Checker}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (run : inductive.recursor_rules_preserve_types ck d = .ok (r, ck')) :
    ck'.en.s.native = ck.en.s.native ∧ ck'.en.s.verdict_known = ck.en.s.verdict_known ∧
      ck'.en.s.generation = ck.en.s.generation := by
  have kept : verdictFields ck'.en.s = verdictFields ck.en.s :=
    (inductive.recursor_rules_preserve_types.verdicts_kept ck d (r, ck') run).2
  exact ⟨congrArg Prod.fst kept, congrArg (·.2.1) kept, congrArg (·.2.2) kept⟩

end Layered.Check
