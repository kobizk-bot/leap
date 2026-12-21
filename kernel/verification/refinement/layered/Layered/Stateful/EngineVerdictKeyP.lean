import Layered.Stateful.KeyDispatch
import LeapRefinement.Fixpoint
import LeapRefinement.Host.Twin.Program
import LeapRefinement.Host.PureRun

/-! # Native verdict-key preservation on Twin runs

The evaluator carries the key in every engine and store, including the captures returned by
write-back callbacks. The mutual proof follows the generated bodies on the cursor supplied by the
host. Lifted source loops use their partial-fixpoint induction. Heartbeats preserve the key on
both poll replies, including the cancellation error.
-/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Host Leap.Statement Leap.Host.PureRun
open Leap.Host.Occurrence (Body MBody)
open Lean Elab Tactic Meta Command
open Layered.Stateful.KeyDispatch

set_option autoImplicit false

noncomputable section

namespace WorkerStoreKey

class Fits (α : Type) where
  fits : nbe.Known → α → Prop

instance (priority := low) {α : Type} : Fits α := ⟨fun _ _ => True⟩
instance : Fits nbe.Engine := ⟨fun k e => e.s.verdict_known = k⟩
instance : Fits nbe.Store := ⟨fun k s => s.verdict_known = k⟩
instance {α β : Type} [Fits α] [Fits β] : Fits (α × β) :=
  ⟨fun k p => Fits.fits k p.1 ∧ Fits.fits k p.2⟩
instance {α β : Type} [Fits α] [Fits β] : Fits (α ⊕ β) :=
  ⟨fun k => Sum.elim (Fits.fits k) (Fits.fits k)⟩
instance {α β : Type} [Fits α] [Fits β] : Fits (α → β) :=
  ⟨fun k f => ∀ x, Fits.fits k x → Fits.fits k (f x)⟩

instance : Fits nbe.Engine.conv_lambdas.closure :=
  ⟨fun k c => Fits.fits k c.2.2.1⟩
instance : Fits nbe.Engine.conv_pis.closure :=
  ⟨fun k c => Fits.fits k c.2.2.1⟩

abbrev EIn := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
abbrev EOut := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
abbrev members := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members


elab "expose_key_carrier" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← g.getType
  let ct ← whnf ty.appArg!
  replaceMainGoal [← g.change (mkApp ty.appFn! ct)]

private theorem keyBind {I α β : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {k : nbe.Known}
    {fitA : Fits α} {fitB : Fits β}
    {first : MBody pureSignature I In Out α} {next : α → MBody pureSignature I In Out β}
    {q rest : Cursor pureSignature} {out : β}
    (run : (first.bind next).evalWith calls (first.bind next).entry q = .ok (out, rest))
    (head : ∀ x mid, first.evalWith calls first.entry q = .ok (x, mid) → @Fits.fits α fitA k x)
    (tail : ∀ x mid, @Fits.fits α fitA k x → (next x).evalWith calls (next x).entry mid = .ok (out, rest) →
      @Fits.fits β fitB k out) : @Fits.fits β fitB k out := by
  obtain ⟨x, mid, front, back⟩ := MBody.evalWith_bind_ok run
  exact tail x mid (head x mid front) back

private theorem localHold {I α : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {k : nbe.Known} {fitA : Fits α}
    {src : Result α} {q rest : Cursor pureSignature} {out : α}
    (run : (MBody.lift src).evalWith calls (MBody.lift src).entry q = .ok (out, rest))
    (hold : src = .ok out → @Fits.fits α fitA k out) : @Fits.fits α fitA k out :=
  hold (MBody.evalWith_lift_ok run).1

private theorem sourceBind {α β : Type} {fitA : Fits α} {fitB : Fits β}
    {k : nbe.Known} {src : Result α} {next : α → Result β} {out : β}
    (run : Aeneas.Std.bind src next = .ok out)
    (head : ∀ x, src = .ok x → @Fits.fits α fitA k x)
    (tail : ∀ x, @Fits.fits α fitA k x → next x = .ok out → @Fits.fits β fitB k out) : @Fits.fits β fitB k out := by
  obtain ⟨x, hx, ht⟩ := bind_eq_ok run
  exact tail x (head x hx) ht

private partial def collectKeyFacts (e : Expr) (type : Expr) : MetaM (List (Expr × Expr)) := do
  let type ← whnf type
  if type.isConstOf ``True then return []
  if type.isAppOfArity ``And 2 then
    let l ← collectKeyFacts (mkProj ``And 0 e) type.appFn!.appArg!
    let r ← collectKeyFacts (mkProj ``And 1 e) type.appArg!
    return l ++ r
  return [(e, type)]

/-- The input tuple can contain dozens of untracked fields. Project the
nontrivial facts once, before following any of the returning branches. -/
elab "project_key_input " held:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName held.getId
  let facts ← collectKeyFacts decl.toExpr decl.type
  let mut goal ← getMainGoal
  for (proof, type) in facts do
    let g ← goal.assert held.getId type proof
    goal := (← g.intro held.getId).2
  replaceMainGoal [← goal.clear decl.fvarId]

private partial def keyProof (facts : List (Expr × Expr)) (prop : Expr) (depth : Nat := 12) : MetaM Expr := do
  let prop ← whnf prop
  if prop.isConstOf ``True then
    return mkConst ``True.intro
  if prop.isAppOfArity ``And 2 then
    let l ← keyProof facts prop.appFn!.appArg! depth
    let r ← keyProof facts prop.appArg! depth
    return mkApp4 (mkConst ``And.intro) prop.appFn!.appArg! prop.appArg! l r
  if let some (_, lhs, rhs) := prop.eq? then
    if ← isDefEq lhs rhs then return ← mkEqRefl lhs
  for (proof, ty) in facts do
    if ← isDefEq ty prop then return proof
  if depth > 0 then
    if prop.isForall then
      return ← withLocalDecl prop.bindingName! prop.binderInfo prop.bindingDomain! fun arg => do
        let hyps ← if ← isProp prop.bindingDomain! then collectKeyFacts arg prop.bindingDomain! else pure []
        let sub ← keyProof (hyps ++ facts) (prop.bindingBody!.instantiate1 arg) (depth - 1)
        mkLambdaFVars #[arg] sub
    for (proof, ty) in facts do
      unless ty.isForall do continue
      let saved ← saveState
      try
        let (args, _, output) ← forallMetaTelescopeReducing ty
        let leaves ← collectKeyFacts (mkAppN proof args) output
        for (candidate, claim) in leaves do
          unless ← isDefEq claim prop do continue
          for arg in args do
            let arg ← instantiateMVars arg
            if arg.isMVar then
              let premise ← instantiateMVars (← inferType arg)
              unless ← isProp premise do throwError "could not infer callback argument"
              arg.mvarId!.assign (← keyProof facts premise (depth - 1))
          let result ← instantiateMVars candidate
          unless result.hasExprMVar do return result
      catch _ => pure ()
      saved.restore
  throwError "could not derive key in {prop}"


private theorem keyAfterDispatch {α : Type} [Fits α] {k : nbe.Known} {x y : α}
    (shape : x = y) (held : Fits.fits k x) : Fits.fits k y :=
  shape ▸ held

elab "keep_key_assuming" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  if (← whnf target).isConstOf ``True then
    goal.assign (mkConst ``True.intro)
    replaceMainGoal []
    return
  let mut facts := []
  for ld in ← getLCtx do
    if ld.userName.eraseMacroScopes == `held || ld.userName.eraseMacroScopes == `kept || ld.userName.eraseMacroScopes == `discharged then
      facts := (← collectKeyFacts ld.toExpr ld.type) ++ facts
  let saved ← saveState
  try
    goal.assign (← keyProof facts target)
  catch _ =>
    saved.restore
    -- A generated match may split the result of a write-back callback into a tuple.
    -- Apply the callback frame before transporting it along the match equation.
    if target.isAppOfArity ``Fits.fits 4 then
      let k := target.getArg! 2
      for ld in ← getLCtx do
        let some (_, lhs, rhs) := ld.type.eq? | continue
        unless rhs.isAppOf ``Prod.mk && lhs.isApp do continue
        let saved ← saveState
        try
          let before ← keyProof facts (← mkAppM ``Fits.fits #[k, lhs])
          let after ← mkAppM ``keyAfterDispatch #[ld.toExpr, before]
          facts := (← collectKeyFacts after (← inferType after)) ++ facts
        catch _ => saved.restore
    goal.assign (← keyProof facts target)
  replaceMainGoal []


private def getRunLhs (run : Ident) : TacticM Expr := withMainContext do
  let decl ← getLocalDeclFromUserName run.getId
  let some (_, lhs, _) := (← instantiateMVars decl.type).eq? | throwError "expected a run equation"
  return lhs.consumeMData

private theorem keyReturn {α : Type} {fit : Fits α} {k : nbe.Known} {actual out : α}
    (run : Result.ok actual = .ok out) (held : @Fits.fits α fit k actual) :
    @Fits.fits α fit k out :=
  Result.ok_injective run ▸ held

private theorem constantNdrec {α β : Sort _} {a b : α} (x : β) (h : b = a) :
    Eq.ndrec_symm (motive := fun _ => β) x h = x := by
  cases h
  rfl

private theorem constantNdrecForward {α β : Sort _} {a b : α} (x : β) (h : a = b) :
    Eq.ndrec (motive := fun _ => β) x h = x := by
  cases h
  rfl

private theorem constantEqRec {α β : Sort _} {a b : α} (x : β) (h : a = b) :
    Eq.rec (motive := fun _ _ => β) x h = x := by
  cases h
  rfl

private structure KeyBranch where
  runId : FVarId
  runType : Expr
  target : Expr
  proof : Expr

/-- Generated case splits can repeat a default arm. Reuse its proof when the run and result
have the same types and all free variables of the transported proof are in scope. -/
elab "keep_key_branches " run:ident " => " replay:tacticSeq : tactic => do
  let branches ← getGoals
  let mut checked : Array KeyBranch := #[]
  for branch in branches do
    setGoals [branch]
    reduceKeyBranch run
    let goal ← getMainGoal
    let decl ← goal.withContext (getLocalDeclFromUserName run.getId)
    let target ← goal.getType
    let lctx ← goal.getDecl
    let reuse := checked.findSome? fun proof =>
      if proof.runType == decl.type && proof.target == target then
        let transported := proof.proof.replaceFVarId proof.runId decl.toExpr
        if (collectFVars {} transported).fvarIds.all lctx.lctx.contains then
          some transported
        else none
      else none
    if let some proof := reuse then
      goal.assign proof
    else
      evalTactic (← `(tactic| ($replay:tacticSeq)))
      unless (← getGoals).isEmpty do throwError "could not close a verdict-key branch"
      let proof ← instantiateMVars (mkMVar goal)
      unless proof.hasExprMVar do
        checked := checked.push ⟨decl.fvarId, decl.type, target, proof⟩
  setGoals []

private def sourceFrameParameters (callee : Name) : MetaM (Array Bool) := do
  let fn ← mkConstWithFreshMVarLevels callee
  let inputs ← forallTelescope (← inferType fn) fun xs _ =>
    xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) callee
    | return Array.replicate inputs.size false
  unless info.declNames.size == 1 do throwError "expected a single source fixed point"
  let induct := callee ++ `fixpoint_induct
  executeReservedNameAction induct
  let info ← mkConstWithFreshMVarLevels induct
  let fixed ← forallTelescope (← inferType info) fun xs _ =>
    (xs.extract 0 (xs.size - 3)).mapM fun x => return (← x.fvarId!.getDecl).userName
  return inputs.map (fun x => fixed.contains x)

private def sourceFrameArgs (args : Array Expr) (parameters : Array Bool) : Array Expr :=
  let fixed := (args.zip parameters).filterMap fun (x, b) => if b then some x else none
  let rest := (args.zip parameters).filterMap fun (x, b) => if b then none else some x
  fixed ++ rest

private partial def sourceInputKey (x ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnf ty
  if ty.isConstOf ``nbe.Store then
    return some (← mkAppM ``nbe.Store.verdict_known #[x])
  if ty.isConstOf ``nbe.Engine then
    return some (← mkAppM ``nbe.Store.verdict_known #[← mkAppM ``nbe.Engine.s #[x]])
  if ty.isAppOfArity ``Prod 2 then
    if let some k ← sourceInputKey (← mkAppM ``Prod.fst #[x]) ty.appFn!.appArg! then
      return some k
    return ← sourceInputKey (← mkAppM ``Prod.snd #[x]) ty.appArg!
  return none

private def sourceFrameName (callee : Name) : Name :=
  `WorkerStoreKey ++ callee ++ `verdict_key_frame

elab "source_key_spec " fn:ident : term => do
  let callee ← realizeGlobalConstNoOverloadWithInfo fn
  let fn ← mkConstWithFreshMVarLevels callee
  let parameters ← sourceFrameParameters callee
  forallTelescopeReducing (← inferType fn) fun xs result => do
    let store ← xs.findM? fun x => return (← whnf (← inferType x)).isConstOf ``nbe.Store
    let input ← match store with
      | some x => mkAppM ``nbe.Store.verdict_known #[x]
      | none =>
        let some input ← xs.findSomeM? fun x => do sourceInputKey x (← inferType x)
          | throwError "no source store or engine"
        pure input
    unless result.isAppOfArity ``Result 1 do throwError "expected a source result"
    withLocalDeclD `key (mkConst ``nbe.Known) fun key =>
      withLocalDeclD `out result.appArg! fun out => do
        let run ← mkEq (mkAppN fn xs) (← mkAppM ``Result.ok #[out])
        let held ← mkEq input key
        let post ← mkAppM ``Fits.fits #[key, out]
        let body ← mkArrow run (← mkArrow held post)
        mkForallFVars (#[key] ++ sourceFrameArgs xs parameters ++ #[out]) body

private def addSourceKeyFact (proof : Expr) : TacticM Unit := withMainContext do
  let g ← (← getMainGoal).assert `discharged (← inferType proof) proof
  let (_, g) ← g.intro1P
  replaceMainGoal [g]
  evalTactic (← `(tactic| keep_key_assuming))

private def keyContinuations (goal : MVarId) (decl : LocalDecl) (run : Ident)
    (ty proof : Expr) (n : Nat) : TacticM Unit := do
  let front ← mkFreshExprSyntheticOpaqueMVar ty.bindingDomain!
  let back ← mkFreshExprSyntheticOpaqueMVar ty.bindingBody!.bindingDomain!
  goal.assign (mkApp2 proof front back)
  let mut goals := #[]
  for arg in #[front, back] do
    let (_, g) ← arg.mvarId!.introN n
    let g ← g.clear decl.fvarId
    let g ← if arg == back then do pure (← g.intro `kept).2 else pure g
    let (_, g) ← g.intro run.getId
    goals := goals.push g
  replaceMainGoal goals.toList

private def sourceKeyBind (run : Ident) (lhs : Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let decl ← getLocalDeclFromUserName run.getId
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  let alpha := lhs.getArg! (lhs.getAppNumArgs - 4)
  let fit ← synthInstance (mkApp (mkConst ``Fits) (← whnf alpha))
  let proof := mkAppN (mkConst ``sourceBind) #[alpha, target.getArg! 0, fit, target.getArg! 1,
    target.getArg! 2, lhs.appFn!.appArg!, lhs.appArg!, target.appArg!, decl.toExpr]
  keyContinuations goal decl run (← inferType proof) proof 1

private theorem keyUncurry {α β γ : Type} (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by
  cases p
  rfl

private def keyReturnGoal (run : Ident) (lhs : Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let decl ← getLocalDeclFromUserName run.getId
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  let rule := mkAppN (mkConst ``keyReturn) (target.getAppArgs.extract 0 3 ++
    #[lhs.appArg!, target.appArg!, decl.toExpr])
  let sub ← mkFreshExprSyntheticOpaqueMVar (← inferType rule).bindingDomain!
  goal.assign (mkApp rule sub)
  replaceMainGoal [sub.mvarId!]
  evalTactic (← `(tactic| keep_key_assuming))

syntax "keep_key_source" ident : tactic

elab_rules : tactic
  | `(tactic| keep_key_source $run:ident) => do
    if ← closeTrivialKey then return
    let lhs := (← getRunLhs run).headBeta.consumeMData
    let head := lhs.getAppFn.constName?.getD .anonymous
    let suffix := match head with | .str _ last => last | _ => ""
    if head == ``Result.ok then
      keyReturnGoal run lhs
    else if head == ``Aeneas.Std.uncurry then
      withMainContext do
        let decl ← getLocalDeclFromUserName run.getId
        let e ← mkAppM ``keyUncurry #[lhs.appFn!.appArg!, lhs.appArg!]
        let proof ← mkEqTrans (← mkEqSymm e) decl.toExpr
        let goal ← (← getMainGoal).assert run.getId (← inferType proof) proof
        let goal ← goal.clear decl.fvarId
        let (_, goal) ← goal.intro run.getId
        replaceMainGoal [goal]
        reduceKeyBranch run
      evalTactic (← `(tactic| keep_key_source $run))
    else if head == ``Result.fail then
      evalTactic (← `(tactic| exact (vis_not_ok $run).elim))
    else if head == ``Result.div then
      evalTactic (← `(tactic| exact (div_not_ok $run).elim))
    else if head == ``Aeneas.Std.bind || head == ``Bind.bind then
      sourceKeyBind run lhs
      let branches ← getGoals
      for branch in branches do
        setGoals [branch]
        evalTactic (← `(tactic| keep_key_source $run))
        unless (← getGoals).isEmpty do throwError "unproved source bind branch"
    else if head == ``Eq.ndrec_symm || head == ``Eq.ndrec || head == ``Eq.rec then
      evalTactic (← `(tactic| (simp only [constantNdrec, constantNdrecForward, constantEqRec] at $run:ident; keep_key_source $run)))
    else if head == ``dite || head == ``ite || suffix == "rec" || suffix == "casesOn"
        || (← withMainContext (isMatcherApp lhs)) then
      withMainContext do splitKeyRun run lhs
      evalTactic (← `(tactic| (keep_key_branches $run => keep_key_source $run)))
    else if lhs.getAppFn.isFVar then
      withMainContext do
        let decls : Array LocalDecl ← (← getLCtx).getFVarIds.mapM fun id => do return ← id.getDecl
        let some ih := decls.findRev? (fun d => d.userName.eraseMacroScopes == `sourceIH)
          | throwError "expected an induction hypothesis for the recursive source call"
        let call ← getLocalDeclFromUserName run.getId
        let some (_, _, rhs) := call.type.eq? | throwError "expected returning recursive call"
        addSourceKeyFact (mkAppN ih.toExpr (lhs.getAppArgs ++ #[rhs.appArg!, call.toExpr]))
    else if head != .anonymous && (← getEnv).contains (sourceFrameName head) then
      withMainContext do
        let key := (← getMainTarget).getArg! 2
        let params ← sourceFrameParameters head
        let call ← getLocalDeclFromUserName run.getId
        let some (_, _, rhs) := call.type.eq? | throwError "expected returning source call"
        let rule := mkConst (sourceFrameName head) lhs.getAppFn.constLevels!
        addSourceKeyFact (mkAppN rule (#[key] ++ sourceFrameArgs lhs.getAppArgs params ++
          #[rhs.appArg!, call.toExpr]))
    else if (← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) head).isSome then
      throwError "missing verdict-key frame for source fixed point {head}"
    else if head != .anonymous then
      let callee := mkIdent head
      evalTactic (← `(tactic| (unfold $callee:ident at $run:ident; (try dsimp only at $run:ident); keep_key_source $run)))
    else
      evalTactic (← `(tactic| first | keep_key_assuming | (dsimp only at $run:ident; keep_key_source $run)))


elab "derive_source_key " fn:ident : command => do
  let callee ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let params ← liftTermElabM (sourceFrameParameters callee)
  let fixed := params.count true
  let introFixed := (List.range fixed).toArray.map (fun i => mkIdent (Name.mkSimple s!"parameter{i}"))
  let introRest := (List.range (params.size - fixed)).toArray.map (fun i => mkIdent (Name.mkSimple s!"argument{i}"))
  let theoremName := mkIdent (`_root_ ++ sourceFrameName callee)
  if ← Leap.Refinement.Fixpoint.singletonFixpoint (← getEnv) callee then
    elabCommand (← `(command|
      theorem $theoremName : source_key_spec $fn := by
        intro key $introFixed:ident*
        partial_induct $fn
        intro sourceRec sourceIH $introRest:ident* out run held
        dsimp only at run
        keep_key_source run))
  else
    elabCommand (← `(command|
      theorem $theoremName : source_key_spec $fn := by
        intro key $introFixed:ident* $introRest:ident* out run held
        unfold $fn at run
        keep_key_source run))

derive_source_key Kernel.nbe.region.Engine.insert_nat_id
derive_source_key Kernel.nbe.region.Engine.insert_head
derive_source_key Kernel.nbe.region.Engine.set_whnf
derive_source_key Kernel.nbe.region.Engine.set_red
derive_source_key Kernel.nbe.region.Engine.insert_literal
derive_source_key Kernel.nbe.region.Engine.insert_subst_id
derive_source_key Kernel.nbe.region.Engine.insert_var
derive_source_key Kernel.nbe.region.Engine.insert_sort
derive_source_key Kernel.nbe.region.Engine.insert_eval_region
derive_source_key Kernel.nbe.region.Engine.insert_closure
derive_source_key Kernel.nbe.region.Engine.insert_unfolded
derive_source_key Kernel.nbe.region.Engine.record_congruence_region
derive_source_key Kernel.nbe.region.Engine.insert_conv_verdict
derive_source_key Kernel.nbe.region.Engine.insert_prop
derive_source_key Kernel.nbe.region.Engine.insert_checked
derive_source_key Kernel.nbe.region.Engine.insert_type
derive_source_key Kernel.nbe.region.Engine.insert_infer
derive_source_key Kernel.nbe.region.Engine.record_expensive_whnf

derive_source_key Kernel.nbe.Engine.absent_pair_loop
derive_source_key Kernel.nbe.Engine.push
derive_source_key Kernel.nbe.Engine.nat
derive_source_key Kernel.nbe.Engine.sort
derive_source_key Kernel.nbe.Engine.fresh
derive_source_key Kernel.nbe.Engine.neutral_apply_head_inner
derive_source_key Kernel.nbe.Engine.neutral_apply_head_scratch
derive_source_key Kernel.nbe.Engine.neutral_apply_head
derive_source_key Kernel.nbe.Engine.neutral_apply_slice_inner
derive_source_key Kernel.nbe.Engine.neutral_apply_slice_scratch
derive_source_key Kernel.nbe.Engine.neutral_apply_slice
derive_source_key Kernel.nbe.Engine.apply_stuck
derive_source_key Kernel.nbe.Engine.fail_depth_limit
derive_source_key Kernel.nbe.Engine.take_failure
derive_source_key Kernel.nbe.Engine.extend_inner_loop
derive_source_key Kernel.nbe.Engine.extend_inner
derive_source_key Kernel.nbe.Engine.extend_scratch
derive_source_key Kernel.nbe.Engine.extend
derive_source_key Kernel.nbe.Engine.eval_under_args_mut_loop
derive_source_key Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_source_key Kernel.nbe.Engine.complete_env_loop0
derive_source_key Kernel.nbe.Engine.complete_env_loop1
derive_source_key Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_source_key Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_source_key Kernel.nbe.Engine.prune_sparse_loop0
derive_source_key Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_source_key Kernel.nbe.Engine.sparse_key_loop1
derive_source_key Kernel.nbe.Engine.closed_loop_loop
derive_source_key Kernel.nbe.Engine.finish_increment_pending_loop
derive_source_key Kernel.nbe.Engine.whnf_walk_loop0
derive_source_key Kernel.nbe.Engine.whnf_walk_loop1
derive_source_key Kernel.nbe.Engine.nat_from_whnf_loop1
derive_source_key Kernel.nbe.reduction.Engine.scoped_whnf_loop
derive_source_key Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_source_key Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_source_key Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_source_key Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_source_key Kernel.nbe.Engine.conv_loop

derive_source_key Kernel.nbe.Engine.fail
derive_source_key Kernel.nbe.Engine.fail_str
derive_source_key Kernel.nbe.Engine.fail_lookup
derive_source_key Kernel.nbe.Engine.list
derive_source_key Kernel.nbe.Engine.intern_frame_one_inner
derive_source_key Kernel.nbe.Engine.intern_frame_one_scratch
derive_source_key Kernel.nbe.Engine.intern_frame_one
derive_source_key Kernel.nbe.Engine.intern_frame_inner
derive_source_key Kernel.nbe.Engine.intern_frame_scratch
derive_source_key Kernel.nbe.Engine.intern_frame
derive_source_key Kernel.nbe.Engine.closed_loop
derive_source_key Kernel.nbe.Engine.closed
derive_source_key Kernel.nbe.Engine.sparse_frame
derive_source_key Kernel.nbe.Engine.complete_env
derive_source_key Kernel.nbe.Engine.prune_sparse
derive_source_key Kernel.nbe.Engine.masked_key
derive_source_key Kernel.nbe.Engine.prune

derive_source_key Kernel.nbe.region.Engine.truncate_to_frame
derive_source_key Kernel.nbe.region.Engine.exit_conv_region_loop
derive_source_key Kernel.nbe.region.Engine.exit_conv_region
derive_source_key Kernel.nbe.region.Engine.stamp_region_whnf_on_exit
derive_source_key Kernel.nbe.region.Engine.set_domain
derive_source_key Kernel.nbe.region.Engine.reinstall_plan_loop0_loop0
derive_source_key Kernel.nbe.region.Engine.reinstall_plan_loop0
derive_source_key Kernel.nbe.region.Engine.reinstall_plan_loop1
derive_source_key Kernel.nbe.region.Engine.reinstall_plan
derive_source_key Kernel.nbe.region.Engine.transfer_region_loop2
derive_source_key Kernel.nbe.region.Engine.transfer_region_loop3
derive_source_key Kernel.nbe.region.Engine.transfer_region_loop4
derive_source_key Kernel.nbe.region.Engine.transfer_region
derive_source_key Kernel.nbe.region.Engine.exit_whnf_region_loop0
derive_source_key Kernel.nbe.region.Engine.exit_whnf_region_loop1
derive_source_key Kernel.nbe.region.Engine.exit_whnf_region
derive_source_key Kernel.nbe.region.Engine.checkpoint_region
derive_source_key Kernel.nbe.region.Engine.open_region
derive_source_key Kernel.nbe.region.Engine.maybe_open_region
derive_source_key Kernel.nbe.Engine.whnf_walk_inner_loop0_loop0
derive_source_key Kernel.nbe.Engine.conv_inner_loop0_loop0


elab "split_key_mbody" run:ident : tactic => withMainContext do
  let lhs ← getRunLhs run
  unless lhs.isAppOf ``MBody.evalWith do throwError "expected a local body"
  splitKeyRun run (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData.headBeta.consumeMData

private theorem workerHeartbeat_budget {en out : nbe.Engine} {budget : limits.Budget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {result : core.result.Result Unit nbe.Fail} {q rest mid : Cursor pureSignature}
    (run : let b := Twin.Body.Kernel.nbe.Engine.heartbeat en
      b.eval b.entry q = .ok ((result, out), rest))
    (budgetRun : let b := Twin.Body.Kernel.limits.Budget.beat en.budget
      b.eval b.entry q = .ok ((r, budget), mid)) :
    out.s.verdict_known = en.s.verdict_known ∧ (∀ err, r = .Err err → result = .Err ()) := by
  dsimp only at run budgetRun
  rw [Twin.Body.Kernel.nbe.Engine.heartbeat.eq_body] at run
  obtain ⟨⟨r', b'⟩, _, budgetRun', run⟩ := body_bind_ok run
  obtain ⟨eqR, eqB⟩ := Prod.mk.inj (Prod.mk.inj (Result.ok_injective (budgetRun'.symm.trans budgetRun))).1
  subst r' b'
  obtain ⟨done, _⟩ := body_lift_ok run
  cases r with
  | Ok u =>
    cases Result.ok_injective done
    exact ⟨rfl, fun _ e => nomatch e⟩
  | Err err =>
    obtain ⟨⟨f, en'⟩, failRun, done⟩ := bind_eq_ok done
    unfold nbe.Engine.fail at failRun
    obtain ⟨_, _, failRun⟩ := bind_eq_ok failRun
    cases Result.ok_injective failRun
    cases Result.ok_injective done
    exact ⟨rfl, fun _ _ => rfl⟩

private theorem workerHeartbeat_cancelled {en out : nbe.Engine}
    {verdict : core.result.Result Unit nbe.Fail} {q rest after : Cursor pureSignature}
    {token : limits.CancelToken}
    (run : let b := Twin.Body.Kernel.nbe.Engine.heartbeat en
      b.eval b.entry q = .ok ((verdict, out), rest))
    (poll : let b := Body.read (σ := pureSignature) PureSite.cancelPoll en.budget.cancel
      b.eval b.entry q = .ok ((true, token), after)) :
    verdict = .Err () ∧ out.s.verdict_known = en.s.verdict_known := by
  dsimp only at run poll
  have details := run
  rw [Twin.Body.Kernel.nbe.Engine.heartbeat.eq_body] at details
  obtain ⟨⟨r, budget⟩, mid, budgetRun, _⟩ := body_bind_ok details
  have proof := workerHeartbeat_budget run budgetRun
  rw [Twin.Body.Kernel.limits.Budget.beat.eq_body] at budgetRun
  obtain ⟨⟨bit, t⟩, _, read, budgetRun⟩ := body_bind_ok budgetRun
  obtain ⟨eqBit, eqToken⟩ := Prod.mk.inj (Prod.mk.inj (Result.ok_injective (read.symm.trans poll))).1
  subst bit t
  obtain ⟨done, _⟩ := body_lift_ok budgetRun
  obtain ⟨err, _, done⟩ := bind_eq_ok done
  cases Result.ok_injective done
  exact ⟨proof.2 err rfl, proof.1⟩

private theorem workerHeartbeat_key {en out : nbe.Engine}
    {verdict : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : let b := Twin.Body.Kernel.nbe.Engine.heartbeat en
      b.eval b.entry q = .ok ((verdict, out), rest)) :
    out.s.verdict_known = en.s.verdict_known := by
  dsimp only at run
  have details := run
  rw [Twin.Body.Kernel.nbe.Engine.heartbeat.eq_body] at details
  obtain ⟨⟨r, budget⟩, mid, budgetRun, _⟩ := body_bind_ok details
  have carry := workerHeartbeat_budget run budgetRun
  rw [Twin.Body.Kernel.limits.Budget.beat.eq_body] at budgetRun
  obtain ⟨⟨cancelled, token⟩, after, read, _⟩ := body_bind_ok budgetRun
  cases cancelled with
  | false => exact carry.1
  | true => exact (workerHeartbeat_cancelled run read).2

private theorem workerLevel_eq_key {a b : U32} {en : nbe.Engine} {answer : Bool}
    {out : nbe.Engine} {q rest : Cursor pureSignature}
    (run : let body := Twin.Body.Kernel.nbe.Engine.level_eq en a b
      body.eval body.entry q = .ok ((answer, out), rest)) :
    out.s.verdict_known = en.s.verdict_known := by
  dsimp only at run
  rw [Twin.Body.Kernel.nbe.Engine.level_eq.eq_body] at run
  by_cases same : a = b
  · replace run := (body_dite_pos same).symm.trans run
    have done := (body_lift_ok run).1
    cases Result.ok_injective done
    rfl
  · replace run := (body_dite_neg same).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨cached, _, run⟩ := body_bind_lift_ok run
    cases cached with
    | some hit =>
      have done := (body_lift_ok run).1
      cases Result.ok_injective done
      rfl
    | none =>
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      have done := (body_lift_ok run).1
      obtain ⟨⟨_, _⟩, _, done⟩ := bind_eq_ok done
      cases Result.ok_injective done
      rfl

private theorem keyBodyBind {α β : Type} {k : nbe.Known}
    {fitA : Fits α} {fitB : Fits β}
    {first : Body pureSignature α} {next : α → Body pureSignature β}
    {q rest : Cursor pureSignature} {out : β}
    (run : (first.bind next).eval (first.bind next).entry q = .ok (out, rest))
    (head : ∀ x mid, first.eval first.entry q = .ok (x, mid) → @Fits.fits α fitA k x)
    (tail : ∀ x mid, @Fits.fits α fitA k x →
      (next x).eval (next x).entry mid = .ok (out, rest) → @Fits.fits β fitB k out) :
    @Fits.fits β fitB k out := by
  obtain ⟨x, mid, front, back⟩ := body_bind_ok run
  exact tail x mid (head x mid front) back

private theorem keyBodyLift {α : Type} {k : nbe.Known} {fitA : Fits α}
    {src : Result α} {q rest : Cursor pureSignature} {out : α}
    (run : (Body.lift src).eval (Body.lift src).entry q = .ok (out, rest))
    (hold : src = .ok out → @Fits.fits α fitA k out) : @Fits.fits α fitA k out :=
  hold (body_lift_ok run).1

private theorem keyOfBody {I α : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)} {k : nbe.Known} {fitA : Fits α}
    {body : Body pureSignature α} {q rest : Cursor pureSignature} {out : α}
    (run : (MBody.ofBody body).evalWith calls (MBody.ofBody body).entry q = .ok (out, rest))
    (hold : body.eval body.entry q = .ok (out, rest) → @Fits.fits α fitA k out) : @Fits.fits α fitA k out :=
  hold (MBody.evalWith_ofBody_ok run)

private def keyBodyNode (run : Ident) : TacticM Expr := withMainContext do
  let lhs ← getRunLhs run
  unless lhs.isAppOf ``Body.eval do throwError "expected a body"
  return (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData.headBeta.consumeMData

private def UnitKeySpec {A B : Type} (fitA : Fits A) (fitB : Fits B)
    (_ : Unit) (p : A) (_ : Cursor pureSignature) (out : B) (_ : Cursor pureSignature) : Prop :=
  ∀ k, @Fits.fits A fitA k p → @Fits.fits B fitB k out

private theorem keyUnitBody {A B : Type} {fitA : Fits A} {fitB : Fits B} {k : nbe.Known}
    {body : Unit → A → MBody pureSignature Unit (fun _ => A) (fun _ => B) B}
    {i : Unit} {args : A} {q rest : Cursor pureSignature} {out : B}
    (run : (Body.mutual body i args).eval (Body.mutual body i args).entry q = .ok (out, rest))
    (loop : ∀ j p, Leap.Host.Occurrence.MBodySpec (UnitKeySpec fitA fitB) (UnitKeySpec fitA fitB j p) (body j p))
    (held : @Fits.fits A fitA k args) : @Fits.fits B fitB k out :=
  Body.mutual_spec (spec := UnitKeySpec fitA fitB) body loop i args q out rest run k held


/-- Instantiate the bind rule from the run spine. The two continuations
share the original output and cursor, including their dependent types. -/
private def keyBindGoals (run : Ident) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let decl ← getLocalDeclFromUserName run.getId
  let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | throwError "expected returning bind"
  let lhs := lhs.consumeMData
  let node := (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData.headBeta.consumeMData
  let alpha := node.getArg! (node.getAppNumArgs - 4)
  let beta := node.getArg! (node.getAppNumArgs - 3)
  let first := node.appFn!.appArg!
  let next := node.appArg!
  let result := rhs.appArg!
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOfArity ``Fits.fits 4 do throwError "expected a key frame"
  let fit ← synthInstance (mkApp (mkConst ``Fits) (← whnf alpha))
  let common := #[target.getArg! 2, fit, target.getArg! 1, first, next,
    lhs.appArg!, result.appArg!, result.appFn!.appArg!, decl.toExpr]
  let proof := if lhs.isAppOf ``MBody.evalWith then
      mkAppN (mkConst ``keyBind) (#[lhs.getArg! 1, alpha, beta, lhs.getArg! 2, lhs.getArg! 3,
        lhs.getArg! 5] ++ common)
    else mkAppN (mkConst ``keyBodyBind) (#[alpha, beta] ++ common)
  let ty ← inferType proof
  keyContinuations goal decl run ty proof 2

/-- Use the oracle at the index in the call itself. -/
private def keyCall (run ih key : Ident) : TacticM Unit := withMainContext do
  let decl ← getLocalDeclFromUserName run.getId
  let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | throwError "expected call equation"
  let lhs := lhs.consumeMData
  let node := (lhs.getArg! 6).consumeMData.headBeta.consumeMData
  let result := rhs.appArg!
  let args := #[node.appFn!.appArg!, node.appArg!, lhs.appArg!, result.appFn!.appArg!, result.appArg!]
  let call := mkAppN (mkConst ``MBody.evalWith_call_ok)
    (lhs.getAppArgs.extract 0 4 ++ #[lhs.getArg! 5] ++ args.extract 0 3 ++ #[result.appArg!, result.appFn!.appArg!, decl.toExpr])
  let frame := mkAppN (← getLocalDeclFromUserName ih.getId).toExpr
    (args ++ #[call, (← getLocalDeclFromUserName key.getId).toExpr])
  let ty ← inferType frame
  let premise ← mkFreshExprSyntheticOpaqueMVar ty.bindingDomain!
  let goal ← getMainGoal
  goal.assign (mkApp frame premise)
  replaceMainGoal [premise.mvarId!]
  evalTactic (← `(tactic| keep_key_assuming))

private def bodyFrameName (callee : Name) : Name :=
  `WorkerStoreKey ++ callee ++ `body_key_frame

elab "body_key_spec " fn:ident : term => do
  let declName ← realizeGlobalConstNoOverloadWithInfo fn
  let fn := mkConst declName
  forallTelescope (← inferType fn) fun xs result => do
    let some input ← xs.findSomeM? fun x => do sourceInputKey x (← inferType x)
      | throwError "expected engine or store argument"
    let body := mkAppN fn xs
    let cursor := mkApp (mkConst ``Cursor) (mkConst ``pureSignature)
    withLocalDeclD `key (mkConst ``nbe.Known) fun key =>
      withLocalDeclD `q cursor fun q =>
      withLocalDeclD `out result.appArg! fun out =>
      withLocalDeclD `rest cursor fun rest => do
        let lhs ← mkAppM ``Body.eval #[body, ← mkAppM ``Body.entry #[body], q]
        let rhs ← mkAppM ``Result.ok #[← mkAppM ``Prod.mk #[out, rest]]
        let post ← mkAppM ``Fits.fits #[key, out]
        let type ← mkArrow (← mkEq lhs rhs) (← mkArrow (← mkEq input key) post)
        mkForallFVars (#[key] ++ xs ++ #[q, out, rest]) type

private def useBodyFrame (run : Ident) (node : Expr) (frame : Name) : TacticM Unit := withMainContext do
  let decl ← getLocalDeclFromUserName run.getId
  let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | throwError "expected returning call"
  let target := (← getMainTarget).consumeMData.headBeta
  let mut args := #[]
  for param in [`scopeKey, `quoteKey] do
    let ty ← inferType (mkAppN (mkConst frame) args)
    if ty.bindingName!.eraseMacroScopes == param then
      let some d := (← getLCtx).findDecl? (fun d => if d.userName.eraseMacroScopes == param then some d else none)
        | throwError "missing frame {param}"
      Term.addLocalVarInfo (mkIdent param) d.toExpr
      args := args.push d.toExpr
  let result := rhs.appArg!
  let proof := mkAppN (mkConst frame) (args ++ #[target.getArg! 2] ++ node.getAppArgs ++
    #[lhs.appArg!, result.appFn!.appArg!, result.appArg!, decl.toExpr])
  let sub ← mkFreshExprSyntheticOpaqueMVar (← inferType proof).bindingDomain!
  (← getMainGoal).assign (mkApp proof sub)
  replaceMainGoal [sub.mvarId!]
  evalTactic (← `(tactic| keep_key_assuming))

syntax "keep_key_member" ident ident ident : tactic
syntax "keep_key_body_raw" ident : tactic

elab_rules : tactic
  | `(tactic| keep_key_body_raw $run:ident) => do
    if ← closeTrivialKey then return
    let body ← keyBodyNode run
    let head := body.getAppFn.constName?.getD .anonymous
    if head == ``Body.lift then
      keyLift run ``keyBodyLift
      evalTactic (← `(tactic| keep_key_source $run))
    else if head == ``Body.bind then
      keyBindGoals run
      let branches ← getGoals
      for branch in branches do
        setGoals [branch]
        evalTactic (← `(tactic| keep_key_body_raw $run))
        unless (← getGoals).isEmpty do throwError "unproved bind branch"
    else if (← getEnv).contains (bodyFrameName head) then
      useBodyFrame run body (bodyFrameName head)
    else if head == ``Twin.Body.Kernel.nbe.Engine.heartbeat || head == ``Twin.Body.Kernel.nbe.Engine.level_eq then
      withMainContext do
        let input ← Term.exprToSyntax (body.getArg! 0)
        let k ← Term.exprToSyntax ((← getMainTarget).getArg! 2)
        let lemmaName := if head == ``Twin.Body.Kernel.nbe.Engine.heartbeat
          then ``workerHeartbeat_key else ``workerLevel_eq_key
        let rule := mkIdent lemmaName
        evalTactic (← `(tactic|
          (have before : ($input:term).s.verdict_known = $k:term := by keep_key_assuming
           have discharged := ($rule:ident $run).trans before
           keep_key_assuming)))

    else if head == ``Body.mutual then
      let group := (body.getArg! 4).getAppFn.constName?.getD .anonymous
      if group == ``Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
          || group == ``Twin.Body.Kernel.nbe.Engine.quote.members then
        withMainContext do
          let k ← Term.exprToSyntax ((← getMainTarget).getArg! 2)
          let lemmaName :=
            if group == ``Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
            then `scopeKey else `quoteKey
          let frame := mkIdent lemmaName
          evalTactic (← `(tactic|
            (have discharged := $frame $run $k:term (by keep_key_assuming)
             keep_key_assuming)))
        return

      evalTactic (← `(tactic| refine keyUnitBody (fitA := by expose_key_carrier; infer_instance) $run ?_ ?_))
      let [loop, initial] ← getGoals | throwError "expected a loop frame and initial key"
      setGoals [initial]
      evalTactic (← `(tactic| keep_key_assuming))
      setGoals [loop]
      evalTactic (← `(tactic|
        (intro j args oracle ih qc results tail run' key held
         (try dsimp only at run')
         keep_key_member run' ih key)))
    else if head != .anonymous && (← getEnv).contains (head ++ `eq_body) then
      let rule := mkIdent (head ++ `eq_body)
      evalTactic (← `(tactic| (rw [$rule:ident] at $run:ident; (try dsimp only at $run:ident); keep_key_body_raw $run)))
    else
      withMainContext do splitKeyRun run body
      evalTactic (← `(tactic| (keep_key_branches $run => keep_key_body_raw $run)))


private def selectKeyRun (run : Ident) : TacticM Name := withMainContext do
  let lhs ← getRunLhs run
  unless lhs.isAppOf ``MBody.evalWith do throwError "expected a local body"
  let body := (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData.headBeta.consumeMData
  return body.getAppFn.constName?.getD .anonymous

elab_rules : tactic
  | `(tactic| keep_key_member $run:ident $ih:ident $k:ident) => do
    if ← closeTrivialKey then return
    let head ← selectKeyRun run
    if head == ``MBody.lift then
      keyLift run ``localHold
      evalTactic (← `(tactic| keep_key_source $run))
    else if head == ``MBody.bind then
      keyBindGoals run
      let branches ← getGoals
      for branch in branches do
        setGoals [branch]
        evalTactic (← `(tactic| keep_key_member $run $ih $k))
        unless (← getGoals).isEmpty do throwError "unproved bind branch"
    else if head == ``MBody.ofBody then
      keyLift run ``keyOfBody
      evalTactic (← `(tactic| keep_key_body_raw $run))
    else if head == ``MBody.call then
      keyCall run ih k
    else
      evalTactic (← `(tactic|
        (split_key_mbody $run:ident; keep_key_branches $run => keep_key_member $run $ih $k)))



@[instance_reducible] def memberInput (i : Fin 149) : Fits (EIn i) := (key_carrier% Fits EIn) i
@[instance_reducible] def memberOutput (i : Fin 149) : Fits (EOut i) := (key_carrier% Fits EOut) i


def MemberSpec (i : Fin 149) (x : EIn i) (_ : Cursor pureSignature)
    (out : EOut i) (_ : Cursor pureSignature) : Prop :=
  ∀ k, @Fits.fits _ (memberInput i) k x → @Fits.fits _ (memberOutput i) k out


private abbrev QIn := Twin.Body.Kernel.nbe.Engine.quote.In
private abbrev QOut := Twin.Body.Kernel.nbe.Engine.quote.Out
private abbrev qMembers := Twin.Body.Kernel.nbe.Engine.quote.members
@[instance_reducible] def quoteInput (i : Fin 4) : Fits (QIn i) := (key_carrier% Fits QIn) i
@[instance_reducible] def quoteOutput (i : Fin 4) : Fits (QOut i) := (key_carrier% Fits QOut) i

def QuoteSpec (i : Fin 4) (x : QIn i) (_ : Cursor pureSignature)
    (out : QOut i) (_ : Cursor pureSignature) : Prop :=
  ∀ k, @Fits.fits _ (quoteInput i) k x → @Fits.fits _ (quoteOutput i) k out

abbrev ScopeKey := ∀ {i x q out rest}, (Body.mutual members i x).eval (Body.mutual members i x).entry q = .ok (out, rest) →
    MemberSpec i x q out rest

abbrev QuoteKey := ∀ {i x q out rest},
    (Body.mutual qMembers i x).eval (Body.mutual qMembers i x).entry q = .ok (out, rest) →
    QuoteSpec i x q out rest


elab "derive_body_key " fn:ident params:ident* : command => do
  let callee ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let inputs ← liftTermElabM do forallTelescope (← inferType (mkConst callee)) fun xs _ => pure xs.size
  let args := (List.range inputs).toArray.map fun i => mkIdent (Name.mkSimple s!"arg{i}")
  let declName := mkIdent (`_root_ ++ bodyFrameName callee)
  let binders ← params.mapM fun (param : Ident) => do
    let ty := mkIdent (if param.getId == `scopeKey then `ScopeKey else `QuoteKey)
    `(bracketedBinder| ($param:ident : $ty))
  elabCommand (← `(command|
    theorem $declName:ident $binders:bracketedBinder* : body_key_spec $fn := by
      intro key $args:ident* q out rest run held
      keep_key_body_raw run))

derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.named
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.exact_vars
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.decl
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.constant
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.sparse_key
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_slow
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.check_proj_opaque
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_pair
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain_loop0_loop0
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain_loop0
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain
private theorem evalWith_ite_body {p : Prop} [Decidable p]
    {In : Unit → Type} {cc : ∀ i : Unit, In i → Core pureSignature (Bool × nbe.Engine)}
    {a b : MBody pureSignature Unit In (fun _ => Bool × nbe.Engine) (Bool × nbe.Engine)}
    {q rest : Cursor pureSignature} {out : Bool × nbe.Engine}
    (h : (if p then a else b).evalWith cc (if p then a else b).entry q = Result.ok (out, rest)) :
    (p ∧ a.evalWith cc a.entry q = Result.ok (out, rest)) ∨
    (¬ p ∧ b.evalWith cc b.entry q = Result.ok (out, rest)) := by
  by_cases hp : p
  · left
    generalize hm : (if p then a else b) = m at h
    simp only [hp, ↓reduceIte] at hm; subst hm
    exact ⟨hp, h⟩
  · right
    generalize hm : (if p then a else b) = m at h
    simp only [hp, ↓reduceIte] at hm; subst hm
    exact ⟨hp, h⟩

private theorem same_opaque_atom_body_key
    {In : Unit → Type} {en0 : nbe.Engine} {v6 v8 : nbe.Val} {x y : nbe.V}
    {cc : ∀ i : Unit, In i → Core pureSignature (Bool × nbe.Engine)}
    {mkArg : nbe.V → nbe.V → In ()}
    {key : nbe.Known} {q rest : Cursor pureSignature} {out : Bool × nbe.Engine}
    (hen : en0.s.verdict_known = key)
    (hrec : ∀ sx sy, cc () (mkArg sx sy) q = Result.ok (out, rest) → out.2.s.verdict_known = key)
    (run :
      let m : MBody pureSignature Unit In (fun _ => Bool × nbe.Engine) (Bool × nbe.Engine) :=
        let retF : MBody pureSignature Unit In (fun _ => Bool × nbe.Engine) (Bool × nbe.Engine) :=
          MBody.lift (Result.ok (false, en0))
        nbe.Val.rec
          (fun hdx i6 =>
            nbe.Val.rec
              (fun hdy i7 =>
                nbe.Head.rec
                  (fun _ _ => retF) (fun _ => retF) (fun _ _ => retF)
                  (fun nx ix sx =>
                    if i6.bv = 0#32 then
                      nbe.Head.rec
                        (fun _ _ => retF) (fun _ => retF) (fun _ _ => retF)
                        (fun ny iy sy =>
                          if i7.bv = 0#32 then
                            if nx = ny then
                              if ix = iy then MBody.call () (mkArg sx sy)
                              else retF
                            else retF
                          else retF)
                        (fun _ => retF) (fun _ _ _ => retF) hdy
                    else retF)
                  (fun _ => retF)
                  (fun _ _ cx =>
                    if i6.bv = 0#32 then
                      nbe.Head.rec
                        (fun _ _ => retF) (fun _ => retF) (fun _ _ => retF) (fun _ _ _ => retF) (fun _ => retF)
                        (fun _ _ cy =>
                          if i7.bv = 0#32 then
                            nbe.Class.rec retF retF retF retF retF retF retF
                              (nbe.Class.rec retF retF retF retF retF retF retF
                                (MBody.ofBody (Twin.Body.Kernel.nbe.Engine.same_head en0 x y)) cy) cx
                          else retF) hdy
                    else retF) hdx)
              (fun _ _ _ => retF) (fun _ _ _ => retF) (fun _ _ _ => retF)
              (fun _ => retF) (fun _ => retF) (fun _ => retF) retF v8)
          (fun _ _ _ => retF) (fun _ _ _ => retF) (fun _ _ _ => retF)
          (fun _ => retF) (fun _ => retF) (fun _ => retF) retF v6
      m.evalWith cc m.entry q = Result.ok (out, rest)) :
    out.2.s.verdict_known = key := by
  have hretF : (MBody.lift (Result.ok (false, en0)) : MBody pureSignature Unit In (fun _ => Bool × nbe.Engine) (Bool × nbe.Engine)).evalWith cc
      (MBody.lift (Result.ok (false, en0)) : MBody pureSignature Unit In (fun _ => Bool × nbe.Engine) (Bool × nbe.Engine)).entry q = Result.ok (out, rest) →
      out.2.s.verdict_known = key := fun h => by
    cases Result.ok_injective (MBody.evalWith_lift_ok h).1; exact hen
  cases v6 with
  | Neutral hdx i6 =>
    cases v8 with
    | Neutral hdy i7 =>
      cases hdx with
      | Proj nx ix sx =>
        rcases evalWith_ite_body run with ⟨_, run⟩ | ⟨_, run⟩
        · cases hdy with
          | Proj ny iy sy =>
            rcases evalWith_ite_body run with ⟨_, run⟩ | ⟨_, run⟩
            · rcases evalWith_ite_body run with ⟨_, run⟩ | ⟨_, run⟩
              · rcases evalWith_ite_body run with ⟨_, run⟩ | ⟨_, run⟩
                · exact hrec sx sy (MBody.evalWith_call_ok run)
                · exact hretF run
              · exact hretF run
            · exact hretF run
          | _ => exact hretF run
        · exact hretF run
      | Const _ _ cx =>
        rcases evalWith_ite_body run with ⟨_, run⟩ | ⟨_, run⟩
        · cases hdy with
          | Const _ _ cy =>
            rcases evalWith_ite_body run with ⟨_, run⟩ | ⟨_, run⟩
            · cases cx with
              | Opaque =>
                cases cy with
                | Opaque =>
                  exact (_root_.WorkerStoreKey.Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head.body_key_frame
                    key en0 x y q out rest (MBody.evalWith_ofBody_ok run) hen).2
                | _ => exact hretF run
              | _ => exact hretF run
            · exact hretF run
          | _ => exact hretF run
        · exact hretF run
      | _ => exact hretF run
    | _ => exact hretF run
  | _ => exact hretF run

theorem _root_.WorkerStoreKey.Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom.body_key_frame :
    body_key_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom := by
  intro key self x y q out rest run held
  rw [Twin.Body.Kernel.nbe.Engine.same_opaque_atom.eq_body,
    Twin.Body.Kernel.nbe.Engine.same_opaque_atom_loop.eq_body] at run
  refine ⟨trivial, Body.mutual_spec (spec := fun _ (p : _ × _ × _ × _ × nbe.Store ×
      _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _) _ (out : Bool × nbe.Engine) _ =>
      let (_, _, _, _, s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) := p
      s.verdict_known = key → out.2.s.verdict_known = key)
    _ ?_ () (self, self.t, self.env, self.context, self.s, self.params, self.locals,
      self.local_binders, self.local_infer, self.local_eval, self.local_values, self.scope,
      self.unsafe_, self.known, self.config, self.string_expansion_supported, self.eager,
      self.native, self.wanted, self.d, self.depth, self.depth_limit, self.budget,
      self.admission, self.in_whnf, self.first_trial_env, self.trial_evals, self.region_at,
      self.region, self.dropped_whnf_fps, self.region_subst_keys, self.closures, self.probe,
      self.aborted, self.failure, x, y) q out rest run held⟩
  intro _ ⟨self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, c1, o, b1, n, o1, i1, i2, i3,
      b2, a, b3, i4, v4, i5, o2, hm, hm1, hm2, o3, b4, o4, x, y⟩ callCore ih start out finish run hs
  obtain ⟨b5, _, _, run⟩ := MBody.evalWith_bind_ok run
  cases b5 with
  | true =>
    cases Result.ok_injective (MBody.evalWith_lift_ok (by simpa using run)).1
    exact hs
  | false =>
    replace run := (by simpa using run)
    obtain ⟨vw1, _, _, run1⟩ := MBody.evalWith_bind_ok run; clear run
    obtain ⟨v6, _, _, run2⟩ := MBody.evalWith_bind_ok run1; clear run1
    obtain ⟨vw2, _, _, run3⟩ := MBody.evalWith_bind_ok run2; clear run2
    obtain ⟨v8, _, _, run⟩ := MBody.evalWith_bind_ok run3; clear run3
    exact same_opaque_atom_body_key (v6 := v6) (v8 := v8) (x := x) (y := y) (cc := callCore)
      (en0 := { self with
        t := t, env := e, context := c, s := s, params := v, locals := v1,
        local_binders := v2, local_infer := t1, local_eval := t2, local_values := v3, scope := i,
        unsafe_ := b, known := k, config := c1, string_expansion_supported := o, eager := b1,
        native := n, wanted := o1, d := i1, depth := i2, depth_limit := i3, budget := b2,
        admission := a, in_whnf := b3, first_trial_env := i4, trial_evals := v4, region_at := i5,
        region := o2, dropped_whnf_fps := hm, region_subst_keys := hm1, closures := hm2,
        probe := o3, aborted := b4, failure := o4 })
      (mkArg := fun sx sy => (self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, c1, o, b1, n, o1,
        i1, i2, i3, b2, a, b3, i4, v4, i5, o2, hm, hm1, hm2, o3, b4, o4, sx, sy))
      hs (fun sx sy hcall => ih () _ _ out finish hcall hs) run

elab "derive_key_members " membersName:ident specName:ident inputName:ident count:num : command => do
  let group ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo membersName)
  let names ← liftTermElabM do
    let some value := (← getConstInfo group).value? | throwError "missing group body"
    Layered.Stateful.KeyDispatch.keyMemberNames value
  unless names.size == count.getNat do throwError "wrong number of members ({names.size})"
  for i in [:names.size] do
    let memberName := names[i]!
    let idxIdent := mkIdent (memberName.getPrefix ++ `index)
    let step := mkIdent (membersName.getId ++ Name.mkSimple s!"keyMember{i}")
    let body := mkIdent memberName
    elabCommand (← `(command|
      private theorem $step (x : $inputName $idxIdent) :
          Leap.Host.Occurrence.MBodySpec $specName ($specName $idxIdent x) ($membersName $idxIdent x) := by
        intro cc ih q out rest run k held
        project_key_input held
        rw [key_member_eq% $membersName $idxIdent $body] at run
        key_member_run run $body x
        keep_key_member run ih k))


derive_key_members Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members MemberSpec EIn 149

elab "close_scoped_key_members " group:ident : tactic => withMainContext do
  let groupName ← realizeGlobalConstNoOverloadWithInfo group
  let some value := (← getConstInfo groupName).value? | throwError "missing group body"
  let names ← Layered.Stateful.KeyDispatch.keyMemberNames value
  let proof ← Layered.Stateful.KeyDispatch.evaluatorFamily (← getMainTarget) fun owner => do
    let some i := names.idxOf? (owner ++ `member) | throwError "unknown member {owner}"
    let memberId := mkIdent (group.getId ++ Name.mkSimple s!"keyMember{i}")
    let frameDecl ← realizeGlobalConstNoOverloadWithInfo memberId
    return mkConst frameDecl
  closeMainGoal `close_scoped_key_members proof

private theorem scopeKeyFrame : ScopeKey := by
  intro i x q out rest run
  refine Body.mutual_spec (spec := MemberSpec) members ?_ i x q out rest run
  close_scoped_key_members Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members


private theorem keyQuoteMember_0 (x : QIn 0) :
    Leap.Host.Occurrence.MBodySpec QuoteSpec (QuoteSpec 0 x) (qMembers 0 x) := by
  intro cc ih q out rest run k held
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.member at run
  keep_key_member run ih k

private theorem keyQuoteMember_1 (scopeKey : ScopeKey) (x : QIn 1) :
    Leap.Host.Occurrence.MBodySpec QuoteSpec (QuoteSpec 1 x) (qMembers 1 x) := by
  intro cc ih q out rest run k held
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at run
  keep_key_member run ih k

private theorem keyQuoteMember_2 (scopeKey : ScopeKey) (x : QIn 2) :
    Leap.Host.Occurrence.MBodySpec QuoteSpec (QuoteSpec 2 x) (qMembers 2 x) := by
  intro cc ih q out rest run k held
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote_body.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote_body.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote_body.member at run
  keep_key_member run ih k

private theorem keyQuoteMember_3 (x : QIn 3) :
    Leap.Host.Occurrence.MBodySpec QuoteSpec (QuoteSpec 3 x) (qMembers 3 x) := by
  intro cc ih q out rest run k held
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
  keep_key_member run ih k

theorem quoteKeyFromScope (scopeKey : ScopeKey) : QuoteKey := by
  intro i x q out rest run
  refine Body.mutual_spec (spec := QuoteSpec) qMembers ?_ i x q out rest run
  intro j
  fin_cases j
  · exact keyQuoteMember_0
  · exact keyQuoteMember_1 scopeKey
  · exact keyQuoteMember_2 scopeKey
  · exact keyQuoteMember_3


derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value scopeKey
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.check_telescope_inner scopeKey
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.check_telescope scopeKey
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.check_value_binders scopeKey
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.check_value scopeKey
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_entry_loop scopeKey
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_entry scopeKey
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr quoteKey
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.diagnostic.build_diagnostic scopeKey quoteKey
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.diagnostic.exception_loop0 scopeKey quoteKey
derive_body_key Leap.Host.Twin.Body.Kernel.nbe.diagnostic.exception scopeKey quoteKey

private theorem wrapper_check_decl_type {en : nbe.Engine} {ty : U32}
    {q rest : Cursor pureSignature}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × nbe.Engine}
    (scopeKey : ScopeKey) (quoteKey : QuoteKey)
    (run : let b := Twin.Body.Kernel.nbe.Engine.check_decl_type en ty
      b.eval b.entry q = .ok (out, rest)) :
    out.2.s.verdict_known = en.s.verdict_known := by
  let k := en.s.verdict_known
  have held : Fits.fits k en := rfl
  suffices holds : Fits.fits k out from holds.2
  dsimp only at run
  keep_key_body_raw run

private theorem wrapper_check_decl_value {en : nbe.Engine} {v ty : U32}
    {q rest : Cursor pureSignature}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × nbe.Engine}
    (scopeKey : ScopeKey) (quoteKey : QuoteKey)
    (run : let b := Twin.Body.Kernel.nbe.Engine.check_decl_value en v ty
      b.eval b.entry q = .ok (out, rest)) :
    out.2.s.verdict_known = en.s.verdict_known := by
  let k := en.s.verdict_known
  have held : Fits.fits k en := rfl
  suffices holds : Fits.fits k out from holds.2
  dsimp only at run
  keep_key_body_raw run

private theorem wrapper_infer_term {en : nbe.Engine} {check : Bool} {v : U32}
    {q rest : Cursor pureSignature}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (scopeKey : ScopeKey) (quoteKey : QuoteKey)
    (run : let b := Twin.Body.Kernel.nbe.Engine.infer_term en check v
      b.eval b.entry q = .ok (out, rest)) :
    out.2.s.verdict_known = en.s.verdict_known := by
  let k := en.s.verdict_known
  have held : Fits.fits k en := rfl
  suffices holds : Fits.fits k out from holds.2
  dsimp only at run
  keep_key_body_raw run

private theorem wrapper_eval_term {en : nbe.Engine} {v : U32}
    {q rest : Cursor pureSignature}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (scopeKey : ScopeKey) (quoteKey : QuoteKey)
    (run : let b := Twin.Body.Kernel.nbe.Engine.eval_term en v
      b.eval b.entry q = .ok (out, rest)) :
    out.2.s.verdict_known = en.s.verdict_known := by
  let k := en.s.verdict_known
  have held : Fits.fits k en := rfl
  suffices holds : Fits.fits k out from holds.2
  dsimp only at run
  keep_key_body_raw run

private theorem wrapper_types_agree {en : nbe.Engine} {x y : nbe.V}
    {q rest : Cursor pureSignature}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × nbe.Engine}
    (scopeKey : ScopeKey) (quoteKey : QuoteKey)
    (run : let b := Twin.Body.Kernel.nbe.Engine.types_agree en x y
      b.eval b.entry q = .ok (out, rest)) :
    out.2.s.verdict_known = en.s.verdict_known := by
  let k := en.s.verdict_known
  have held : Fits.fits k en := rfl
  suffices holds : Fits.fits k out from holds.2
  dsimp only at run
  keep_key_body_raw run

private theorem wrapper_read_back {en : nbe.Engine} {v : nbe.V}
    {q rest : Cursor pureSignature}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × nbe.Engine}
    (scopeKey : ScopeKey) (quoteKey : QuoteKey)
    (run : let b := Twin.Body.Kernel.nbe.Engine.read_back en v
      b.eval b.entry q = .ok (out, rest)) :
    out.2.s.verdict_known = en.s.verdict_known := by
  let k := en.s.verdict_known
  have held : Fits.fits k en := rfl
  suffices holds : Fits.fits k out from holds.2
  dsimp only at run
  keep_key_body_raw run


private abbrev WorkerKeyFrame {α : Type} (o : Option InputId) (en : nbe.Engine)
    (b : Body pureSignature (α × nbe.Engine)) : Prop :=
  ∀ {q rest out}, AllReplies (LegalReply pureSessionProgram.closures o) q →
    b.eval b.entry q = .ok (out, rest) → out.2.s.verdict_known = en.s.verdict_known

private theorem workerCheckTyped_key {o : Option InputId}
    (declType : ∀ en ty, WorkerKeyFrame o en (Twin.Body.Kernel.nbe.Engine.check_decl_type en ty))
    (levelZero : ∀ en level, WorkerKeyFrame o en (Twin.Body.Kernel.nbe.Engine.is_level_zero en level))
    (declValue : ∀ en value ty, WorkerKeyFrame o en (Twin.Body.Kernel.nbe.Engine.check_decl_value en value ty))
    (inferTerm : ∀ en check e, WorkerKeyFrame o en (Twin.Body.Kernel.nbe.Engine.infer_term en check e))
    (evalTerm : ∀ en e, WorkerKeyFrame o en (Twin.Body.Kernel.nbe.Engine.eval_term en e))
    (typesAgree : ∀ en x y, WorkerKeyFrame o en (Twin.Body.Kernel.nbe.Engine.types_agree en x y))
    (readBack : ∀ en x, WorkerKeyFrame o en (Twin.Body.Kernel.nbe.Engine.read_back en x))
    (en : nbe.Engine) (d : env.Decl) (value : Option U32) (isThm : Bool) :
    WorkerKeyFrame o en (Twin.Body.Kernel.check.check_typed en d value isThm) := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.check.check_typed.eq_body] at run
  obtain ⟨⟨ty, e₀⟩, _, tyRun, run⟩ := body_bind_ok run
  have tyKey := declType en d.ty legal tyRun
  obtain ⟨_, cut⟩ := body_prefix _ _ tyRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨typed, _, run⟩ := body_bind_lift_ok run
  cases typed with
  | Err err =>
    obtain ⟨done, _⟩ := body_lift_ok run
    cases Result.ok_injective done
    exact tyKey
  | Ok level =>
    obtain ⟨result, _, thmRun, run⟩ := body_bind_ok run
    have thmKey : (match result with | .inl e => e | .inr p => p.2).s.verdict_known = en.s.verdict_known := by
      by_cases yes : isThm = true
      · replace thmRun := (body_dite_pos yes).symm.trans thmRun
        obtain ⟨⟨zero, e₁⟩, _, zeroRun, thmRun⟩ := body_bind_ok thmRun
        have key := (levelZero e₀ level legal zeroRun).trans tyKey
        obtain ⟨fin, _⟩ := body_lift_ok thmRun
        cases zero with
        | true =>
          change Result.ok (Sum.inl e₁) = .ok result at fin
          cases Result.ok_injective fin
          exact key
        | false =>
          obtain ⟨_, _, fin⟩ := bind_eq_ok fin
          cases Result.ok_injective fin
          exact key
      · replace thmRun := (body_dite_neg yes).symm.trans thmRun
        obtain ⟨done, _⟩ := body_lift_ok thmRun
        cases Result.ok_injective done
        exact tyKey
    obtain ⟨_, cut⟩ := body_prefix _ _ thmRun
    have legal := allReplies_suffix (cut ▸ legal)
    cases result with
    | inr result =>
      obtain ⟨done, _⟩ := body_lift_ok run
      cases Result.ok_injective done
      exact thmKey
    | inl e₁ =>
      cases value with
      | none =>
        obtain ⟨done, _⟩ := body_lift_ok run
        cases Result.ok_injective done
        exact thmKey
      | some v =>
        obtain ⟨⟨r, e₂⟩, _, valueRun, run⟩ := body_bind_ok run
        have valueKey := (declValue e₁ v d.ty legal valueRun).trans thmKey
        obtain ⟨_, cut⟩ := body_prefix _ _ valueRun
        have legal := allReplies_suffix (cut ▸ legal)
        obtain ⟨next, _, nextRun, run⟩ := body_bind_ok run
        have nextKey : (match next with | .inl e => e | .inr p => p.2).s.verdict_known = en.s.verdict_known := by
          cases r with
          | Ok valid =>
            obtain ⟨done, _⟩ := body_lift_ok nextRun
            split at done <;> cases Result.ok_injective done <;> exact valueKey
          | Err err =>
            cases err with
            | Unsupported d | Internal d =>
              obtain ⟨done, _⟩ := body_lift_ok nextRun
              cases Result.ok_injective done
              exact valueKey
            | Invalid diagnostic =>
              obtain ⟨⟨r₁, e₃⟩, _, inferRun, nextRun⟩ := body_bind_ok nextRun
              have inferKey := (inferTerm e₂ true v legal inferRun).trans valueKey
              obtain ⟨_, cut⟩ := body_prefix _ _ inferRun
              have legal := allReplies_suffix (cut ▸ legal)
              cases r₁ with
              | Err err =>
                obtain ⟨done, _⟩ := body_lift_ok nextRun
                cases Result.ok_injective done
                exact inferKey
              | Ok inferred =>
                obtain ⟨⟨r₂, e₄⟩, _, evalRun, nextRun⟩ := body_bind_ok nextRun
                have evalKey := (evalTerm e₃ d.ty legal evalRun).trans inferKey
                obtain ⟨_, cut⟩ := body_prefix _ _ evalRun
                have legal := allReplies_suffix (cut ▸ legal)
                cases r₂ with
                | Err err =>
                  obtain ⟨done, _⟩ := body_lift_ok nextRun
                  cases Result.ok_injective done
                  exact evalKey
                | Ok expected =>
                  obtain ⟨⟨agrees, e₅⟩, _, agreeRun, nextRun⟩ := body_bind_ok nextRun
                  have agreeKey := (typesAgree e₄ inferred expected legal agreeRun).trans evalKey
                  obtain ⟨done, _⟩ := body_lift_ok nextRun
                  cases agrees with
                  | Err err =>
                    cases Result.ok_injective done
                    exact agreeKey
                  | Ok same =>
                    cases same with
                    | false =>
                      change Result.ok (Sum.inl e₅) = .ok next at done
                      cases Result.ok_injective done
                      exact agreeKey
                    | true =>
                      change Result.ok (Sum.inr (.Err (.Invalid diagnostic), e₅)) = .ok next at done
                      cases Result.ok_injective done
                      exact agreeKey
        obtain ⟨_, cut⟩ := body_prefix _ _ nextRun
        have legal := allReplies_suffix (cut ▸ legal)
        cases next with
        | inr result =>
          obtain ⟨done, _⟩ := body_lift_ok run
          cases Result.ok_injective done
          exact nextKey
        | inl e₃ =>
          obtain ⟨⟨ty, e₄⟩, _, inferRun, run⟩ := body_bind_ok run
          have inferKey := (inferTerm e₃ true v legal inferRun).trans nextKey
          obtain ⟨_, cut⟩ := body_prefix _ _ inferRun
          have legal := allReplies_suffix (cut ▸ legal)
          cases ty with
          | Err err =>
            obtain ⟨done, _⟩ := body_lift_ok run
            cases Result.ok_injective done
            exact inferKey
          | Ok inferred =>
            obtain ⟨⟨quoted, e₅⟩, _, readRun, run⟩ := body_bind_ok run
            have readKey := (readBack e₄ inferred legal readRun).trans inferKey
            obtain ⟨done, _⟩ := body_lift_ok run
            cases quoted with
            | Err err =>
              cases Result.ok_injective done
              exact readKey
            | Ok expr =>
              obtain ⟨_, _, done⟩ := bind_eq_ok done
              obtain ⟨⟨e₆, decl⟩, de, done⟩ := bind_eq_ok done
              have same : e₆ = e₅ := by
                split at de
                · exact (Prod.mk.inj (Result.ok_injective de)).1.symm
                · split at de
                  · obtain ⟨⟨e, _⟩, safety, de⟩ := bind_eq_ok de
                    have eSame : e = e₅ := by
                      split at safety
                      · exact (Prod.mk.inj (Result.ok_injective safety)).1.symm
                      · obtain ⟨_, _, safety⟩ := bind_eq_ok safety
                        exact (Prod.mk.inj (Result.ok_injective safety)).1.symm
                    exact (Prod.mk.inj (Result.ok_injective de)).1.symm.trans eSame
                  · exact (Prod.mk.inj (Result.ok_injective de)).1.symm
              obtain ⟨_, _, done⟩ := bind_eq_ok done
              cases Result.ok_injective done
              exact (congrArg (fun e : nbe.Engine => e.s.verdict_known) same).trans readKey

/-- Every returning typed checker run preserves the store's native verdict key. -/
theorem _root_.Layered.Stateful.check_typed_verdict_knownP
    {o : Option InputId} {en en' : nbe.Engine} {d : env.Decl} {v : Option U32}
    {thm : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.check.check_typed en d v thm
      b.eval b.entry q = .ok ((r, en'), rest)) :
    en'.s.verdict_known = en.s.verdict_known := by
  let quoteKey : QuoteKey := @quoteKeyFromScope scopeKeyFrame
  exact workerCheckTyped_key
    (fun _ _ {_q _rest _out} _ step => wrapper_check_decl_type scopeKeyFrame quoteKey step)
    (fun _ _ {_q _rest out} _ step => by
      obtain ⟨answer, engine⟩ := out
      rw [Twin.Body.Kernel.nbe.Engine.is_level_zero.eq_body] at step
      exact workerLevel_eq_key step)
    (fun _ _ _ {_q _rest _out} _ step => wrapper_check_decl_value scopeKeyFrame quoteKey step)
    (fun _ _ _ {_q _rest _out} _ step => wrapper_infer_term scopeKeyFrame quoteKey step)
    (fun _ _ {_q _rest _out} _ step => wrapper_eval_term scopeKeyFrame quoteKey step)
    (fun _ _ _ {_q _rest _out} _ step => wrapper_types_agree scopeKeyFrame quoteKey step)
    (fun _ _ {_q _rest _out} _ step => wrapper_read_back scopeKeyFrame quoteKey step)
    en d v thm legal run

end WorkerStoreKey
