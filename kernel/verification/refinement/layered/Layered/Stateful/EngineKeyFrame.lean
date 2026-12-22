import LeapRefinement.Fixpoint
import Layered.Stateful.EnginePhysCore

/-! # The evaluator's fixed fields

A successful evaluator call retains its environment, known names, synthetic context and universe
parameters. The mutual induction carries these fields through engine updates, lowered continuation
tuples and closure writebacks.
-/

open Lean Elab Meta Command Tactic
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Check

set_option autoImplicit false

namespace Layered.Stateful

universe u v

private abbrev EngineKey :=
  env.Environment × nbe.Known × synthetic.Context × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32)

private def engineKey (en : nbe.Engine) : EngineKey :=
  (en.env, en.known, en.context, en.params, en.locals)

private class KeepsKey (α : Type u) where
  keeps : EngineKey → α → Prop

private instance (priority := low) keyUntracked {α : Type u} : KeepsKey α :=
  ⟨fun _ _ => True⟩

private instance : KeepsKey nbe.Engine :=
  ⟨fun k e => engineKey e = k⟩

private instance {α : Type u} {β : Type v} [KeepsKey α] [KeepsKey β] : KeepsKey (α × β) :=
  ⟨fun k p => KeepsKey.keeps k p.1 ∧ KeepsKey.keeps k p.2⟩

private instance {α : Type u} {β : Type v} [KeepsKey α] [KeepsKey β] : KeepsKey (α ⊕ β) :=
  ⟨fun k => Sum.elim (KeepsKey.keeps k) (KeepsKey.keeps k)⟩

private instance : KeepsKey nbe.Engine.conv_lambdas.closure :=
  ⟨fun k c => KeepsKey.keeps k c.2.2.1⟩

private instance : KeepsKey nbe.Engine.conv_pis.closure :=
  ⟨fun k c => KeepsKey.keeps k c.2.2.1⟩

private instance : KeepsKey nbe.Engine.conv_structure_eta.closure :=
  ⟨fun k c => KeepsKey.keeps k c.2.2.2.2.2.1⟩

private instance : KeepsKey (nbe.Engine.conv_lambdas.closure → nbe.Engine.conv_lambdas.closure) :=
  ⟨fun k f => ∀ x, KeepsKey.keeps k x → KeepsKey.keeps k (f x)⟩

private instance : KeepsKey (nbe.Engine.conv_pis.closure → nbe.Engine.conv_pis.closure) :=
  ⟨fun k f => ∀ x, KeepsKey.keeps k x → KeepsKey.keeps k (f x)⟩

private instance : KeepsKey (nbe.Engine.conv_structure_eta.closure → nbe.Engine.conv_structure_eta.closure) :=
  ⟨fun k f => ∀ x, KeepsKey.keeps k x → KeepsKey.keeps k (f x)⟩

private def keyHeadBeta (e : Expr) : Expr :=
  let e := e.consumeMData
  match e.getAppFn.consumeMData with
  | .letE _ _ value body _ => (mkAppN (body.instantiate1 value) e.getAppArgs).headBeta.consumeMData
  | .lam .. => (mkAppN e.getAppFn.consumeMData e.getAppArgs).headBeta.consumeMData
  | _ => e

-- Some loops receive an engine as separate fields and reconstruct it in failure branches.
private def capturedKey (args : Array Expr) : MetaM (Option Expr) := do
  let types ← args.mapM (fun x => do whnfR (← inferType x))
  for i in [:types.size] do
    if i == 0 || !(types[i]!.isConstOf ``env.Environment) || !(types[i-1]!.isConstOf ``term.Terms) then
      continue
    unless (types[i+1]?.any (·.isConstOf ``synthetic.Context)) &&
        (types[i+2]?.any (·.isConstOf ``nbe.Store)) &&
        (types[i+3]?.any (·.isAppOf ``alloc.vec.Vec)) &&
        (types[i+4]?.any (·.isAppOf ``alloc.vec.Vec)) do continue
    let some j := types.idxOf? (mkConst ``nbe.Known) | continue
    let paramsLocals ← mkAppM ``Prod.mk #[args[i+3]!, args[i+4]!]
    let contextParamsLocals ← mkAppM ``Prod.mk #[args[i+1]!, paramsLocals]
    let knownTail ← mkAppM ``Prod.mk #[args[j]!, contextParamsLocals]
    return some (← mkAppM ``Prod.mk #[args[i]!, knownTail])
  return none

-- A continuation tuple can carry an engine as separate fields.
private class CapturedKnown (α : Type) where
  known : α → nbe.Known

private instance {α : Type} : CapturedKnown (nbe.Known × α) where
  known := Prod.fst

private instance (priority := low) {α β : Type} [CapturedKnown β] : CapturedKnown (α × β) where
  known p := CapturedKnown.known p.2

private instance (priority := high) {α : Type} [CapturedKnown α] :
    KeepsKey (term.Terms × env.Environment × synthetic.Context × nbe.Store × alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Option U32) × α) :=
  ⟨fun key p => (p.2.1, CapturedKnown.known p.2.2.2.2.2.2, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1) = key⟩

-- The probe loop returns a flattened engine with an expanded view prefix.
private instance (priority := high) {α : Type} [CapturedKnown α] :
    KeepsKey (core.result.Result Bool nbe.Fail × term.Terms × Slice scope_backend.PackedNode ×
      Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context ×
      nbe.Store × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) × α) :=
  ⟨fun key ⟨_, _, _, _, _, ev, ctx, _, params, locals, tail⟩ =>
    (ev, CapturedKnown.known tail, ctx, params, locals) = key⟩

private instance : KeepsKey nbe.Known := ⟨fun k x => x = k.2.1⟩
private instance : KeepsKey env.Environment := ⟨fun k x => x = k.1⟩
private instance : KeepsKey synthetic.Context := ⟨fun k x => x = k.2.2.1⟩

private theorem eq_key {k : EngineKey} {e : env.Environment} {kn : nbe.Known}
    {c : synthetic.Context} {ps : alloc.vec.Vec U32} {ls : alloc.vec.Vec (U32 × Option U32)}
    (he : e = k.1) (hk : kn = k.2.1) (hc : c = k.2.2.1) (hp : ps = k.2.2.2.1) (hl : ls = k.2.2.2.2) :
    (e, kn, c, ps, ls) = k := by
  cases k
  subst e kn c ps ls
  rfl

private theorem keyEnv {a b : EngineKey} (h : a = b) : a.1 = b.1 := congrArg Prod.fst h
private theorem keyKnown {a b : EngineKey} (h : a = b) : a.2.1 = b.2.1 := congrArg (·.2.1) h
private theorem keyContext {a b : EngineKey} (h : a = b) : a.2.2.1 = b.2.2.1 :=
  congrArg (·.2.2.1) h
private theorem keyParams {a b : EngineKey} (h : a = b) : a.2.2.2.1 = b.2.2.2.1 :=
  congrArg (·.2.2.2.1) h
private theorem keyLocals {a b : EngineKey} (h : a = b) : a.2.2.2.2 = b.2.2.2.2 :=
  congrArg (·.2.2.2.2) h

private def keyFrameType (f : Expr) (parameters : Array Bool) : MetaM Expr := do
  withLocalDeclD `key (mkConst ``EngineKey) fun key => do
    forallTelescopeReducing (← inferType f) fun xs result => do
      unless result.isAppOfArity ``Result 1 do
        throwError "expected evaluator result for {f}"
      withLocalDeclD `out result.appArg! fun out => do
        let mut goal ← mkAppM ``KeepsKey.keeps #[key, out]
        for x in xs.reverse do
          let p ← mkAppM ``KeepsKey.keeps #[key, x]
          unless (← whnf p).isConstOf ``True do
            goal ← mkArrow p goal
        if let some captured ← capturedKey xs then
          goal ← mkArrow (← mkEq captured key) goal
        let eq ← mkEq (mkAppN f xs) (← mkAppM ``Result.ok #[out])
        let statement ← mkArrow eq goal
        mkForallFVars (#[key] ++ (physFrameArgs xs parameters).push out) statement

private def fixedKeyMotive (f : Expr) : MetaM Expr := do
  let arity ← forallTelescope (← inferType f) fun xs _ => pure xs.size
  keyFrameType f (Array.replicate arity false)

run_cmd do
  let names ← liftCoreM Layered.Check.EvaluatorFrame.evaluatorComponents
  liftTermElabM do
    EvaluatorFrame.declareFrames `Layered.Stateful.CoreKeyFrames names (fun _ => fixedKeyMotive) EvaluatorFrame.contextualAdm


-- Project conjunctions and tuple equalities from each established frame.
private partial def keyFacts (proof type : Expr) : MetaM (Array (Expr × Expr)) := do
  let type ← if type.isAppOf ``KeepsKey.keeps then whnf type else pure type
  if type.isAppOfArity ``And 2 then
    let l ← keyFacts (mkProj ``And 0 proof) (type.getArg! 0)
    let r ← keyFacts (mkProj ``And 1 proof) (type.getArg! 1)
    return l ++ r
  return #[(proof, type)]

private partial def proveKey (facts : Array (Expr × Expr)) (goal : Expr) : MetaM (Option Expr) :=
  withReducible do
    let goal ← withDefault <| whnf goal
    if goal.isConstOf ``True then return some (mkConst ``True.intro)
    if goal.isAppOfArity ``And 2 then
      let some left ← proveKey facts (goal.getArg! 0) | return none
      let some right ← proveKey facts (goal.getArg! 1) | return none
      return some (← mkAppM ``And.intro #[left, right])
    if let some (proof, _) := facts.find? (fun (_, ty) => ty == goal) then return some proof
    for (proof, type) in facts do
      if (← withDefault <| isDefEq type goal) then return some proof
    if let some (_, _, rhs) := goal.eq? then
      if rhs.isAppOf ``Prod.fst || rhs.isAppOf ``Prod.snd then
        for (proof, type) in facts do
          let some (ty, _, _) := type.eq? | continue
          unless ← withDefault <| isDefEq ty (mkConst ``EngineKey) do continue
          for projection in [``keyEnv, ``keyKnown, ``keyContext, ``keyParams, ``keyLocals] do
            let p ← mkAppM projection #[proof]
            if ← withDefault <| isDefEq (← inferType p) goal then return some p
    if let some (_, lhs, rhs) := goal.eq? then
      if ← isDefEq lhs rhs then return some (← mkEqRefl lhs)
      if lhs.isAppOf ``Prod.mk && (← isDefEq (← inferType lhs) (mkConst ``EngineKey)) then
        let theoremExpr ← mkConstWithFreshMVarLevels ``eq_key
        let (args, _, concl) ← forallMetaTelescope (← inferType theoremExpr)
        if !(← isDefEq concl goal) then return none
        for arg in args[6:].toArray do
          let some p ← proveKey facts (← instantiateMVars (← inferType arg)) | return none
          arg.mvarId!.assign p
        return some (← instantiateMVars (mkAppN theoremExpr args))
    return none

-- Calls may be listed after another call that uses their writeback.
private def establishKeyFacts (proofs : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let mut established := #[]
  let mut pending := proofs
  for _ in [:proofs.size] do
    let mut next := #[]
    for proof in pending do
      let mut applied := proof
      let mut type ← inferType applied
      let mut blocked := false
      while let .forallE _ domain body _ := type do
        unless ← isProp domain do break
        let some arg ← proveKey established domain | do
          blocked := true
          break
        applied := mkApp applied arg
        type := body.instantiate1 arg
      if blocked then
        next := next.push proof
      else
        established := established ++ (← keyFacts applied type)
    if next.isEmpty || next.size == pending.size then break
    pending := next
  return established

private def selectedKeyFrame (frames : Option Expr) (key : Expr)
    (fn : Expr) (args : Array Expr) (localFrames : Array (Expr × Expr)) :
    MetaM (Option (Expr × Array Expr)) := do
  if let some (_, frame) := localFrames.find? fun (loop, _) => loop == fn then
    return some (frame, args)
  let some head := fn.constName? | return none
  if let some h := frames.filter (fun _ => (`Proof.Core).isPrefixOf head) then
    return some (← EvaluatorFrame.getterFrame head h, #[key] ++ args.extract 1 args.size)
  let n := head ++ `key_kept
  if (← getEnv).contains n then
    return some (mkConst n fn.constLevels!, #[key] ++ physFrameArgs args (← physFrameParameters head))
  return none

private theorem keyReturn {α : Type u} [KeepsKey α] {x y : α}
    (k : EngineKey) (h : Result.ok x = Result.ok y) (hx : KeepsKey.keeps k x) :
    KeepsKey.keeps k y := by
  cases Result.ok_injective h
  exact hx

private def projectedKey (call : Ident) (facts : Array Ident) : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let tgt ← goal.getType
  if !tgt.isAppOf ``KeepsKey.keeps then return false
  let ld ← getLocalDeclFromUserName call.getId
  let some (_, lhs, rhs) := ld.type.eq? | return false
  let lhs := keyHeadBeta lhs
  unless lhs.isAppOf ``Result.ok && tgt.appArg! == rhs.appArg! do return false
  let proofs ← facts.mapM fun fact => do
    let d ← getLocalDeclFromUserName fact.getId
    if d.userName.toString.startsWith "joinedKey" then
      return (← EvaluatorFrame.projectJoined ``KeepsKey.keeps d).1
    return d.toExpr
  let established ← establishKeyFacts proofs
  let some proof ← proveKey established (mkApp tgt.appFn! lhs.appArg!) | return false
  let pf := mkAppN (mkConst ``keyReturn lhs.getAppFn.constLevels!)
    #[tgt.getArg! 0, tgt.getArg! 1, lhs.appArg!, rhs.appArg!, tgt.getArg! 2, ld.toExpr, proof]
  goal.assign pf
  replaceMainGoal []
  return true

private def dischargeKey (call : Ident) (facts : Array Ident) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  if ← projectedKey call facts then return
  let atValue ← withMainContext do
    let ld ← getLocalDeclFromUserName call.getId
    let some (_, lhs, rhs) := (← instantiateMVars ld.type).eq? | return false
    let left := keyHeadBeta lhs
    if !left.isAppOf ``Result.ok then return false
    if lhs != left then
      let g ← (← getMainGoal).changeLocalDecl ld.fvarId (← mkEq left rhs)
      replaceMainGoal [g]
    return true
  if atValue then
    let ret := mkIdent (← mkFreshUserName `returnedKey)
    evalTactic (← `(tactic| have $ret:ident := Result.ok_injective $call:ident))
    evalTactic (← `(tactic| try rw [← $ret:ident]))
  if (← getGoals).isEmpty then return
  if ← withMainContext do
    let proofs ← facts.mapM fun fact => return (← getLocalDeclFromUserName fact.getId).toExpr
    let established ← establishKeyFacts proofs
    if let some proof ← proveKey established (← getMainTarget) then
      (← getMainGoal).assign proof
      replaceMainGoal []
      return true
    return false
  then return
  let shapes ← EvaluatorFrame.constructorFacts
  evalTactic (← `(tactic|
    try simp only [KeepsKey.keeps, CapturedKnown.known, engineKey, true_and, and_true, Sum.elim_inl,
      Sum.elim_inr, Prod.fst, Prod.snd, $[$shapes:ident],*] at $[$facts]* ⊢))
  unless (← getGoals).isEmpty do
    withMainContext do
      let proofs ← facts.mapM fun fact => return (← getLocalDeclFromUserName fact.getId).toExpr
      let established ← establishKeyFacts proofs
      if let some proof ← proveKey established (← getMainTarget) then
        closeMainGoal `close_key proof
        return
      let mut names := #[]
      for (proof, type) in established do
        let hypName ← mkFreshUserName `keyPart
        let g ← (← getMainGoal).assert hypName type proof
        let (_, g) ← g.intro1P
        replaceMainGoal [g]
        names := names.push (mkIdent hypName)
      try
        evalTactic (← `(tactic|
          first
          | with_reducible assumption
          | with_reducible rfl
          | solve_by_elim (maxDepth := 5) (transparency := .reducible) only [Eq.refl, True.intro, And.intro, $[$names:ident],*]
          | (repeat' apply And.intro
             all_goals first
             | assumption
             | (rintro ⟨_, _, _, _⟩ held; try dsimp only at held ⊢; assumption))))
        unless (← getGoals).isEmpty do throwError "frame proof left open goals"
      catch _ =>
        let decl ← Term.getDeclName?
        let statements ← proofs.mapM (fun p => do inferType p)
        let established := established.map Prod.snd
        let type ← inferType (← getLocalDeclFromUserName call.getId).toExpr
        let lhs := (type.eq?.map fun (_, lhs, _) => lhs.consumeMData).getD type
        let head := lhs.getAppFn.constName?
        let detail : MessageData := if lhs.approxDepth.toNat < 80 then m!"{lhs}" else m!"large"
        throwError "[{decl}] unclosed key goal {← getMainTarget}, call {head} {detail}, facts {statements}, established {established}"

mutual

private partial def closeKeyCase (call key : Ident) (frames : Option Ident := none)
    (localFrames : Array (Ident × Ident) := #[]) (skip : Array FVarId := #[]) :
    TacticM Unit := do
  let goals ← getGoals
  if goals.isEmpty then return
  let facts ← withMainContext do
    let keyId := key
    let key ← getLocalDeclFromUserName key.getId
    let frameId := frames
    let findLocal := fun id : Ident => do return (← getLocalDeclFromUserName id.getId).toExpr
    let frames ← frames.mapM findLocal
    let localFrames ← localFrames.mapM fun (loop, ih) => do
      return (← findLocal loop, ← findLocal ih)
    let mut facts := #[]
    for ld in ← getLCtx do
      let ty ← instantiateMVars ld.type
      if ty.isAppOf ``KeepsKey.keeps || ld.userName.toString.startsWith "joinedKey" then
        facts := facts.push (mkIdent ld.userName)
        continue
      let some (_, lhs, rhs) := ty.eq? | continue
      if rhs == key.toExpr && lhs.isAppOf ``Prod.mk then
        facts := facts.push (mkIdent ld.userName)
        continue
      if !(rhs.isAppOf ``Result.ok) then continue
      let ident := mkIdent ld.userName
      if lhs.isAppOf ``Result.fail then
        evalTactic (← `(tactic| exact (vis_not_ok $ident:ident).elim))
        return #[]
      if lhs.isAppOf ``Result.div then
        evalTactic (← `(tactic| exact (div_not_ok $ident:ident).elim))
        return #[]
      if skip.contains ld.fvarId then continue
      let fn := lhs.consumeMData.getAppFn
      if let some framesId := frameId then
        if let some callee := fn.constName? then
          if callee == ``nbe.Engine.guarded || callee == ``nbe.Engine.under then
            let cb ← collectKeyCallback keyId ld framesId (callee == ``nbe.Engine.under)
            facts := facts.push cb
            continue
      let some (frame, args) ← selectedKeyFrame frames key.toExpr fn lhs.getAppArgs localFrames | continue
      let proof := mkApp2 (mkAppN frame args) rhs.appArg! ld.toExpr
      let hypName ← mkFreshUserName `keyFrame
      let type ← inferType proof
      let goal ← (← getMainGoal).assert hypName type proof
      let (_, goal) ← goal.intro1P
      replaceMainGoal [goal]
      facts := facts.push (mkIdent hypName)
    pure facts
  dischargeKey call facts

private partial def collectKeyCallback (key : Ident) (call : LocalDecl) (frames : Ident) (under : Bool) :
    TacticM Ident := do
  let lemmaName := if under then `Layered.Stateful.underKeepsKey
    else `Layered.Stateful.guardedKeepsKey
  let callbackName ← mkFreshUserName `keyCallback
  let (next, premise) ← withMainContext do
    let keyValue := (← getLocalDeclFromUserName key.getId).toExpr
    let proof ← mkAppM lemmaName #[keyValue, call.toExpr]
    let (args, _, concl) ← forallMetaBoundedTelescope (← inferType proof) 1
    let g ← (← getMainGoal).assert callbackName concl (mkApp proof args[0]!)
    let (_, g) ← g.intro1P
    pure (g, args[0]!.mvarId!)
  let old ← premise.withContext do return (← getLCtx).getFVarIds
  setGoals [premise]
  let callback := mkIdent `callback
  evalTactic (← `(tactic|
    (intros; name_last $callback:ident; core_opaque (try dsimp only at $callback:ident)
     unwind $callback:ident)))
  for g in ← getGoals do
    setGoals [g]
    closeKeyCase callback key (some frames) #[] old
  setGoals [next]
  pure (mkIdent callbackName)

end

private theorem keyBind {α β : Type} [KeepsKey α] [KeepsKey β] (key : EngineKey)
    {a : Result α} {next : α → Result β} {out : β}
    (call : Aeneas.Std.bind a next = .ok out)
    (bound : ∀ x, a = .ok x → KeepsKey.keeps key x)
    (rest : ∀ x, KeepsKey.keeps key x → next x = .ok out → KeepsKey.keeps key out) :
    KeepsKey.keeps key out := by
  obtain ⟨x, hx, hr⟩ := bind_eq_ok call
  exact rest x (bound x hx) hr

private partial def walkKeyCase (call key : Ident) (frames : Option Ident) (fuel : Nat)
    (localFrames : Array (Ident × Ident) := #[]) : TacticM Unit := do
  if fuel == 0 then throwError "evaluator key frame did not terminate"
  if (← withMainContext do return (← getMainTarget).isAppOf ``And) then
    evalTactic (← `(tactic| constructor))
    let mut remaining := #[]
    for goal in ← getGoals do
      setGoals [goal]
      walkKeyCase call key frames (fuel - 1) localFrames
      remaining := remaining ++ (← getGoals).toArray
    setGoals remaining.toList
    return
  let boundBranch ← withMainContext do
    let ld ← getLocalDeclFromUserName call.getId
    let some (_, lhs, rhs) := (← instantiateMVars ld.type).eq? | return false
    let normalize := fun (e : Expr) =>
      match e.getAppFn.consumeMData with
      | .letE _ _ value body _ => (mkAppN (body.instantiate1 value) e.getAppArgs).headBeta.consumeMData
      | .lam .. => (mkAppN e.getAppFn.consumeMData e.getAppArgs).headBeta.consumeMData
      | _ => e
    let mut lhs' := lhs.consumeMData
    for _ in [:10] do
      let step := normalize lhs'
      if step == lhs' then break
      lhs' := step
    if lhs' != lhs then
      let goal ← (← getMainGoal).changeLocalDecl ld.fvarId (← mkEq lhs' rhs)
      replaceMainGoal [goal]
    let lhs := lhs'
    unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do return false
    let operand := (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
    return operand.isAppOf ``ite || operand.isAppOf ``dite || (← isMatcherApp operand)
  if boundBranch then
    evalTactic (← `(tactic| refine keyBind $key:ident $call:ident ?_ ?_))
    let [bound, rest] ← getGoals | throwError "expected two key frame subgoals"
    setGoals [bound]
    evalTactic (← `(tactic| (clear $call:ident; intro boundValue $call:ident)))
    walkKeyCase call key frames (fuel - 1) localFrames
    let remaining ← getGoals
    setGoals [rest]
    let joined := mkIdent (← mkFreshUserName `joinedKey)
    evalTactic (← `(tactic| (clear $call:ident; intro boundValue $joined:ident $call:ident)))
    walkKeyCase call key frames (fuel - 1) localFrames
    setGoals (remaining ++ (← getGoals))
  else
    let advanced ← EvaluatorFrame.advance call
    if advanced then
      let mut remaining := #[]
      for goal in ← getGoals do
        setGoals [goal]
        walkKeyCase call key frames (fuel - 1) localFrames
        remaining := remaining ++ (← getGoals).toArray
      setGoals remaining.toList
    else
      closeKeyCase call key frames localFrames

elab "walk_core_key " h:ident k:ident f:ident : tactic => walkKeyCase h k (some f) 500

elab "walk_external_key " h:ident k:ident : tactic => walkKeyCase h k none 500

elab "walk_loop_key " h:ident k:ident loop:ident ih:ident : tactic =>
  walkKeyCase h k none 500 #[(loop, ih)]

elab "walk_mutual_key " h:ident k:ident localFrames:ident* : tactic => do
  let xs := localFrames.toList
  let rec pairs : List Ident → TacticM (Array (Ident × Ident))
    | [] => pure #[]
    | loop :: ih :: rest => return #[(loop, ih)] ++ (← pairs rest)
    | _ => throwError "expected a function and its frame"
  walkKeyCase h k none 500 (← pairs xs)

elab "name_key_call " h:ident : tactic => withMainContext do
  let mut found := none
  for ld in ← getLCtx do
    let some (_, _, rhs) := ld.type.eq? | continue
    if rhs.isAppOf ``Result.ok then
      found := some ld.fvarId
  let some f := found | throwError "expected evaluator call"
  replaceMainGoal [← (← getMainGoal).rename f h.getId]

private partial def hasEngine (ty : Expr) : MetaM Bool := do
  let ty ← whnfR ty
  if ty.isConstOf ``nbe.Engine then return true
  if ty.isAppOfArity ``Prod 2 || ty.isAppOfArity ``Sum 2 then
    return (← hasEngine (ty.getArg! 0)) || (← hasEngine (ty.getArg! 1))
  if ty.isForall then
    return (← hasEngine ty.bindingDomain!) ||
      (← withLocalDeclD `x ty.bindingDomain! fun x => hasEngine (ty.bindingBody!.instantiate1 x))
  return false

elab "derive_key_frame " fn:ident : command => do
  let g ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let needsFrame ← liftTermElabM do
    let ty ← inferType (← mkConstWithFreshMVarLevels g)
    forallTelescopeReducing ty fun _ ret => hasEngine ret.appArg!
  unless needsFrame do return
  let frame := mkIdent (g ++ `KeyFrame)
  let theoremName := mkIdent (`_root_ ++ g ++ `key_kept)
  let recursive ← liftTermElabM do
    let levels := (← getConstInfo g).levelParams
    let parameters ← physFrameParameters g
    let pred ← keyFrameType (mkConst g (levels.map mkLevelParam)) parameters
    addDecl (.defnDecl {
      «name» := frame.getId
      levelParams := levels
      type := mkSort .zero
      value := pred
      hints := .regular 0
      safety := .safe })
    Leap.Refinement.Fixpoint.singletonFixpoint (← getEnv) g
  if recursive then
    elabCommand (← `(command|
      theorem $theoremName:ident : $frame := by
        unfold $frame
        intro key
        intro_fixed_phys $fn
        partial_induct $fn
        intro loop ih
        intros
        name_key_call h
        core_opaque (expose_tuple_aliases; walk_loop_key h key loop ih)))
  else
    elabCommand (← `(command|
      theorem $theoremName:ident : $frame := by
        unfold $frame
        intro key
        intros
        name_key_call h
        unfold $fn at h
        core_opaque (expose_tuple_aliases; walk_external_key h key)))

derive_key_frame Kernel.nbe.region.Engine.insert_nat_id
derive_key_frame Kernel.nbe.region.Engine.insert_head
derive_key_frame Kernel.nbe.region.Engine.set_whnf
derive_key_frame Kernel.nbe.region.Engine.set_red
derive_key_frame Kernel.nbe.region.Engine.insert_literal
derive_key_frame Kernel.nbe.region.Engine.insert_subst_id
derive_key_frame Kernel.nbe.region.Engine.insert_var
derive_key_frame Kernel.nbe.region.Engine.insert_sort
derive_key_frame Kernel.nbe.region.Engine.insert_eval_region
derive_key_frame Kernel.nbe.region.Engine.insert_closure
derive_key_frame Kernel.nbe.region.Engine.insert_unfolded
derive_key_frame Kernel.nbe.region.Engine.record_congruence_region
derive_key_frame Kernel.nbe.region.Engine.insert_conv_verdict
derive_key_frame Kernel.nbe.region.Engine.insert_prop
derive_key_frame Kernel.nbe.region.Engine.insert_checked
derive_key_frame Kernel.nbe.region.Engine.insert_type
derive_key_frame Kernel.nbe.region.Engine.insert_infer
derive_key_frame Kernel.nbe.region.Engine.record_expensive_whnf

derive_key_frame Kernel.nbe.reduction.ReductionCheckpoint.restore
derive_key_frame Kernel.nbe.Engine.whnf_walk_loop0
derive_key_frame Kernel.nbe.Engine.whnf_walk_loop1
derive_key_frame Kernel.nbe.Engine.nat_from_whnf_loop1
derive_key_frame Kernel.nbe.Engine.fail
derive_key_frame Kernel.nbe.Engine.heartbeat
derive_key_frame Kernel.nbe.Engine.charge_probe
derive_key_frame Kernel.nbe.Engine.fail_depth_limit
derive_key_frame Kernel.nbe.Engine.level_eq
derive_key_frame Kernel.nbe.Engine.fail_str
derive_key_frame Kernel.nbe.Engine.push
derive_key_frame Kernel.nbe.Engine.nat
derive_key_frame Kernel.nbe.Engine.neutral_apply_head_inner
derive_key_frame Kernel.nbe.Engine.neutral_apply_head_scratch
derive_key_frame Kernel.nbe.Engine.neutral_apply_head
derive_key_frame Kernel.nbe.Engine.neutral_apply_slice_inner
derive_key_frame Kernel.nbe.Engine.neutral_apply_slice_scratch
derive_key_frame Kernel.nbe.Engine.neutral_apply_slice
derive_key_frame Kernel.nbe.Engine.apply_many_loop0_loop0
derive_key_frame Kernel.nbe.diagnostic.Engine.diagnostic'
derive_key_frame Kernel.nbe.Engine.fail_lookup
derive_key_frame Kernel.nbe.Engine.lookup
derive_key_frame Kernel.nbe.Engine.intern_frame_one_inner
derive_key_frame Kernel.nbe.Engine.intern_frame_one_scratch
derive_key_frame Kernel.nbe.Engine.intern_frame_one
derive_key_frame Kernel.nbe.Engine.intern_frame_inner
derive_key_frame Kernel.nbe.Engine.intern_frame_scratch
derive_key_frame Kernel.nbe.Engine.intern_frame
derive_key_frame Kernel.nbe.Engine.prune_pushed
derive_key_frame Kernel.nbe.Engine.extend_inner
derive_key_frame Kernel.nbe.Engine.extend_scratch
derive_key_frame Kernel.nbe.Engine.extend
derive_key_frame Kernel.nbe.Engine.eval_under_args_mut_loop
derive_key_frame Kernel.nbe.Engine.prune
derive_key_frame Kernel.nbe.Engine.masked_key
derive_key_frame Kernel.nbe.Engine.exact_vars
derive_key_frame Kernel.nbe.Engine.complete_env_loop0
derive_key_frame Kernel.nbe.Engine.complete_env
derive_key_frame Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_key_frame Kernel.nbe.Engine.sparse_key_loop1
derive_key_frame Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_key_frame Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_key_frame Kernel.nbe.Engine.sparse_frame
derive_key_frame Kernel.nbe.Engine.prune_sparse_loop0
derive_key_frame Kernel.nbe.Engine.prune_sparse
derive_key_frame Kernel.nbe.Engine.sparse_key
derive_key_frame Kernel.nbe.Engine.fast_key_env_slow
derive_key_frame Kernel.nbe.Engine.fast_key_env_inline
derive_key_frame Kernel.nbe.Engine.neutral_proj
derive_key_frame Kernel.nbe.Engine.unknown_decl
derive_key_frame Kernel.nbe.Engine.decl
derive_key_frame Kernel.nbe.Engine.never_zero
derive_key_frame Kernel.nbe.Engine.projection_error
derive_key_frame Kernel.nbe.Engine.import_level
derive_key_frame Kernel.nbe.Engine.subst_level
derive_key_frame Kernel.nbe.Engine.sort
derive_key_frame Kernel.nbe.Engine.const_levels_loop
derive_key_frame Kernel.nbe.Engine.list
derive_key_frame Kernel.nbe.Engine.const_levels
derive_key_frame Kernel.nbe.Engine.subst_list_loop
derive_key_frame Kernel.nbe.Engine.subst_list
derive_key_frame Kernel.nbe.Engine.check_constant
derive_key_frame Kernel.nbe.Engine.impl.known
derive_key_frame Kernel.nbe.Engine.constant
derive_key_frame Kernel.nbe.Engine.named
derive_key_frame Kernel.nbe.Engine.impl.string_expansion_supported
derive_key_frame Kernel.nbe.Engine.string_type
derive_key_frame Kernel.nbe.Engine.fresh
derive_key_frame Kernel.nbe.diagnostic.Engine.binder_failure
derive_key_frame Kernel.nbe.Engine.closed_loop
derive_key_frame Kernel.nbe.Engine.closed
derive_key_frame Kernel.nbe.diagnostic.Engine.source_binder
derive_key_frame Kernel.nbe.diagnostic.Engine.replace_invalid_proj
derive_key_frame Kernel.nbe.Engine.take_error_if_msg
derive_key_frame Kernel.nbe.Engine.infer_compound_loop1_loop0
derive_key_frame Kernel.nbe.Engine.binds_unused
derive_key_frame Kernel.nbe.Engine.literal
derive_key_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_key_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_key_frame Kernel.nbe.Engine.conv_loop
derive_key_frame Kernel.nbe.Engine.same_closure
derive_key_frame Kernel.nbe.Engine.nat_predecessor
derive_key_frame Kernel.nbe.Engine.levels_eq_loop
derive_key_frame Kernel.nbe.Engine.levels_eq
derive_key_frame Kernel.nbe.Engine.same_head
derive_key_frame Kernel.nbe.Engine.apply_stuck
derive_key_frame Kernel.nbe.Engine.check_proj_opaque
derive_key_frame Kernel.nbe.Engine.same_opaque_atom_loop
derive_key_frame Kernel.nbe.Engine.same_opaque_atom
derive_key_frame Kernel.nbe.Engine.neutral_apply
derive_key_frame Kernel.nbe.Engine.nat_constructor
derive_key_frame Kernel.nbe.Engine.value_type_expected
derive_key_frame Kernel.nbe.Engine.subst_root
derive_key_frame Kernel.nbe.Engine.string_parts
derive_key_frame Kernel.nbe.Engine.absent_arguments
derive_key_frame Kernel.nbe.Engine.absent_pair_loop
derive_key_frame Kernel.nbe.Engine.absent_pair
derive_key_frame Kernel.nbe.Engine.congruent_chain_loop0_loop0
derive_key_frame Kernel.nbe.Engine.congruent_chain_loop0
derive_key_frame Kernel.nbe.Engine.congruent_chain
derive_key_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_key_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_key_frame Kernel.nbe.Engine.pi_uses_binder
derive_key_frame Kernel.nbe.Engine.eval_const_head
derive_key_frame Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_key_frame Kernel.nbe.Engine.major_function_expected
derive_key_frame Kernel.nbe.Engine.native_count
derive_key_frame Kernel.nbe.Engine.oversized_nat
derive_key_frame Kernel.nbe.Engine.finish_increment_pending_loop
derive_key_frame Kernel.nbe.Engine.finish_increment_pending
derive_key_frame Kernel.nbe.Engine.take_failure

derive_key_frame Kernel.nbe.region.Engine.truncate_to_frame
derive_key_frame Kernel.nbe.region.Engine.exit_conv_region_loop
derive_key_frame Kernel.nbe.region.Engine.exit_conv_region
derive_key_frame Kernel.nbe.region.Engine.stamp_region_whnf_on_exit
derive_key_frame Kernel.nbe.region.Engine.set_domain
derive_key_frame Kernel.nbe.region.Engine.reinstall_plan_loop0_loop0
derive_key_frame Kernel.nbe.region.Engine.reinstall_plan_loop0
derive_key_frame Kernel.nbe.region.Engine.reinstall_plan_loop1
derive_key_frame Kernel.nbe.region.Engine.reinstall_plan
derive_key_frame Kernel.nbe.region.Engine.transfer_region_loop3
derive_key_frame Kernel.nbe.region.Engine.transfer_region_loop4
derive_key_frame Kernel.nbe.region.Engine.transfer_region
derive_key_frame Kernel.nbe.region.Engine.exit_whnf_region_loop0
derive_key_frame Kernel.nbe.region.Engine.exit_whnf_region_loop1
derive_key_frame Kernel.nbe.region.Engine.exit_whnf_region
derive_key_frame Kernel.nbe.region.Engine.checkpoint_region
derive_key_frame Kernel.nbe.region.Engine.open_region
derive_key_frame Kernel.nbe.region.Engine.maybe_open_region
derive_key_frame Kernel.nbe.Engine.whnf_walk_inner_loop0_loop0
derive_key_frame Kernel.nbe.Engine.conv_inner_loop0_loop0

theorem guardedKeepsKey {α β : Type}
    {f : core.ops.function.FnOnce β nbe.Engine (core.result.Result α nbe.Fail × nbe.Engine)}
    {en : nbe.Engine} {action : β} {out : core.result.Result α nbe.Fail × nbe.Engine}
    (key : EngineKey) (h : nbe.Engine.guarded f en action = .ok out)
    (keep : ∀ (input : nbe.Engine) output, KeepsKey.keeps key input →
      f.call_once action input = .ok output → KeepsKey.keeps key output)
    (hen : KeepsKey.keeps key en) : KeepsKey.keeps key out := by
  unfold nbe.Engine.guarded at h
  simp only [lift, bind_ok] at h
  split at h
  · peel h as ⟨failed, hfail⟩
    obtain ⟨f, out⟩ := failed
    cases Result.ok_injective h
    exact ⟨trivial, (nbe.Engine.fail_depth_limit.key_kept key _ _ hfail hen).2⟩
  · peel h as ⟨called, hcall⟩
    obtain ⟨r, out⟩ := called
    have hc := keep { en with depth := en.depth.wrapping_add 1#u32 } (r, out) hen hcall
    cases Result.ok_injective h
    exact ⟨trivial, hc.2⟩

theorem underKeepsKey {α β : Type}
    {f : core.ops.function.FnOnce β (nbe.Engine × nbe.V) (core.result.Result α nbe.Fail × nbe.Engine)}
    {en : nbe.Engine} {action : β} {dom : nbe.V} {out : core.result.Result α nbe.Fail × nbe.Engine}
    (key : EngineKey) (h : nbe.Engine.under f en dom action = .ok out)
    (keep : ∀ (input : nbe.Engine) (x : nbe.V) output, KeepsKey.keeps key input →
      f.call_once action (input, x) = .ok output → KeepsKey.keeps key output)
    (hen : KeepsKey.keeps key en) : KeepsKey.keeps key out := by
  unfold nbe.Engine.under at h
  peel h as ⟨made, hmake⟩
  obtain ⟨x, en'⟩ := made
  have hf := nbe.Engine.fresh.key_kept key _ _ _ _ hmake hen
  peel h as ⟨called, hcall⟩
  obtain ⟨r, en''⟩ := called
  have hc := keep { en' with d := en'.d.wrapping_add 1#u32 } x (r, en'') hf.2 hcall
  peel h as ⟨b, hb⟩
  peel h as ⟨branch, hbranch⟩
  · peel h as ⟨failed, hfail⟩
    obtain ⟨f, output⟩ := failed
    cases Result.ok_injective h
    exact ⟨trivial, (nbe.diagnostic.Engine.binder_failure.key_kept key _ _ _ hfail hc.2).2⟩
  · cases Result.ok_injective h
    exact ⟨trivial, hc.2⟩


@[noinline] private def addCoreKeyFrame (root : Name) : TermElabM Unit :=
  withLocalDeclD `fs (mkConst ``Proof.Core.Functions) fun fs => do
    let value ← mkLambdaFVars #[fs] (← fixedKeyMotive (mkApp (mkConst root) fs))
    addDecl (.defnDecl {
      «name» := root ++ `key_frame
      levelParams := []
      type := ← inferType value
      value := value
      hints := .regular 0
      safety := .safe })

elab "derive_core_key_step " getter:ident : command => do
  let root ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo getter)
  let frameName := root ++ `key_frame
  liftTermElabM (addCoreKeyFrame root)
  let frame := mkIdent frameName
  let body := mkIdent (root ++ `body)
  let eqBody := mkIdent (root ++ `eq_body)
  let step := mkIdent (`_root_ ++ root ++ `key_step)
  elabCommand (← `(command|
    theorem $step:ident {fs : Proof.Core.Functions} (frames : CoreKeyFrames fs) :
        $frame (Proof.Core.body fs) := by
      unfold $frame
      intro key
      intros
      name_key_call h
      rw [$eqBody:term] at h
      core_opaque (try dsimp only [$body:term] at h)
      core_opaque (expose_tuple_aliases; walk_core_key h key frames)))


run_cmd do
  let components ← liftTermElabM Layered.Check.EvaluatorFrame.evaluatorComponents
  for component in components do
    let getter := mkIdent component
    elabCommand (← `(command| derive_core_key_step $getter:ident))

elab "assemble_key_frames " frames:ident : tactic => do
  Layered.Check.EvaluatorFrame.assemble (← Layered.Check.EvaluatorFrame.evaluatorComponents) `key_step frames

theorem evaluator_keeps_key : CoreKeyFrames Proof.Core.functions := by
  apply Proof.Core.induct CoreKeyFrames CoreKeyFrames.admissible
  intro fs frames
  unfold CoreKeyFrames
  assemble_key_frames frames

elab "key_from_core " getter:ident : tactic => withMainContext do
  let component ← realizeGlobalConstNoOverloadWithInfo getter
  let components ← Layered.Check.EvaluatorFrame.evaluatorComponents
  let some index := components.idxOf? component | throwError "expected evaluator component"
  closeMainGoal `key_from_core
    (Layered.Check.EvaluatorFrame.frameProjection index components.size (mkConst ``evaluator_keeps_key))

elab "derive_core_key_frame " fn:ident : command => do
  let source := fn.getId
  let getter := mkIdent (`Proof.Core ++ source.replacePrefix `Kernel.nbe.Engine .anonymous)
  let equation := mkIdent (getter.getId ++ `eq_functions)
  let frame := mkIdent (source ++ `KeyFrame)
  let theoremName := mkIdent (`_root_ ++ source ++ `key_kept)
  liftTermElabM do
    let predicate ← fixedKeyMotive (mkConst source)
    addDecl (.defnDecl {
      «name» := frame.getId
      levelParams := []
      type := mkSort .zero
      value := predicate
      hints := .regular 0
      safety := .safe })
  elabCommand (← `(command|
    theorem $theoremName:ident : $frame := by
      unfold $frame
      rw [← $equation]
      key_from_core $getter))

derive_core_key_frame Kernel.nbe.Engine.eval
derive_core_key_frame Kernel.nbe.Engine.infer
derive_core_key_frame Kernel.nbe.Engine.whnf
derive_core_key_frame Kernel.nbe.Engine.conv_types
derive_core_key_frame Kernel.nbe.Engine.conv
derive_core_key_frame Kernel.nbe.Engine.step
derive_core_key_frame Kernel.nbe.Engine.static_proof
derive_core_key_frame Kernel.nbe.Engine.infer_for_conv
derive_key_frame Kernel.nbe.Engine.conv_entry_loop
derive_key_frame Kernel.nbe.Engine.conv_entry
derive_core_key_frame Kernel.nbe.Engine.sort_level
derive_core_key_frame Kernel.nbe.Engine.apply
derive_core_key_frame Kernel.nbe.Engine.apply_spine
derive_core_key_frame Kernel.nbe.Engine.instantiate
derive_core_key_frame Kernel.nbe.Engine.source_sort_level
derive_core_key_frame Kernel.nbe.Engine.ty_value
derive_core_key_frame Kernel.nbe.Engine.lam_domain

derive_key_frame Kernel.nbe.Engine.check_value_binders_loop0_loop0
derive_key_frame Kernel.nbe.Engine.check_value_binders_loop0
derive_key_frame Kernel.nbe.Engine.check_value_binders
derive_key_frame Kernel.nbe.Engine.check_value
derive_key_frame Kernel.nbe.Engine.check_telescope_inner_loop0_loop0
derive_key_frame Kernel.nbe.Engine.check_telescope_inner_loop0
derive_key_frame Kernel.nbe.Engine.check_telescope_inner
derive_key_frame Kernel.nbe.Engine.check_telescope

derive_key_frame Kernel.nbe.Engine.export_level
derive_key_frame Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0

private abbrev QuoteKeyOut := core.result.Result U32 nbe.Fail × nbe.Engine
private abbrev QuoteKeyLoopOut := (nbe.Engine × U32) ⊕ QuoteKeyOut

private def quoteKeyFrame (key : EngineKey) (f : nbe.Engine → nbe.V → Result QuoteKeyOut) :=
  ∀ en v out, f en v = .ok out → KeepsKey.keeps key en → KeepsKey.keeps key out

theorem _root_.Kernel.nbe.Engine.quote.key_kept (key : EngineKey) :
    quoteKeyFrame key nbe.Engine.quote := by
  let Q := quoteKeyFrame key
  let C := fun (f : nbe.Engine.quote.closure → nbe.Engine → Result QuoteKeyOut) =>
    ∀ v en out, f v en = .ok out → KeepsKey.keeps key en → KeepsKey.keeps key out
  let B := fun (f : nbe.Engine → nbe.V → nbe.V → Result QuoteKeyOut) =>
    ∀ en v x out, f en v x = .ok out → KeepsKey.keeps key en → KeepsKey.keeps key out
  let L := fun (f : core.ops.range.Range Usize → nbe.Engine → U32 → U32 → Result QuoteKeyLoopOut) =>
    ∀ iter en e start out, f iter en e start = .ok out →
      KeepsKey.keeps key en → KeepsKey.keeps key out
  refine nbe.Engine.quote.fixpoint_induct Q C B L
    (by unfold Q quoteKeyFrame; admissible_call_eq_ok) (by unfold C; admissible_call_eq_ok)
    (by unfold B; admissible_call_eq_ok) (by unfold L; admissible_call_eq_ok) ?_ ?_ ?_ ?_
  · intro call ih en v out h hen
    exact guardedKeepsKey key h (fun input output hint hr => ih v input output hr hint) hen
  · intro quote body loop ihQuote ihBody ihLoop v en out h hen
    walk_mutual_key h key quote ihQuote body ihBody loop ihLoop
  · intro quote ih en v x out h hen
    walk_mutual_key h key quote ih
  · intro quote loop ihQuote ihLoop iter en e start out h hen
    walk_mutual_key h key quote ihQuote loop ihLoop

derive_key_frame Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0
derive_key_frame Kernel.nbe.diagnostic.diagnostic_expr_loop0
derive_key_frame Kernel.nbe.diagnostic.diagnostic_expr
derive_key_frame Kernel.nbe.diagnostic.diagnostic_term
derive_key_frame Kernel.nbe.diagnostic.build_diagnostic
derive_key_frame Kernel.nbe.diagnostic.Engine.restore_diagnostic_state
derive_key_frame Kernel.nbe.diagnostic.exception_loop0_loop0
derive_key_frame Kernel.nbe.diagnostic.exception_loop0
derive_key_frame Kernel.nbe.diagnostic.exception

end Layered.Stateful
