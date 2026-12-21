import Layered.Check.VerifierFrameCore

/-!
# Frames of the verifier's primitive builders, and the tactic that composes them

`VF.f` is the frame of `native.Verifier.f`: from the verifier state of its input and live handle
arguments, a returning call is a `Step` to its output. A builder keeps the state and returns a live
handle; a schema check keeps the state when it succeeds.

`vrun` proves the frame of a method body bind by bind: it applies the `VF` lemma of each verifier
method called, lifts the live handles along the step, and splits on the matches in between. In a
loop body proved by `partial_induct`, a call of the recursion `rec` takes its frame from `ih`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Every handle of an array is live. -/
def LiveArr {n : Usize} (v : native.Verifier) (a : Array U32 n) : Prop := ∀ x ∈ a.val, Live v x

/-- The domain handle of every binder of a context array is live. -/
def LiveCtx {n : Usize} (v : native.Verifier) (a : Array (U32 × U32) n) : Prop :=
  ∀ p ∈ a.val, Live v p.2

theorem LiveArr.lift {n : Usize} {v w : native.Verifier} {a : Array U32 n} (h : LiveArr v a)
    (g : Step v w) : LiveArr w a := fun x hx => (h x hx).lift g

theorem LiveCtx.lift {n : Usize} {v w : native.Verifier} {a : Array (U32 × U32) n} (h : LiveCtx v a)
    (g : Step v w) : LiveCtx w a := fun p hp => (h p hp).lift g

theorem array_index_mem {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = Result.ok x) : x ∈ a.val := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    cases Result.ok_injective h
    rw [Array.getElem?_Usize_eq] at hy
    exact List.mem_of_getElem? hy

theorem LiveArr.index {n : Usize} {v : native.Verifier} {a : Array U32 n} {i : Usize} {x : U32}
    (h : LiveArr v a) (call : Array.index_usize a i = Result.ok x) : Live v x := h x (array_index_mem call)

theorem LiveCtx.index {n : Usize} {v : native.Verifier} {a : Array (U32 × U32) n} {i : Usize}
    {x : U32 × U32} (h : LiveCtx v a) (call : Array.index_usize a i = Result.ok x) : Live v x.2 :=
  h x (array_index_mem call)

/-! ### Tactics for live handles

The tactics name the hypotheses they work with (`h`, `call`, `hv`, `g0`, `P`), so their quotations
are unhygienic. -/

set_option hygiene false

/-- A live handle argument. -/
macro "vlive" : tactic => `(tactic| first | assumption | (dsimp only; assumption))

/-- Every handle of a literal slice or of a live array is live. -/
macro "vlive_slice" : tactic => `(tactic| first
  | assumption
  | (intro a ha
     simp only [Array.to_slice, Slice.from_val, Array.make_val, Std.Array.empty, List.mem_cons,
       List.not_mem_nil, or_false] at ha
     repeat' (rcases ha with rfl | ha)
     all_goals first | assumption | (dsimp only; assumption))
  | (intro a ha
     simp only [Array.to_slice, Slice.from_val] at ha
     first
       | exact (by assumption : LiveArr _ _) a ha
       | exact (by assumption : LiveCtx _ _) a ha))

/-- Every handle of a literal array, or a live array. -/
macro "vlive_arr" : tactic => `(tactic| first
  | assumption
  | (first | unfold LiveArr | unfold LiveCtx
     intro a ha
     simp only [Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at ha
     repeat' (rcases ha with rfl | ha)
     all_goals first | assumption | (dsimp only; assumption)))

section
open Lean Meta Elab Tactic Command

/-- Lift every live handle of the step's source to its target. -/
elab "vlift " g:ident : tactic => withMainContext do
  let some gd := (← getLCtx).findFromUserName? g.getId | throwError "vlift: no step {g}"
  let gty ← instantiateMVars gd.type
  let some v := gty.getAppArgs[0]? | throwError "vlift: not a step"
  let mut goal ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (lift, idx) :=
        if ty.isAppOfArity ``Layered.Check.Live 2 then some (``Layered.Check.Live.lift, 0)
        else if ty.isAppOfArity ``Layered.Check.LiveArr 3 then some (``Layered.Check.LiveArr.lift, 1)
        else if ty.isAppOfArity ``Layered.Check.LiveCtx 3 then some (``Layered.Check.LiveCtx.lift, 1)
        else if ty.isAppOfArity ``Layered.Check.EnvAt 3 then some (``Layered.Check.EnvAt.lift, 2)
        else none | continue
    do
      if ← isDefEq ty.getAppArgs[idx]! v then
        let pf ← mkAppM lift #[d.toExpr, gd.toExpr]
        let pty ← inferType pf
        let g2 ← goal.assert (← mkFreshUserName `live) pty pf
        let (_, g3) ← g2.intro1P
        goal ← g3.tryClear d.fvarId
  replaceMainGoal [goal]

/-- Split every conjunction among the hypotheses. -/
elab "vsplitAnds" : tactic => do
  replaceMainGoal [← (← getMainGoal).casesAnd]

/-- Split a conjunction `P`, keeping the name `P` for its last part. -/
partial def vsplitP : TacticM Unit := withMainContext do
  let some pd := (← getLCtx).findFromUserName? `P | return
  unless (← instantiateMVars pd.type).isAppOfArity ``And 2 do return
  let l := mkIdent (← mkFreshUserName `live)
  evalTactic (← `(tactic| obtain ⟨$l, P⟩ := P))
  vsplitP

/-- Take apart the product-typed variables a match or a pattern `let` (`uncurry`) of `h` scrutinises. -/
def vcasesDiscrs : TacticM Bool := withMainContext do
  let some hd := (← getLCtx).findFromUserName? `h | return false
  let ty ← instantiateMVars hd.type
  let some (_, lhs, _) := ty.eq? | return false
  let some fn := lhs.getAppFn.constName? | return false
  let args := lhs.getAppArgs
  let discrs ← match ← getMatcherInfo? fn with
    | some info => pure (args.extract info.getFirstDiscrPos (info.getFirstDiscrPos + info.numDiscrs))
    | none =>
      if fn.getString! == "uncurry" then
        try
          evalTactic (← `(tactic| simp only [uncurry_apply_pair] at h))
          return true
        catch _ => pure args
      else return false
  let mut fvs : Array FVarId := #[]
  for d in discrs do
    for fv in (collectFVars {} (← instantiateMVars d)).fvarIds do
      if (← whnfR (← inferType (.fvar fv))).isAppOf ``Prod then fvs := fvs.push fv
  let some fv := fvs[0]? | return false
  let gs ← (← getMainGoal).cases fv
  replaceMainGoal (gs.map (·.mvarId)).toList
  evalTactic (← `(tactic| (try simp only [uncurry_apply_pair] at h); try dsimp only at h))
  return true

/-- The frame lemma of a verifier method. -/
def vframeLemma (fn : Name) : Option Name :=
  if [`native.Verifier.bool_type, `native.Verifier.fix, `native.Verifier.fuel,
      `native.Verifier.logic, `Kernel.native.Verifier.bool_type, `Kernel.native.Verifier.fix,
      `Kernel.native.Verifier.fuel, `Kernel.native.Verifier.logic].contains fn then none
  else if (`native.Verifier).isPrefixOf fn then
    some (fn.replacePrefix `native.Verifier `Layered.Check.VF)
  else if (`Kernel.native.Verifier).isPrefixOf fn then
    some (fn.replacePrefix `Kernel.native.Verifier `Layered.Check.VF)
  else none

/-- Take apart a returned tuple. -/
partial def vsplitResult : TacticM Unit := withMainContext do
  let some rd := (← getLCtx).findFromUserName? `_r | return
  let ty ← whnfR (← instantiateMVars rd.type)
  if ty.isAppOf ``Prod then
    evalTactic (← `(tactic| rcases _r with ⟨_r1, _r2⟩))

/-- Apply the frame of the verifier method `call` returned from, and carry the step. -/
def vcall : TacticM Unit := withMainContext do
  let some cd := (← getLCtx).findFromUserName? `call | throwError "vcall: no call"
  let cty ← instantiateMVars cd.type
  let some (_, lhs, _) := cty.eq? | throwError "vcall: not an equation"
  let some fn := lhs.getAppFn.constName? | return
  if let some lem := (if (← isMatcher fn) then none else vframeLemma fn) then
    unless (← getEnv).contains lem do throwError "vcall: no frame lemma {lem}"
    let lemId := mkIdent lem
    let some xd := (← getLCtx).findFromUserName? `_x | throwError "vcall: no result"
    if (← whnfR (← instantiateMVars xd.type)).isAppOf ``Sum then
      evalTactic (← `(tactic| (
        have P := $lemId hv call
        clear call
        rcases _x with ⟨_r, _w⟩ | _w <;> first
          | (obtain ⟨g, P⟩ := P.1 _ rfl
             dsimp only at g P
             vlift g
             have g0 := g0.trans g
             try dsimp only at h
             clear g)
          | (obtain ⟨g, hv⟩ := P.2 _ rfl
             vlift g
             have g0 := g0.trans g
             try dsimp only at h
             clear g P))))
      return
    evalTactic (← `(tactic| (
      rcases _x with ⟨_r, _w⟩
      obtain ⟨g, P⟩ := $lemId hv call
      try obtain ⟨hv, P⟩ := P)))
    vsplitP
    evalTactic (← `(tactic| (
      vlift g
      have g0 := g0.trans g)))
    vsplitResult
    evalTactic (← `(tactic| (
      try dsimp only at P
      try simp only [uncurry_apply_pair] at h
      try dsimp only at h
      clear call g)))
  else if fn == ``Kernel.term.Terms.node then
    evalTactic (← `(tactic| (
      rcases _x with ⟨_r, _t⟩
      obtain ⟨g, hv, P⟩ := Layered.Check.VF.lam_node hv call
      vlift g
      have g0 := g0.trans g
      try simp only [uncurry_apply_pair] at h
      try dsimp only at h
      clear call g)))
  else if fn == ``Kernel.native.fix_functional then
    evalTactic (← `(tactic| (have P := Layered.Check.VF.fix_functional_live hv (by assumption) call; clear call)))
  else if fn == ``Kernel.native.bitwise_function then
    evalTactic (← `(tactic| (have P := Layered.Check.VF.bitwise_function_live hv (by assumption) call; clear call)))
  else if fn == ``Aeneas.Std.lift then
    evalTactic (← `(tactic| (simp only [lift] at call; cases Result.ok_injective call; try dsimp only at h)))
  else
    if fn == ``Aeneas.Std.Array.index_usize then
      evalTactic (← `(tactic| first
        | have hix := LiveArr.index (by assumption) call
        | have hix := LiveCtx.index (by assumption) call
        | skip))
    withMainContext do
      let some xd := (← getLCtx).findFromUserName? `_x | return
      let ty ← whnfR (← instantiateMVars xd.type)
      if ty.isAppOf ``Prod then
        evalTactic (← `(tactic| (
          rcases _x with ⟨_a, _b⟩
          try dsimp only at hix
          try simp only [uncurry_apply_pair] at h
          try dsimp only at h)))

/-- The frame of a tail call. -/
def vtail (fn : Name) : TacticM Unit := do
  let some lem := vframeLemma fn | throwError "vrun: no frame for {fn}"
  unless (← getEnv).contains lem do throwError "vrun: no frame lemma {lem}"
  let lemId := mkIdent lem
  evalTactic (← `(tactic| (
    obtain ⟨g, P⟩ := $lemId hv h
    exact ⟨g0.trans g, P⟩)))

/-- A loop's recursive call `rec`, from the induction hypothesis `ih`. -/
def vrecTail : TacticM Unit := withMainContext do
  let some ihd := (← getLCtx).findFromUserName? `ih | throwError "vrun: no ih"
  let (n, m) ← forallTelescopeReducing (← instantiateMVars ihd.type) fun xs _ => do
    for i in [:xs.size] do
      if (← inferType xs[i]!).isEq then return (i, xs.size - i - 2)
    throwError "vrun: ih has no call"
  let holes ← (List.replicate n 0).toArray.mapM fun _ => `(_)
  let lives ← (List.replicate m 0).toArray.mapM fun _ =>
    `(by first | vlive | vlive_arr | vlive_slice)
  evalTactic (← `(tactic| exact LoopPost.pre g0 (ih $holes* h hv $lives*)))

/-- The output facts of a frame. -/
syntax "vout" : tactic
macro_rules
  | `(tactic| vout) => `(tactic| first
    | trivial
    | vlive
    | vlive_arr
    | (intro x hc; cases hc <;> (try dsimp only) <;> vout)
    | (refine ⟨?_, ?_⟩ <;> (try dsimp only) <;> vout))

/-- Close a returning `ok`. -/
macro "vfinish" : tactic => `(tactic| (
  have hres := Result.ok_injective h
  simp only [Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl⟩ := hres
  refine ⟨g0, ?_⟩
  first
    | exact fun _ => hv
    | (intro hc; cases hc; done)
    | (intro x hc; cases hc <;> exact hv)
    | exact P
    | (refine ⟨hv, ?_⟩; vout)))

/-- Close a loop body's returning `ok`. -/
macro "vloopfinish" : tactic => `(tactic| (
  unfold LoopPost
  cases Result.ok_injective h
  refine ⟨?_, ?_⟩ <;> intro q hq <;> cases hq <;> (try dsimp only) <;> refine ⟨g0, ?_⟩ <;>
    first | exact hv | exact fun _ => hv | (intro hc; cases hc; done) | exact P))

/-- After a split on the result of a check or an optional builder, take what its frame gives:
specialise every fact `∀ y, a = some y → C` or `a = some () → C` whose `a` has become a `some`,
naming a verifier state `hv`. -/
elab "vsome" : tactic => withMainContext do
  let mut goal ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isForall do continue
    let found ← withNewMCtxDepth (allowLevelAssignments := true) do
      let (ms, _, body) ← forallMetaTelescope ty
      unless ms.size == 1 || ms.size == 2 do return none
      let some (_, a, b) := (← inferType ms.back!).eq? | return none
      unless b.isAppOf ``Option.some do return none
      unless ← isDefEq a b do return none
      ms.back!.mvarId!.assign (← mkEqRefl a)
      let pf ← instantiateMVars (mkAppN d.toExpr ms)
      let body ← instantiateMVars body
      if pf.hasExprMVar || body.hasExprMVar then return none
      return some (pf, body)
    let some (pf, body) := found | continue
    let isState := body.isAppOf ``Layered.Check.VS
    let fresh ← mkFreshUserName (Name.mkSimple "live")
    let g2 ← goal.assert (if isState then Name.mkSimple "hv" else fresh) body pf
    let (_, g3) ← g2.intro1P
    goal ← g3.tryClear d.fvarId
  replaceMainGoal [← goal.casesAnd]

partial def vrunCore (advance : TacticM Bool := pure true) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  unless ← advance do return
  let done ← withMainContext do
    let some hd := (← getLCtx).findFromUserName? `h | throwError "vrun: no h"
    let ty ← instantiateMVars hd.type
    let some (_, lhs, _) := ty.eq? | throwError "vrun: h is not an equation"
    let lhs ← instantiateMVars lhs
    if lhs.isAppOf ``Aeneas.Std.Result.ok then
      evalTactic (← `(tactic| first | vloopfinish | vfinish))
      return true
    if let .fvar fv := lhs.getAppFn then
      if (← fv.getUserName) == `rec then
        vrecTail
        return true
    let x? := if lhs.isAppOfArity ``Bind.bind 6 then some lhs.getAppArgs[4]!
      else if lhs.isAppOfArity ``Aeneas.Std.bind 4 then some lhs.getAppArgs[2]! else none
    if let some x := x? then
      if x.isAppOf ``Bind.bind || x.isAppOf ``Aeneas.Std.bind then
        evalTactic (← `(tactic| first | rw [Aeneas.Std.bind_assoc] at h | rw [bind_assoc_eq] at h))
        return false
      if x.isAppOf ``Aeneas.Std.Result.ok then
        evalTactic (← `(tactic| (first | rw [Aeneas.Std.bind_ok] at h | rw [bind_tc_ok] at h); try dsimp only at h))
        return false
      let isMatch ← match x.getAppFn.constName? with
        | some n => isMatcher n
        | none => pure false
      if isMatch || x.isAppOf ``ite || x.isAppOf ``dite then
        evalTactic (← `(tactic| split at h))
        return false
    if lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind then
      evalTactic (← `(tactic| obtain ⟨_x, call, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h))
      vcall
      return false
    if let some fn := lhs.getAppFn.constName? then
      if (vframeLemma fn).isSome && !(← isMatcher fn) then
        vtail fn
        return true
    if ← vcasesDiscrs then return false
    evalTactic (← `(tactic| split at h))
    return false
  unless done do
    let gs ← getGoals
    let mut rest := []
    for gl in gs do
      setGoals [gl]
      evalTactic (← `(tactic| vsome))
      vrunCore advance
      rest := rest ++ (← getGoals)
    setGoals rest

/-- Prove the frame of a method body in `h`, from the state `hv` and the step `g0` so far. -/
elab "vrun" : tactic => vrunCore

/-- Start a frame proof on the body of `f` in `call`. -/
macro "vstart " f:ident : tactic => `(tactic| (
  unfold $f:ident at call
  have g0 := Step.refl hv
  have h := call
  clear call))

private def verifierFramePartName (env : Environment) (decl : Name) (part : Nat) : Name :=
  mkPrivateName env (.num (decl ++ `framePart) part)

/-- Advance each pending verifier proof until its segment ends, then abstract the open goals. -/
private def verifierFrameSegment (run : TacticM Bool → TacticM Unit) (goal : MVarId) (steps : Option (IO.Ref Nat))
    (pending : IO.Ref (Array (Expr × Expr))) (setup : TacticM Unit := pure ()) : TermElabM Unit := do
  let rest ← Tactic.run goal do withoutRecover do
    setup
    run do
      let some steps := steps | return true
      let remaining ← steps.get
      if remaining == 0 then return false
      steps.set (remaining - 1)
      return true
  for premise in rest do
    premise.withContext do
      let lctx ← getLCtx
      let target ← instantiateMVars (← premise.getType)
      let named := #[`h, `hv, `g0, `P, `ih, `rec].filterMap fun n => lctx.findFromUserName? n
      let mut needed := named.foldl (fun deps d => collectFVars deps d.toExpr) (collectFVars {} target)
      for id in lctx.getFVarIds.reverse do
        let d := lctx.get! id
        let ty := (← instantiateMVars d.type).consumeMData
        -- The current run equation, state and step are roots above. Keep shadowed versions
        -- only when another premise depends on them, since each equation carries a whole suffix.
        let state := [`h, `hv, `g0].contains d.userName
        if needed.fvarSet.contains id || (!state && (← isProp ty)) then
          needed := collectFVars (collectFVars needed d.toExpr) ty
          if let some value := d.value? then needed := collectFVars needed value
      let args := lctx.getFVarIds.filter (needed.fvarSet.contains ·)
      let ty ← instantiateMVars (← mkForallFVars (args.map mkFVar) target)
      let hole := mkFVar (← mkFreshFVarId)
      pending.modify (·.push (hole, ty))
      premise.assign (mkAppN hole (args.filterMap fun id =>
        if (lctx.get! id).isLet then none else some (mkFVar id)))

private def verifierFrameParts (decl : Name) : TermElabM ((Nat → Name) × Nat) := do
  let env ← getEnv
  let partName := verifierFramePartName env ((← getCurrNamespace) ++ decl)
  let mut part := 0
  while env.contains (partName part) do
    part := part + 1
  return (partName, part)

private def proveVerifierFramePremise (run : TacticM Bool → TacticM Unit) (premise : Expr) (remaining : Option (IO.Ref Nat))
    (pending : IO.Ref (Array (Expr × Expr))) : TermElabM Expr := do
  let p ← mkFreshExprMVar premise
  let (_, goal) ← p.mvarId!.introNP premise.getForallArity
  verifierFrameSegment run goal remaining pending
  return p

private def resumeVerifierFrame (run : TacticM Bool → TacticM Unit) (prev : Name) (remaining : Option (IO.Ref Nat))
    (pending : IO.Ref (Array (Expr × Expr))) : TermElabM (Expr × Expr) := do
  let mut ty := (← getConstInfo prev).type
  let mut proof := mkConst prev
  while ty.isForall && ty.bindingName! == `continuation do
    let premise := ty.bindingDomain!
    let arg ← if let some remaining := remaining then
      if (← remaining.get) == 0 then do
        let hole := mkFVar (← mkFreshFVarId)
        pending.modify (·.push (hole, premise))
        pure hole
      else
        proveVerifierFramePremise run premise (some remaining) pending
    else
      proveVerifierFramePremise run premise none pending
    proof := mkApp proof arg
    ty := ty.bindingBody!
  return (ty, ← instantiateMVars proof)

/-- Check and save one segment of a verifier frame traversal. -/
def addVerifierFramePart (run : TacticM Bool → TacticM Unit) (decl : Name) (steps : Nat)
    (initial : Option (TSyntax `term × (MVarId → TacticM Unit))) : TermElabM Unit := do
  if steps == 0 && initial.isNone then
    throwError "verifier frame segments must advance at least one step"
  let (partName, part) ← verifierFrameParts decl
  let remaining ← some <$> IO.mkRef steps
  let pending ← IO.mkRef #[]
  let (target, proof) ← match initial with
    | some (syntaxType, setup) =>
      if part != 0 then throwError "verifier frame already started"
      let ty ← Term.elabTermEnsuringType syntaxType (mkSort .zero)
      Term.synthesizeSyntheticMVarsNoPostponing
      let ty ← instantiateMVars ty
      if ty.isForall && ty.bindingName! == `continuation then
        throwError "verifier frame target cannot begin with a binder named continuation"
      let p ← mkFreshExprMVar ty
      verifierFrameSegment run p.mvarId! remaining pending do
        setup p.mvarId!
      pure (ty, p)
    | none =>
      if part == 0 then throwError "verifier frame has no initial segment"
      let prev := partName (part - 1)
      let ty := (← getConstInfo prev).type
      unless ty.isForall && ty.bindingName! == `continuation do
        throwError "verifier frame has no remaining proof goals"
      resumeVerifierFrame run prev remaining pending
  let premises ← pending.get
  let mut ty := target
  let mut value := (← instantiateMVars proof).abstract (premises.map Prod.fst)
  for (_, p) in premises.reverse do
    ty := mkForall `continuation .implicit p ty
    value := mkLambda `continuation .implicit p value
  addDecl (.thmDecl {
    «name» := partName part
    levelParams := [], type := ty, value })

/-- Begin a verifier frame proof with a checked prefix of the normal `vrun` traversal. -/
elab "begin_verifier_frame " decl:ident " for " fn:ident steps:num " : " ty:term : command =>
  liftTermElabM <| addVerifierFramePart (fun advance => vrunCore advance) decl.getId steps.getNat (some (ty, fun goal => do
    let (_, body) ← goal.introNP ((← goal.getType).getForallArity - 3)
    setGoals [body]
    evalTactic (← `(tactic| (intro hv call hF; vstart $fn)))))

/-- Begin a verifier frame with explicit setup, such as a fixed-point induction step. -/
elab "begin_verifier_frame " decl:ident steps:num " : " ty:term " => " setup:tacticSeq : command =>
  liftTermElabM <| addVerifierFramePart (fun advance => vrunCore advance) decl.getId steps.getNat (some (ty, fun _ => evalTactic setup))

/-- Check the next segment of a verifier frame, leaving the remaining run as premises. -/
elab "split_verifier_frame " decl:ident steps:num : command =>
  liftTermElabM <| addVerifierFramePart (fun advance => vrunCore advance) decl.getId steps.getNat none

/-- Resume a saved frame traversal and apply its proof to the current goal. -/
def finishVerifierFrame (run : TacticM Bool → TacticM Unit) (decl : Name) : TacticM Unit := withMainContext do
  let (partName, part) ← verifierFrameParts decl
  if part == 0 then throwError "verifier frame has no initial segment"
  let pending ← IO.mkRef #[]
  let (_, proof) ← resumeVerifierFrame run (partName (part - 1)) none pending
  setGoals (← (← getMainGoal).apply proof)
  evalTactic (← `(tactic| all_goals assumption))

/-- Finish a verifier frame by proving its remaining premises. -/
elab "finish_verifier_frame " decl:ident : tactic => finishVerifierFrame (fun advance => vrunCore advance) decl.getId

end

set_option hygiene true

/-! ### Primitive builders -/

namespace VF

private theorem built_finish {rows Δ} {v w : native.Verifier} {t : term.Terms} {i : U32} (hv : VS rows Δ v)
    (hw : w.en = { v.en with t := t }) (ext : TermsPrivExt v.en.t t) (hi : i.val < termLen t.scope)
    (u : t.u = v.en.t.u) : Step v w ∧ VS rows Δ w ∧ Live w i := by
  have ht : w.en.t = t := by rw [hw]
  obtain ⟨st, vs⟩ := built_frame hv (by rw [ht]; exact hw) (by rw [ht]; exact ext) (by rw [ht]; exact u)
  exact ⟨st, vs, by unfold Live; rw [ht]; exact hi⟩

private theorem constant_u {t t' : term.Terms} {n r : U32} {us : Slice U32} (hok : StoreOK t.u.levels t.scope)
    (h : term.Terms.constant t n us = Result.ok (r, t')) : t'.u = t.u := by
  unfold term.Terms.constant at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (terms_node_store_ok hok h).2.2.1

theorem c {rows Δ} {v w : native.Verifier} {n r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.c v n = Result.ok (r, w)) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  unfold native.Verifier.c at call
  obtain ⟨_, -, call⟩ := bind_eq_ok call
  obtain ⟨⟨i, t⟩, hc, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨ext, hi⟩ := terms_constant_priv_ext hv.base hc
  exact built_finish hv rfl ext hi (constant_u hv.store hc)

theorem lit {rows Δ} {v w : native.Verifier} {k r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.lit v k = Result.ok (r, w)) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  unfold native.Verifier.lit at call
  obtain ⟨bu, -, call⟩ := bind_eq_ok call
  obtain ⟨a, -, call⟩ := bind_eq_ok call
  obtain ⟨⟨i, t⟩, hn, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨ext, hi⟩ := terms_node_priv_ext hv.base hn (r := .natLit a.val) rfl
  exact built_finish hv rfl ext hi (terms_node_store_ok hv.store hn).2.2.1

theorem prop {rows Δ} {v w : native.Verifier} {r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.prop v = Result.ok (r, w)) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  unfold native.Verifier.prop at call
  obtain ⟨⟨i, t⟩, hn, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨ext, hi⟩ := terms_node_priv_ext hv.base hn (r := .sort 0#u32) rfl
  exact built_finish hv rfl ext hi (terms_node_store_ok hv.store hn).2.2.1

theorem c1 {rows Δ} {v w : native.Verifier} {n r : U32} {k : Usize} (hv : VS rows Δ v)
    (call : native.Verifier.c1 v n k = Result.ok (r, w)) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  unfold native.Verifier.c1 at call
  obtain ⟨_, -, call⟩ := bind_eq_ok call
  obtain ⟨⟨i, t⟩, hc, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨ext, hi⟩ := terms_constant_priv_ext hv.base hc
  exact built_finish hv rfl ext hi (constant_u hv.store hc)

theorem hole {rows Δ} {v w : native.Verifier} {r : U32 × U32} (hv : VS rows Δ v)
    (call : native.Verifier.hole v = Result.ok (r, w)) : Step v w ∧ VS rows Δ w ∧ Live w r.2 := by
  unfold native.Verifier.hole at call
  obtain ⟨_, -, call⟩ := bind_eq_ok call
  obtain ⟨⟨i, t⟩, hn, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨ext, hi⟩ := terms_node_priv_ext hv.base hn (r := .free v.next) rfl
  exact built_finish hv rfl ext hi (terms_node_store_ok hv.store hn).2.2.1

theorem forall2_of_raws {R : U32 → RawTerm → Prop} :
    ∀ l : List U32, (∀ a ∈ l, ∃ raw, R a raw) → ∃ rs, List.Forall₂ R l rs
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨ra, hra⟩ := h a (by simp)
    obtain ⟨rl, hrl⟩ := forall2_of_raws l (fun x hx => h x (by simp [hx]))
    exact ⟨ra :: rl, .cons hra hrl⟩

private theorem apps_loop_u :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (f : U32) (res : U32 × term.Terms),
      term.Terms.apps_loop iter t f = Result.ok res → res.2.u = t.u := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f res h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    rfl
  | some a =>
    obtain ⟨⟨f1, t2⟩, happ, h⟩ := bind_eq_ok h
    unfold term.Terms.app at happ
    have hs := terms_node_scopeOnly happ
    rw [ih _ _ _ _ h, hs]

theorem app {rows Δ} {v w : native.Verifier} {f r : U32} {args : Slice U32} (hv : VS rows Δ v)
    (call : native.Verifier.app v f args = Result.ok (r, w)) (hf : Live v f := by vlive)
    (hargs : ∀ a ∈ args.val, Live v a := by vlive_slice) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  unfold native.Verifier.app at call
  obtain ⟨⟨i, t⟩, ha, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨ext, hi⟩ := terms_apps_priv_ext hv.base hf hargs ha
  have hu : t.u = v.en.t.u := by
    unfold term.Terms.apps at ha
    obtain ⟨iter, -, ha⟩ := bind_eq_ok ha
    exact apps_loop_u _ _ _ _ ha
  exact built_finish hv rfl ext hi hu

theorem arrow {rows Δ} {v w : native.Verifier} {dom body r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.arrow v dom body = Result.ok (r, w)) (hd : Live v dom := by vlive)
    (hb : Live v body := by vlive) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  unfold native.Verifier.arrow at call
  obtain ⟨⟨i, t⟩, hn, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨rd, hrd⟩ := hv.store.terms.decodes dom hd
  obtain ⟨rb, hrb⟩ := hv.store.terms.decodes body hb
  obtain ⟨ext, hi⟩ := terms_node_priv_ext hv.base hn ⟨rd, rb, rfl, hrd, hrb⟩
  exact built_finish hv rfl ext hi (terms_node_store_ok hv.store hn).2.2.1

theorem konst {rows Δ} {v w : native.Verifier} {dom body r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.konst v dom body = Result.ok (r, w)) (hd : Live v dom := by vlive)
    (hb : Live v body := by vlive) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  unfold native.Verifier.konst at call
  obtain ⟨⟨i, t⟩, hn, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨rd, hrd⟩ := hv.store.terms.decodes dom hd
  obtain ⟨rb, hrb⟩ := hv.store.terms.decodes body hb
  obtain ⟨ext, hi⟩ := terms_node_priv_ext hv.base hn ⟨rd, rb, rfl, hrd, hrb⟩
  exact built_finish hv rfl ext hi (terms_node_store_ok hv.store hn).2.2.1

theorem pi {rows Δ} {v w : native.Verifier} {p dom body r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.pi v p dom body = Result.ok (r, w)) (hd : Live v dom := by vlive)
    (hb : Live v body := by vlive) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  unfold native.Verifier.pi at call
  obtain ⟨⟨body1, t⟩, hab, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨⟨i, t1⟩, hn, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨e1, hb1⟩ := terms_abstract_free_priv_ext hv.base hb hab
  obtain ⟨-, -, hu1, -⟩ := abstract_free_ok hv.store hab
  obtain ⟨rd, hrd⟩ := e1.1.terms.decodes dom (nodes_mono hv.store e1 hd)
  obtain ⟨rb, hrb⟩ := e1.1.terms.decodes body1 hb1
  obtain ⟨e2, hi⟩ := terms_node_priv_ext e1 hn ⟨rd, rb, rfl, hrd, hrb⟩
  exact built_finish hv rfl e2 hi ((terms_node_store_ok e1.1 hn).2.2.1.trans hu1)

theorem lam {rows Δ} {v w : native.Verifier} {p dom body r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.lam v p dom body = Result.ok (r, w)) (hd : Live v dom := by vlive)
    (hb : Live v body := by vlive) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  unfold native.Verifier.lam at call
  obtain ⟨⟨body1, t⟩, hab, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨⟨i, t1⟩, hn, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨e1, hb1⟩ := terms_abstract_free_priv_ext hv.base hb hab
  obtain ⟨-, -, hu1, -⟩ := abstract_free_ok hv.store hab
  obtain ⟨rd, hrd⟩ := e1.1.terms.decodes dom (nodes_mono hv.store e1 hd)
  obtain ⟨rb, hrb⟩ := e1.1.terms.decodes body1 hb1
  obtain ⟨e2, hi⟩ := terms_node_priv_ext e1 hn ⟨rd, rb, rfl, hrd, hrb⟩
  exact built_finish hv rfl e2 hi ((terms_node_store_ok e1.1 hn).2.2.1.trans hu1)

theorem bool_lit {rows Δ} {v w : native.Verifier} {bit : Bool} {r : Option U32} (hv : VS rows Δ v)
    (call : native.Verifier.bool_lit v bit = Result.ok (r, w)) :
    Step v w ∧ VS rows Δ w ∧ ∀ i, r = some i → Live w i := by
  unfold native.Verifier.bool_lit at call
  split at call
  · rename_i val _
    obtain ⟨_, no, yes⟩ := val
    simp only [Aeneas.Std.uncurry_apply_pair] at call
    split at call
    · obtain ⟨⟨i, w1⟩, hc, call⟩ := bind_eq_ok call
      simp only [Aeneas.Std.uncurry_apply_pair] at call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      obtain ⟨st, vs, li⟩ := c hv hc
      exact ⟨st, vs, fun j hj => by cases hj; exact li⟩
    · obtain ⟨⟨i, w1⟩, hc, call⟩ := bind_eq_ok call
      simp only [Aeneas.Std.uncurry_apply_pair] at call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      obtain ⟨st, vs, li⟩ := c hv hc
      exact ⟨st, vs, fun j hj => by cases hj; exact li⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨Step.refl hv, hv, fun j hj => by cases hj⟩

/-! ### Schema checks -/

theorem holds {rows Δ} {v w : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32}
    {r : Option Unit} (hv : VS rows Δ v) (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (r, w))
    (hF : HoldsRefusalFrame rows := by assumption) (ht : Live v ty := by vlive)
    (hl : Live v lhs := by vlive) (hr : Live v rhs := by vlive)
    (hctx : ∀ p ∈ ctx.val, Live v p.2 := by vlive_slice) :
    Step v w ∧ (r = some () → VS rows Δ w) := by
  obtain ⟨G, st⟩ := hv
  cases r with
  | none =>
    obtain ⟨ext, hm⟩ := hF st ht hl hr hctx call
    exact ⟨⟨st.store, st.levels, ext, hm⟩, fun h => by cases h⟩
  | some u =>
    cases u
    obtain ⟨-, -, -, -, G', -, -, ext, hu, st2, -, -⟩ := holds_verifier_state st ht hl hr hctx call
    exact ⟨⟨st.store, st.levels, ext, fun _ => by rw [hu]⟩, fun _ => ⟨G', st2⟩⟩

/-- A lambda node built over live handles, at the verifier holding the new store. -/
theorem lam_node {rows Δ} {v : native.Verifier} {d b i : U32} {t : term.Terms} (hv : VS rows Δ v)
    (call : term.Terms.node v.en.t (expr_ast.Node.Lam d b) = Result.ok (i, t))
    (hd : Live v d := by vlive) (hb : Live v b := by vlive) :
    Step v {v with en := { v.en with t }} ∧ VS rows Δ {v with en := { v.en with t }} ∧
      Live {v with en := { v.en with t }} i := by
  obtain ⟨rd, hrd⟩ := hv.store.terms.decodes d hd
  obtain ⟨rb, hrb⟩ := hv.store.terms.decodes b hb
  obtain ⟨ext, hi⟩ := terms_node_priv_ext hv.base call ⟨rd, rb, rfl, hrd, hrb⟩
  exact built_finish hv rfl ext hi (terms_node_store_ok hv.store call).2.2.1

/-- The handles `fix_functional` reads from a declaration's value are live. -/
theorem fix_functional_live {rows Δ ev} {v : native.Verifier} {u : U32} {over : Bool}
    {o : Option (Option U32 × U32)} (hv : VS rows Δ v) (he : EnvAt rows ev v)
    (call : native.fix_functional v.en.t ev u over = Result.ok o) :
    ∀ x, o = some x → Live v x.2 ∧ ∀ y, x.1 = some y → Live v y := by
  intro x hx
  subst hx
  obtain ⟨dm, f⟩ := x
  obtain ⟨ctx, hE⟩ := he
  obtain ⟨d, val, hints, left, right, -, -, hf, arm⟩ := fix_functional_terms hv.store.terms.store hE call
  refine ⟨rawTermDenotes_lt hv.store.terms.store hf, fun y hy => ?_⟩
  rcases arm with ⟨-, hn, -⟩ | ⟨-, dom, rd, hd, hrd, -⟩
  · rw [hn] at hy; cases hy
  · rw [hd] at hy
    cases hy
    exact rawTermDenotes_lt hv.store.terms.store hrd

/-- The handle `bitwise_function` reads from a declaration's value is live. -/
theorem bitwise_function_live {rows Δ ev} {v : native.Verifier} {op b : U32} {o : Option U32}
    (hv : VS rows Δ v) (he : EnvAt rows ev v) (call : native.bitwise_function v.en.t ev op b = Result.ok o) :
    ∀ i, o = some i → Live v i := by
  intro i hi
  obtain ⟨ctx, hE⟩ := he
  unfold native.bitwise_function at call
  obtain ⟨m, hm, call⟩ := bind_eq_ok call
  obtain ⟨o0, ho, call⟩ := bind_eq_ok call
  simp only [env.Environment.impl.decls] at hm
  cases Result.ok_injective hm
  have hrow : o0 = rows op := Result.ok_injective (ho.symm.trans (hE.table.map op))
  cases o0 with
  | none => cases Result.ok_injective call; cases hi
  | some val =>
    simp only at call
    obtain ⟨d, hd, call⟩ := bind_eq_ok call
    simp only [lift, alloc.sync.Arc.deref] at hd
    cases Result.ok_injective hd
    split at call
    · rename_i value hints hk
      obtain ⟨s0, hs0, call⟩ := bind_eq_ok call
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs0
      cases Result.ok_injective hs0
      obtain ⟨nv, hnv, call⟩ := bind_eq_ok call
      obtain ⟨raw, hraw, -⟩ := hE.valueClosed op val value hints hrow.symm hk
      obtain ⟨x, hx⟩ := rawTermDenotes_cell hraw
      have hc := view_node_cell hv.store.terms.store.packed hv.store.terms.store.extra hnv hx
      split at call
      · rename_i head f
        simp only at hc
        subst hc
        obtain ⟨rx, ry, -, -, hry⟩ := raw_inv hx hraw
        obtain ⟨_, -, call⟩ := bind_eq_ok call
        obtain ⟨_, -, call⟩ := bind_eq_ok call
        have key : f = i := by
          split at call
          · split at call
            · cases Result.ok_injective call; exact Option.some.inj hi
            · cases Result.ok_injective call; cases hi
          · cases Result.ok_injective call; cases hi
        subst key
        exact rawTermDenotes_lt hv.store.terms.store hry
      · cases Result.ok_injective call; cases hi
    · cases Result.ok_injective call; cases hi

end VF

end Layered.Check
