import Layered.Stateful.EvalPollSimL014
import Model.ProofParts
import Lean

/-!
# `L014_0` Mutual Simulation Solver (`EvalPollSimSolver`)

Provides:
1. `teuc_wf` registrations for `nbe.Engine.view` and `term.Terms.deref` so `solveTEUC` closes them.
2. `solveMBodySim` and `derive_l014_step` for automated member proofs.
3. Direct proofs for `conv_lambdas`, `conv_pis` and their
   `call_mut` closures, and for the `conv_structure_eta` closure's `call_mut`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host.Twin.Body.Kernel.nbe
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure Layered.Stateful.EvalPollSim.WF
open Layered.Stateful.EvalPollSim.Mutual Layered.Stateful.EvalPollSim.L014
open Model.ProofParts

/-! ### 1. Register `view` & `deref` for `solveTEUC` -/

namespace Layered.Stateful.EvalPollSim.WF

theorem nbe.Engine.view.teuc_wf (t₀ : term.Terms) (env₀ : env.Environment) (ctx₀ : synthetic.Context)
    {en : nbe.Engine} {vw : nbe.View}
    (he : TEUCFrame.holds t₀ env₀ ctx₀ en)
    (h : nbe.Engine.view en = Result.ok vw) :
    TEUCFrame.holds t₀ env₀ ctx₀ vw :=
  engine_view_teuc h he

theorem term.Terms.Insts.CoreOpsDerefDerefStorage.deref.teuc_wf
    (t₀ : term.Terms) (env₀ : env.Environment) (ctx₀ : synthetic.Context)
    {t : term.Terms} {st : scope_backend.Storage}
    (ht : TEUCFrame.holds t₀ env₀ ctx₀ t)
    (h : term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok st) :
    TEUCFrame.holds t₀ env₀ ctx₀ st :=
  terms_deref_teuc h ht

derive_teuc_wf Kernel.nbe.reduction.Engine.scoped_whnf_loop
derive_teuc_wf Kernel.nbe.Store.record_congruence

end Layered.Stateful.EvalPollSim.WF

namespace Layered.Stateful.EvalPollSim.L014

theorem eq_ndrec_const_eq {α : Sort _} {a a' : α} {β : Type} (m : β) (h : a = a') :
    @Eq.ndrec α a (fun _ => β) m a' h = m := by
  cases h; rfl

theorem eq_ndrec_symm_const_eq {α : Sort _} {a a' : α} {β : Type} (m : β) (h : a' = a) :
    @Eq.ndrec_symm α a (fun _ => β) m a' h = m := by
  cases h; rfl

theorem tok_ok_dite_lhs {α : Type} {c : Prop} [Decidable c]
    {t : c → Result α} {e : ¬ c → Result α} {r : α} {P : Prop}
    (h : (if hc : c then t hc else e hc) = Result.ok r)
    (ht : ∀ hc : c, t hc = Result.ok r → P)
    (he : ∀ hc : ¬ c, e hc = Result.ok r → P) : P := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte] at h; exact ht hc h
  · simp only [hc, ↓reduceDIte] at h; exact he hc h

theorem tok_ok_ite_lhs {α : Type} {c : Prop} [Decidable c]
    {t e : Result α} {r : α} {P : Prop}
    (h : (if c then t else e) = Result.ok r)
    (ht : c → t = Result.ok r → P)
    (he : ¬ c → e = Result.ok r → P) : P := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ht hc h
  · simp only [hc, ↓reduceIte] at h; exact he hc h

theorem mbody_sim_dite_rfl {I : Type} {InF OutF : I → Type}
    {cc : ∀ i, InF i → Core pureSignature (OutF i)}
    {α β : Type} {a : β} [Decidable (a = a)]
    {tb : a = a → MBody pureSignature I InF OutF α}
    {eb : ¬ a = a → MBody pureSignature I InF OutF α}
    {P : Prop} {q rest : Cursor pureSignature} {w : α}
    (run : (if hc : a = a then tb hc else eb hc).evalWith cc
      (if hc : a = a then tb hc else eb hc).entry q = Result.ok (w, rest))
    (ht : (tb rfl).evalWith cc (tb rfl).entry q = Result.ok (w, rest) → P) : P :=
  ht ((evalWith_dite_pos rfl).symm.trans run)

theorem mbody_sim_dite_split {I : Type} {InF OutF : I → Type}
    {cc : ∀ i, InF i → Core pureSignature (OutF i)}
    {α : Type} {c : Prop} [Decidable c]
    {tb : c → MBody pureSignature I InF OutF α} {eb : ¬ c → MBody pureSignature I InF OutF α}
    {P : Prop} {q rest : Cursor pureSignature} {w : α}
    (run : (if hc : c then tb hc else eb hc).evalWith cc
      (if hc : c then tb hc else eb hc).entry q = Result.ok (w, rest))
    (ht : ∀ hc : c, (tb hc).evalWith cc (tb hc).entry q = Result.ok (w, rest) → P)
    (he : ∀ hc : ¬ c, (eb hc).evalWith cc (eb hc).entry q = Result.ok (w, rest) → P) : P := by
  by_cases hc : c
  · exact ht hc ((evalWith_dite_pos hc).symm.trans run)
  · exact he hc ((evalWith_dite_neg hc).symm.trans run)

theorem mbody_sim_bind_lift_ok {I : Type} {InF OutF : I → Type}
    {cc : ∀ i, InF i → Core pureSignature (OutF i)}
    {α β : Type} {v : α} {k : α → MBody pureSignature I InF OutF β}
    {q rest : Cursor pureSignature} {w : β} {P : Prop}
    (run : ((MBody.lift (Result.ok v)).bind k).evalWith cc
      ((MBody.lift (Result.ok v)).bind k).entry q = Result.ok (w, rest))
    (hk : (k v).evalWith cc (k v).entry q = Result.ok (w, rest) → P) : P := by
  obtain ⟨a, ha, hrun2⟩ := bind_lift_ok run
  cases Result.ok_injective ha
  exact hk hrun2

/-! ### 2. `solveMBodySim` & `derive_l014_step` metaprogram -/

open Lean Meta Elab Command Tactic

meta def extSimThmName (bodyFnName : Name) : Name :=
  `Layered.Stateful.EvalPollSim.Mutual ++
    (bodyFnName.replacePrefix `Leap.Host.Twin.Body.Kernel .anonymous) ++ `ext_sim

meta def mentionsAnyTEUCTy (ty : Expr) : Bool :=
  mentionsTEUCTy ty || ty.foldConsts false fun c acc =>
    acc || c == ``nbe.View || c == ``scope_backend.Storage || c == ``verified_arena.Arena

private meta structure SimCtx where
  splitLifts : Bool
  t₀ : Expr
  env₀ : Expr
  ctx₀ : Expr
  tok₀ : Expr
  hst : Expr
  hpre : Expr
  hcc : Expr

/-- Apply a combinator lemma matching `goal` and pre-supplied `hyps`, returning remaining `Prop` subgoals. -/
meta def applyWithHyps (goal : MVarId) (lemName : Name) (hyps : Array Expr)
    (tokFallback? : Option Expr := none) : MetaM (List MVarId) :=
  goal.withContext do
    let lem ← mkConstWithFreshMVarLevels lemName
    let (mvars, binderInfos, concl) ← forallMetaTelescope (← inferType lem)
    unless ← isDefEq concl (← goal.getType) do
      throwError "applyWithHyps {lemName}: conclusion mismatch\n  concl: {concl}\n  goal: {← goal.getType}"
    for h in hyps do
      let hTy ← instantiateMVars (← inferType h)
      let head := hTy.consumeMData.getAppFn.constName?
      let mut sameHead := #[]
      let mut otherHead := #[]
      for mv in mvars do
        let mv ← instantiateMVars mv
        if mv.isMVar then
          let mTy ← instantiateMVars (← inferType mv)
          if mTy.consumeMData.getAppFn.constName? == head then
            sameHead := sameHead.push (mv.mvarId!, mTy)
          else
            otherHead := otherHead.push (mv.mvarId!, mTy)
      let mut matched := false
      for (mv, ty) in sameHead ++ otherHead do
        if ← isDefEq ty hTy then
          mv.assign h
          matched := true
          break
      unless matched do
        throwError "applyWithHyps {lemName}: could not match hyp of type {hTy}"
    if let some tok := tokFallback? then
      for mv in mvars do
        let mv ← instantiateMVars mv
        if mv.isMVar then
          let mTy ← instantiateMVars (← inferType mv)
          if mTy.isConstOf ``limits.CancelToken then
            mv.mvarId!.assign tok
    for (mv, bi) in mvars.zip binderInfos do
      let mv ← instantiateMVars mv
      if mv.isMVar && bi.isInstImplicit then
        let mTy ← instantiateMVars (← inferType mv)
        if let some inst ← synthInstance? mTy then
          mv.mvarId!.assign inst
    let mut remaining : List MVarId := []
    for mv in mvars do
      let mv ← instantiateMVars mv
      if mv.isMVar then
        let mTy ← instantiateMVars (← inferType mv)
        if ← isProp mTy then
          remaining := remaining ++ [mv.mvarId!]
        else
          throwError "applyWithHyps {lemName}: unassigned non-Prop mvar of type {mTy}"
    goal.assign (← instantiateMVars (mkAppN lem mvars))
    return remaining

/-- Extract `(m, q, w, rest)` from `hrun : m.evalWith cc m.entry q = Result.ok (w, rest)`. -/
private meta def parseEvalWithEq (hTy : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let some (_, lhs, rhs) := hTy.eq? | throwError "parseEvalWithEq: expected eq, got {hTy}"
  let lhs := lhs.consumeMData.headBeta
  unless lhs.isAppOf ``MBody.evalWith do
    throwError "parseEvalWithEq: expected MBody.evalWith, got {lhs}"
  let lArgs := lhs.getAppArgs
  -- MBody.evalWith {σ} {I} {In} {Out} {α} callCore m f q
  let m := lArgs[6]!.consumeMData.headBeta
  let q := lArgs[8]!
  let pair := rhs.appArg!
  let (w, rest) :=
    if pair.isAppOfArity ``Prod.mk 4 then (pair.getArg! 2, pair.getArg! 3)
    else (mkProj ``Prod 0 pair, mkProj ``Prod 1 pair)
  return (m, q, w, rest)

/-- Reduction changes the hypothesis type without introducing a second local proof. -/
private meta def retypeReducedHyp
    (goal : MVarId) (hyp : FVarId) (type : Expr) : MetaM (FVarId × MVarId) :=
  return (hyp, ← goal.replaceLocalDeclDefEq hyp type)

/-- Replace `m` inside `hrun : m.evalWith cc m.entry q = rhs` with defeq `m'`. -/
private meta def replaceMBodyInRun (goal : MVarId) (hrun : FVarId) (m' : Expr) :
    MetaM (FVarId × MVarId) := goal.withContext do
  let hTy ← instantiateMVars (← hrun.getType)
  let some (_, lhs, rhs) := hTy.eq? | throwError "replaceMBodyInRun: expected eq"
  let lArgs := lhs.getAppArgs
  let entry := lArgs[7]!
  let entry' ← if entry.isAppOf ``MBody.entry then pure (mkApp entry.appFn! m')
    else mkAppM ``MBody.entry #[m']
  let lhs' := mkAppN lhs.getAppFn (lArgs.set! 6 m' |>.set! 7 entry')
  retypeReducedHyp goal hrun (← mkEq lhs' rhs)

/-- Replace the `rhs` of `goal : rhs = Result.ok (setTok tok₀ w) ∧ TEUCFrame.holds ... w`. -/
private meta def replaceRhsInGoal (goal : MVarId) (rhs' : Expr) : MetaM MVarId := goal.withContext do
  let gTy ← instantiateMVars (← goal.getType)
  let eqPart := gTy.getArg! 0
  let wfPart := gTy.getArg! 1
  let eqPart' ← mkEq rhs' (eqPart.getArg! 2)
  goal.change (mkApp2 gTy.getAppFn eqPart' wfPart) (checkDefEq := false)

private meta def dsimpClean (e : Expr) : MetaM Expr := do
  let simpCtx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[← SimpTheorems.addDeclToUnfold {} ``Prod.casesOn
      >>= fun s => s.addDeclToUnfold ``Aeneas.Std.uncurry])
  return (← Meta.dsimp e simpCtx).1

/-- Also reduce `HasWithToken.setTok` projections on explicit pairs `(a, b)` without unfolding `withToken`. -/
private meta def dsimpProdTok (e : Expr) : MetaM Expr := do
  let simpCtx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[← SimpTheorems.addDeclToUnfold {} ``Prod.casesOn
      >>= fun s => s.addDeclToUnfold ``Aeneas.Std.uncurry
      >>= fun s => s.addDeclToUnfold ``HasWithToken.setTok
      >>= fun s => s.addDeclToUnfold ``hasWithTokenDefault])
  return (← Meta.dsimp e simpCtx).1

private meta def stripMDataHead (e : Expr) : Expr :=
  e.cleanupAnnotations.headBeta

/-- Unfold a Lean auxiliary matcher (e.g. `*.match_1`) using its definition value. -/
private meta def unfoldMatcherApp? (e : Expr) : MetaM (Option Expr) := do
  let e := e.cleanupAnnotations
  let fn := e.getAppFn
  let some fnName := fn.constName? | return none
  unless ← isMatcher fnName do return none
  let some ci := (← getEnv).find? fnName | return none
  let some val := ci.value? | return none
  let body := (val.instantiateLevelParams ci.levelParams fn.constLevels!).beta e.getAppArgs
  return some body.cleanupAnnotations.headBeta

/-- Find the scrutinee of a matcher, `casesOn`, or non-scalar `.rec` expression `e`, if any. -/
private meta def findElimScrutee? (e : Expr) : MetaM (Option Expr) := do
  let e := e.cleanupAnnotations
  if let some ma ← matchMatcherApp? e (alsoCasesOn := true) then
    if let some d := ma.discrs[0]? then
      let dTy ← whnfR (← inferType d)
      unless dTy.isAppOf ``UScalar || dTy.isConstOf ``Nat || dTy.isAppOf ``BitVec do
        return some d
  if let some fnName := e.getAppFn.consumeMData.constName? then
    if let some (.recInfo ri) := (← getEnv).find? fnName then
      let args := e.getAppArgs
      if h : ri.getMajorIdx < args.size then
        let d := args[ri.getMajorIdx]
        let dTy ← whnfR (← inferType d)
        unless dTy.isAppOf ``UScalar || dTy.isConstOf ``Nat || dTy.isAppOf ``BitVec do
          return some d
  return none

/-- Recursively split a `Prod`-typed FVar `fv` into atomic components, keeping `tracked` FVars updated. -/
private meta partial def splitProdTree (fv : FVarId) (tracked : Array FVarId) (goal : MVarId) :
    MetaM (Array FVarId × MVarId) := do
  let ty ← goal.withContext do whnfR (← fv.getType)
  if ty.isAppOfArity ``Prod 2 then
    let #[sg] ← goal.cases fv | return (tracked, goal)
    let sub := sg.mvarId
    let mapFV (old : FVarId) :=
      match sg.subst.apply (mkFVar old) with | .fvar fid => fid | _ => old
    let tracked := tracked.map mapFV
    let f1 := sg.fields[0]!.fvarId!
    let f2 := sg.fields[1]!.fvarId!
    let (tracked1, sub) ← splitProdTree f1 (tracked.push f2) sub
    let f2' := tracked1.back!
    splitProdTree f2' tracked1.pop sub
  else
    return (tracked, goal)

/-- Split `aFV` if it is a `Prod`, and `dsimpClean` `hrun` and `goal` if any split occurred. -/
private meta def splitProdAndClean (aFV hrun hleg hfalse : FVarId) (goal : MVarId) :
    MetaM (FVarId × FVarId × FVarId × MVarId) := do
  let ty ← goal.withContext do whnfR (← aFV.getType)
  unless ty.isAppOfArity ``Prod 2 do
    return (hrun, hleg, hfalse, goal)
  let (tr, sub) ← splitProdTree aFV #[hrun, hleg, hfalse] goal
  let hrun := tr[0]!
  let hleg := tr[1]!
  let hfalse := tr[2]!
  sub.withContext do
    let ht' ← dsimpClean (← instantiateMVars (← hrun.getType))
    let gt' ← dsimpProdTok (← instantiateMVars (← sub.getType))
    let (hrun', sub) ← retypeReducedHyp sub hrun ht'
    let sub ← sub.withContext do sub.change gt' (checkDefEq := false)
    return (hrun', hleg, hfalse, sub)

private meta partial def solvePureTokenStep (parts : ProofParts) (fuel : Nat) (tok₀ : Expr)
    (h : FVarId) (goal : MVarId) : TermElabM Unit := goal.withContext do
  if fuel == 0 then throwError "pure token proof reached its structural recursion limit"
  unless ← parts.takeStep do
    return ← parts.defer #[(tok₀.fvarId!, `simToken), (h, `simPureRun)] goal
  solveTokOkStep (solvePureTokenStep parts (fuel - 1) tok₀) tok₀ none h goal

/-- Wrapper around `solveTokOk` that strips `MData`, splits `casesOn`/`.rec` eliminators
(e.g. `let (x, y) := a`), and unfolds mismatched `rhs` matchers before delegating to `solveTokOk`. -/
private meta partial def solveLiftTok (parts : ProofParts)
    (fuel : Nat) (tok₀ : Expr) (h : FVarId) (goal : MVarId) :
    TermElabM Unit := goal.withContext do
  if fuel == 0 then
    throwError "solveLiftTok: out of fuel"
  unless ← parts.takeStep do
    return ← parts.defer #[(tok₀.fvarId!, `simToken), (h, `simLiftRun)] goal
  let hTy ← instantiateMVars (← h.getType)
  let gTy ← instantiateMVars (← goal.getType)
  let some (_, lhs0, _) := hTy.eq? | return ← solvePureTokenStep parts 120 tok₀ h goal
  let some (_, rhs0, _) := gTy.eq? | return ← solvePureTokenStep parts 120 tok₀ h goal
  let lhs ← dsimpClean (stripMDataHead lhs0)
  let rhs ← dsimpProdTok (stripMDataHead rhs0)
  -- Handle `UScalar` literal matcher (`match d with | 0#32#uscalar => ...`) by generalizing `d` across `h` & `goal` first!
  if let some ma ← matchMatcherApp? lhs (alsoCasesOn := false) then
    if let some d := ma.discrs[0]? then
      let dTy ← whnfR (← inferType d)
      if dTy.isAppOf ``UScalar then
        let goal ← goal.change (← mkEq (← normTokExpr rhs) (gTy.getArg! 2))
        let (hUse, goal) ← goal.withContext do
          if d.isFVar then return (h, goal)
          let (reverted, g1) ← goal.revert #[h]
          let (_, g2) ← g1.generalize #[{ expr := d, xName? := `uval, hName? := some `huval }]
          let (reintros, g3) ← g2.introNP reverted.size
          let hPos := reverted.idxOf? h |>.getD 0
          return (reintros[hPos]!, g3)
        let hIdent := mkIdent (← goal.withContext do hUse.getUserName)
        let subgoals ← Tactic.run goal do
          evalTactic (← `(tactic| split at $hIdent:ident))
        for sub in subgoals do
          sub.withContext do
            let mut hFound : Option FVarId := none
            for ld in ← getLCtx do
              if ld.isImplementationDetail then continue
              let t ← instantiateMVars ld.type
              if let some (_, _, r) := t.eq? then
                if r.isAppOf ``Result.ok then hFound := some ld.fvarId
            let some hf := hFound | throwError "solveLiftTok: lost eq hyp after UScalar split"
            -- Clean `goal` if `rhs` still has a `UScalar` matcher (only split `goal` on a `UScalar` matcher, never `match c`!)
            let gTyNow ← instantiateMVars (← sub.getType)
            let rhsNow := stripMDataHead (gTyNow.getArg! 1)
            let isRhsUScalarMatch ← match ← matchMatcherApp? rhsNow (alsoCasesOn := false) with
              | some maR => match maR.discrs[0]? with
                | some dR => pure ((← whnfR (← inferType dR)).isAppOf ``UScalar)
                | none => pure false
              | none => pure false
            if isRhsUScalarMatch then
              let subs2 ← Tactic.run sub do
                evalTactic (← `(tactic| split <;> (try contradiction) <;>
                  (try (exfalso; simp_all [UScalar.ext_iff, UScalar.mk.injEq])) <;>
                  (try (exfalso; grind))))
              for s2 in subs2 do
                s2.withContext do
                  let mut hf2 : Option FVarId := none
                  for ld in ← getLCtx do
                    if ld.isImplementationDetail then continue
                    let t ← instantiateMVars ld.type
                    if let some (_, _, r) := t.eq? then
                      if r.isAppOf ``Result.ok then hf2 := some ld.fvarId
                  let some hf2' := hf2 | throwError "solveLiftTok: lost eq hyp after rhs UScalar split"
                  solveLiftTok parts (fuel - 1) tok₀ hf2' s2
            else
              solveLiftTok parts (fuel - 1) tok₀ hf sub
        return
  -- Handle `dite`/`ite` on `lhs` when `rhs` is NOT `dite`/`ite` (without dependent `split`!)
  if lhs.isAppOfArity ``dite 5 && !(rhs.isAppOfArity ``dite 5 || rhs.isAppOfArity ``ite 5) then
    let [subT, subE] ← applyWithHyps goal ``tok_ok_dite_lhs #[mkFVar h]
      | throwError "solveLiftTok: tok_ok_dite_lhs failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      let closed ← sub.withContext do
        let saved ← saveState
        try
          let rem ← Tactic.run sub do
            evalTactic (← `(tactic| first | contradiction | (exfalso; simp_all [UScalar.ext_iff, UScalar.mk.injEq]) | (exfalso; grind)))
          if rem.isEmpty then pure true else do restoreState saved; pure false
        catch _ => do restoreState saved; pure false
      unless closed do
        solveLiftTok parts (fuel - 1) tok₀ h' sub
    return
  if lhs.isAppOfArity ``ite 5 && !(rhs.isAppOfArity ``dite 5 || rhs.isAppOfArity ``ite 5) then
    let [subT, subE] ← applyWithHyps goal ``tok_ok_ite_lhs #[mkFVar h]
      | throwError "solveLiftTok: tok_ok_ite_lhs failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      let closed ← sub.withContext do
        let saved ← saveState
        try
          let rem ← Tactic.run sub do
            evalTactic (← `(tactic| first | contradiction | (exfalso; simp_all [UScalar.ext_iff, UScalar.mk.injEq]) | (exfalso; grind)))
          if rem.isEmpty then pure true else do restoreState saved; pure false
        catch _ => do restoreState saved; pure false
      unless closed do
        solveLiftTok parts (fuel - 1) tok₀ h' sub
    return
  -- Split matcher / `casesOn` / `.rec` (e.g. `let (x, y) := a`, `Option.rec`, `Result.rec`)
  if let some d ← findElimScrutee? lhs then
    let goal ← goal.change (← mkEq (← normTokExpr rhs) (gTy.getArg! 2))
    let (discrFVar, hUse, goal) ← goal.withContext do
      if d.isFVar then return (d.fvarId!, h, goal)
      let (reverted, g1) ← goal.revert #[h]
      let (fvs, g2) ← g1.generalize #[{ expr := d, xName? := `discr, hName? := some `hdiscr }]
      let (reintros, g3) ← g2.introNP reverted.size
      let hPos := reverted.idxOf? h |>.getD 0
      return (fvs[0]!, reintros[hPos]!, g3)
    let subgoals ← goal.cases discrFVar
    for sg in subgoals do
      let sub := sg.mvarId
      let hNew := match sg.subst.apply (mkFVar hUse) with | .fvar fid => fid | _ => hUse
      let (hNew', sub) ← sub.withContext do
        let ht' ← dsimpClean (← instantiateMVars (← hNew.getType))
        let gt' ← dsimpClean (← instantiateMVars (← sub.getType))
        let (hNew', sub) ← retypeReducedHyp sub hNew ht'
        let sub ← sub.withContext do sub.change gt' (checkDefEq := false)
        return (hNew', sub)
      solveLiftTok parts (fuel - 1) tok₀ hNew' sub
    return
  -- Unfold `rhs` matcher when `lhs` is `ite`/`dite`
  if (lhs.isAppOfArity ``ite 5 || lhs.isAppOfArity ``dite 5) then
    if let some rhs' ← unfoldMatcherApp? rhs then
      let goal ← goal.change (← mkEq rhs' (gTy.getArg! 2))
      return ← solveLiftTok parts (fuel - 1) tok₀ h goal
  -- A split of the Twin body can leave the source matcher on a definitionally equal scrutinee.
  if let some scrutinee ← findElimScrutee? rhs then
    for decl in ← getLCtx do
      let some (_, left, right) := decl.type.consumeMData.eq? | continue
      let some head := right.getAppFn.constName? | continue
      let some (.ctorInfo _) := (← getEnv).find? head | continue
      if ← withReducible (isDefEq left scrutinee) then
        let target ← mkEq rhs (gTy.getArg! 2)
        let abstracted ← kabstract target scrutinee
        let motive := mkLambda `scrutinee .default (← inferType scrutinee) abstracted
        let equation ← mkCongrArg motive decl.toExpr
        let goal ← goal.replaceTargetEq (abstracted.instantiate1 right) equation
        return ← solveLiftTok parts (fuel - 1) tok₀ h goal
  -- Strip `MData` in `h` and `goal` before handing off to `solveTokOk`
  let (h', goal) ← retypeReducedHyp goal h (← mkEq lhs (hTy.getArg! 2))
  let goal ← goal.withContext do goal.change (← mkEq rhs (gTy.getArg! 2))
  solvePureTokenStep parts 120 tok₀ h' goal

/-- Wrapper around `solveTEUC` that strips `MData` and splits `casesOn`/`.rec` eliminators. -/
private meta partial def solveLiftTEUC (parts : ProofParts) (fuel : Nat) (t₀ env₀ ctx₀ : Expr) (h : FVarId) (goal : MVarId) :
    TermElabM Unit := goal.withContext do
  if fuel == 0 then
    throwError "solveLiftTEUC: out of fuel"
  unless ← parts.takeStep do
    return ← parts.defer #[(t₀.fvarId!, `simTerms), (env₀.fvarId!, `simEnv),
      (ctx₀.fvarId!, `simContext), (h, `simFrameRun)] goal
  let gTy ← instantiateMVars (← goal.getType)
  if let some prf ← proveTEUC gTy then
    goal.assign prf
    return
  let hTy ← instantiateMVars (← h.getType)
  let some (_, lhs0, _) := hTy.eq? | return ← solveTEUC 120 t₀ env₀ ctx₀ none h goal
  let lhs ← dsimpClean (stripMDataHead lhs0)
  -- Strip constant-motive `Eq.ndrec` / `Eq.ndrec_symm` casts (e.g. `⋯ ▸ Result.ok ...`) directly!
  if lhs.isAppOf ``Eq.ndrec_symm && lhs.getAppArgs.size == 6 then
    let eqPrf ← mkAppM ``eq_ndrec_symm_const_eq #[lhs.getArg! 3, lhs.getArg! 5]
    let hNew ← mkEqTrans (← mkEqSymm eqPrf) (mkFVar h)
    let g1 ← goal.assert `h (← inferType hNew) hNew
    let (h', g2) ← g1.intro1P
    let g3 ← try g2.clear h catch _ => pure g2
    return ← solveLiftTEUC parts (fuel - 1) t₀ env₀ ctx₀ h' g3
  if (lhs.isAppOf ``Eq.ndrec || lhs.isAppOf ``Eq.rec) && lhs.getAppArgs.size == 6 then
    let eqPrf ← mkAppM ``eq_ndrec_const_eq #[lhs.getArg! 3, lhs.getArg! 5]
    let hNew ← mkEqTrans (← mkEqSymm eqPrf) (mkFVar h)
    let g1 ← goal.assert `h (← inferType hNew) hNew
    let (h', g2) ← g1.intro1P
    let g3 ← try g2.clear h catch _ => pure g2
    return ← solveLiftTEUC parts (fuel - 1) t₀ env₀ ctx₀ h' g3
  -- Step through `dite` / `ite` inside `solveLiftTEUC` so `Eq.ndrec` inside branches is also stripped!
  if lhs.isAppOfArity ``dite 5 then
    let [subT, subE] ← applyWithH goal ``wf_dite h | throwError "solveLiftTEUC: wf_dite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      solveLiftTEUC parts (fuel - 1) t₀ env₀ ctx₀ h' sub
    return
  if lhs.isAppOfArity ``ite 5 then
    let [subT, subE] ← applyWithH goal ``wf_ite h | throwError "solveLiftTEUC: wf_ite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      solveLiftTEUC parts (fuel - 1) t₀ env₀ ctx₀ h' sub
    return
  -- Handle `UScalar` literal matcher in `solveLiftTEUC` via `split`!
  if let some ma ← matchMatcherApp? lhs (alsoCasesOn := false) then
    if let some d := ma.discrs[0]? then
      let dTy ← whnfR (← inferType d)
      if dTy.isAppOf ``UScalar then
        let hIdent := mkIdent (← h.getUserName)
        let subgoals ← Tactic.run goal do
          evalTactic (← `(tactic| split at $hIdent:ident))
        for sub in subgoals do
          sub.withContext do
            let mut hFound : Option FVarId := none
            for ld in ← getLCtx do
              if ld.isImplementationDetail then continue
              let t ← instantiateMVars ld.type
              if let some (_, _, r) := t.eq? then
                if r.isAppOf ``Result.ok then hFound := some ld.fvarId
            let some hf := hFound | throwError "solveLiftTEUC: lost eq hyp after UScalar split"
            solveLiftTEUC parts (fuel - 1) t₀ env₀ ctx₀ hf sub
        return
  if let some d ← findElimScrutee? lhs then
    let (discrFVar, hUse, goal) ← goal.withContext do
      if d.isFVar then return (d.fvarId!, h, goal)
      -- Frame facts about the scrutinee follow it into the cases.
      let frames ← (← getLCtx).foldlM (init := #[]) fun acc ld => do
        if ld.isImplementationDetail || ld.fvarId == h then return acc
        let ty ← instantiateMVars ld.type
        if ty.isAppOf ``TEUCFrame.holds && (ty.find? (· == d)).isSome then return acc.push ld.fvarId
        return acc
      let (reverted, g1) ← goal.revert (#[h] ++ frames)
      let (fvs, g2) ← g1.generalize #[{ expr := d, xName? := `discr, hName? := some `hdiscr }]
      let (reintros, g3) ← g2.introNP reverted.size
      let hPos := reverted.idxOf? h |>.getD 0
      return (fvs[0]!, reintros[hPos]!, g3)
    let subgoals ← goal.cases discrFVar
    for sg in subgoals do
      let sub := sg.mvarId
      let hNew := match sg.subst.apply (mkFVar hUse) with | .fvar fid => fid | _ => hUse
      let (hNew', sub) ← sub.withContext do
        let ht' ← dsimpClean (← instantiateMVars (← hNew.getType))
        let (hNew', sub) ← retypeReducedHyp sub hNew ht'
        return (hNew', sub)
      solveLiftTEUC parts (fuel - 1) t₀ env₀ ctx₀ hNew' sub
    return
  let (h', goal) ← retypeReducedHyp goal h (← mkEq lhs (hTy.getArg! 2))
  solveTEUC 120 t₀ env₀ ctx₀ none h' goal

private abbrev SimContinuation := FVarId → FVarId → FVarId → MVarId → TermElabM Unit

/-- Reduce tuple projections in the frame hypotheses, so they name the components a later case
split generalizes. -/
private meta def reduceFrameHyps (goal : MVarId) : MetaM MVarId := goal.withContext do
  let simpCtx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
  let mut goal := goal
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    unless ty.isAppOf ``TEUCFrame.holds do continue
    let ty' := (← Meta.dsimp ty simpCtx).1
    if ty' != ty then
      goal ← goal.replaceLocalDeclDefEq ld.fvarId ty'
  return goal

/-- Rewrite the goal with the writeback commutation `hb : f (setTok tok c) = setTok tok (f c)`, after
reducing the continuation's tuple match so that `f (setTok tok c)` occurs. -/
private meta def rewriteWriteback (hb : FVarId) (goal : MVarId) : MetaM MVarId := goal.withContext do
  let simpCtx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[← SimpTheorems.addDeclToUnfold {} ``Prod.casesOn
      >>= fun s => s.addDeclToUnfold ``Aeneas.Std.uncurry])
  let tgt := (← Meta.dsimp (← instantiateMVars (← goal.getType)) simpCtx).1
  let goal ← goal.change tgt (checkDefEq := false)
  let res ← goal.rewrite tgt (mkFVar hb)
  goal.replaceTargetEq res.eNew res.eqProof

private meta def solveSimBind (parts : ProofParts) (recurse : SimContinuation) (ctx : SimCtx)
    (hrun hleg hfalse : FVarId) (goal : MVarId) (m rhs : Expr) : TermElabM Unit := do
  let mArgs := m.getAppArgs
  let b := mArgs[mArgs.size - 2]!.consumeMData.headBeta
  let rArgs := rhs.getAppArgs
  let m' := rArgs[rArgs.size - 2]!
  if b.isAppOf ``MBody.lift then
    let m0 := b.getAppArgs.back!
    let aTy ← instantiateMVars ((← whnfR (← inferType m0)).appArg!)
    let mNorm ← normTokExpr m'
    if !(mentionsTokenTy aTy) && !(mentionsAnyTEUCTy aTy) && (← withReducible (isDefEq m0 mNorm)) then
      let goal ← replaceRhsInGoal goal (mkAppN rhs.getAppFn (rArgs.set! (rArgs.size - 2) mNorm))
      let [subK] ← applyWithHyps goal ``mbody_sim_bind_lift_same #[mkFVar hrun] (some ctx.tok₀)
        | throwError "solveMBodySim: mbody_sim_bind_lift_same failed"
      let (aFV, subK) ← subK.intro1P
      let (_, subK) ← subK.intro1P
      let (hrun2, subK) ← subK.intro1P
      let (hrun2, hleg', hfalse', subK) ← splitProdAndClean aFV hrun2 hleg hfalse subK
      return ← recurse hrun2 hleg' hfalse' subK
    let [subM, subK] ← applyWithHyps goal ``mbody_sim_bind_lift #[mkFVar hrun] (some ctx.tok₀)
      | throwError "solveMBodySim: mbody_sim_bind_lift failed"
    -- Solve `hm : ∀ a, m0 = Result.ok a → m' = Result.ok (setTok tok₀ a) ∧ TEUCFrame.holds ... a`
    let (_, subM) ← subM.intro1P
    let (ha, subM) ← subM.intro1P
    let [subMTok, subMWF] ← subM.apply (mkConst ``And.intro)
      | throwError "solveMBodySim: And.intro on subM failed"
    subMTok.withContext do
      if !(mentionsTokenTy aTy) && (← withReducible (isDefEq m0 mNorm)) then
        if ← isDefEq (← ha.getType) (← subMTok.getType) then
          subMTok.assign (mkFVar ha)
        else
          solveLiftTok parts 60 ctx.tok₀ ha subMTok
      else
        solveLiftTok parts 60 ctx.tok₀ ha subMTok
    solveLiftTEUC parts 60 ctx.t₀ ctx.env₀ ctx.ctx₀ ha subMWF
    -- Solve `hk`
    let (aFV, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (hrun2, subK) ← subK.intro1P
    let (hrun2, hleg', hfalse', subK) ← splitProdAndClean aFV hrun2 hleg hfalse subK
    return ← recurse hrun2 hleg' hfalse' subK
  -- The `conv_structure_eta` closure's call: its writeback commutes with the token
  if b.isAppOf ``MBody.call then
    let bArgs := b.getAppArgs
    let j := bArgs[bArgs.size - 2]!
    if ← isDefEq j (mkConst ``Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) then
      let [subB, subK] ← applyWithHyps goal ``mbody_sim_bind_writeback
          #[ctx.hpre, mkFVar hleg, mkFVar hfalse, mkFVar hrun] (some ctx.tok₀)
        | throwError "solveMBodySim: mbody_sim_bind_writeback failed"
      let (_, subB) ← subB.intro1P
      let (_, subB) ← subB.intro1P
      let (hrun1, subB) ← subB.intro1P
      let (hfb, subB) ← subB.intro1P
      recurse hrun1 hleg hfb subB
      let (aFV, subK) ← subK.intro1P
      let (_, subK) ← subK.intro1P
      let (_, subK) ← subK.intro1P
      let (hlegMid, subK) ← subK.intro1P
      let (hfk, subK) ← subK.intro1P
      let (_, subK) ← subK.intro1P
      let (hbt, subK) ← subK.intro1P
      let (hrun2, subK) ← subK.intro1P
      let subK ← rewriteWriteback hbt subK
      let (hrun2, hlegMid, hfk, subK) ← splitProdAndClean aFV hrun2 hlegMid hfk subK
      let subK ← reduceFrameHyps subK
      return ← recurse hrun2 hlegMid hfk subK
  -- Non-lift `MBody.bind b k`
  let [subB, subK] ← applyWithHyps goal ``mbody_sim_bind
      #[ctx.hpre, mkFVar hleg, mkFVar hfalse, mkFVar hrun] (some ctx.tok₀)
    | throwError "solveMBodySim: mbody_sim_bind failed"
  let (_, subB) ← subB.intro1P
  let (_, subB) ← subB.intro1P
  let (hrun1, subB) ← subB.intro1P
  let (hfb, subB) ← subB.intro1P
  recurse hrun1 hleg hfb subB
  let (aFV, subK) ← subK.intro1P
  let (_, subK) ← subK.intro1P
  let (_, subK) ← subK.intro1P
  let (hlegMid, subK) ← subK.intro1P
  let (hfk, subK) ← subK.intro1P
  let (_, subK) ← subK.intro1P
  let (hrun2, subK) ← subK.intro1P
  let (hrun2, hlegMid, hfk, subK) ← splitProdAndClean aFV hrun2 hlegMid hfk subK
  return ← recurse hrun2 hlegMid hfk subK

/-- Prove a mismatch using the guard and the literal matcher's default-branch premise. -/
private meta def closeScalarMismatch (goal : MVarId) (guardName : Name) : MetaM (Option Bool) :=
  goal.withContext do
    let some guard := (← getLCtx).findFromUserName? guardName | return none
    let ty := guard.type.consumeMData
    let negated := ty.isAppOfArity ``Not 1
    let proposition := if negated then ty.appArg! else ty
    let some (_, lhs, rhs) := proposition.eq? | return none
    let lhs := lhs.consumeMData
    let some scalar :=
      if lhs.isAppOfArity ``UScalar.bv 2 then some lhs.appArg!
      else match lhs with
        | .proj ``UScalar 0 value => some value
        | _ => none
      | return none
    let guardProof := guard.toExpr
    let target ← goal.getType
    if !proposition.hasFVar && !proposition.hasMVar then
      let opposite := if negated then proposition else mkApp (mkConst ``Not) proposition
      let decision ← mkAppM ``decide #[opposite]
      unless ← isDefEq decision (mkConst ``Bool.true) do return some false
      let proof ← mkDecideProof opposite
      let impossible := if negated then mkApp guardProof proof else mkApp proof guardProof
      goal.assign (← mkFalseElim target impossible)
      return some true
    for premise in ← getLCtx do
      let premiseTy := premise.type.consumeMData
      unless premiseTy.isForall && premiseTy.bindingBody!.isConstOf ``False do continue
      let some (scalarTy, left, literal) := premiseTy.bindingDomain!.eq? | continue
      unless left == scalar && scalarTy.isAppOfArity ``UScalar 1 && !literal.hasFVar do continue
      let tag := scalarTy.appArg!
      if ← withReducible (isDefEq rhs (mkApp2 (mkConst ``UScalar.bv) tag literal)) then
        if negated then return some false
        let sameBits := mkApp3 (mkConst ``UScalar.eq_equiv_bv_eq) tag scalar literal
        let eq ← mkAppM ``Iff.mpr #[sameBits, guardProof]
        goal.assign (← mkFalseElim target (mkApp premise.toExpr eq))
        return some true
    return none

private meta def solveSimConditional (recurse : SimContinuation) (ctx : SimCtx)
    (hrun hleg hfalse : FVarId) (goal : MVarId) (m rhs : Expr) : TermElabM Bool := do
  -- 7. `dite` / `ite`
  -- First, if `m` is `if h : l = r then tb h else eb h` with `l ≡ r` (e.g. after `split` substituted `0#32`),
  -- reduce `m` immediately via `evalWith_dite_pos rfl`!
  if m.isAppOfArity ``dite 5 then
    let cond := m.getArg! 1
    if let some (_, cl, cr) := cond.eq? then
      if ← withReducible (isDefEq cl cr) then
        let [sub] ← applyWithHyps goal ``mbody_sim_dite_rfl #[mkFVar hrun]
          | throwError "solveMBodySim: mbody_sim_dite_rfl failed"
        let (hrun', sub) ← sub.intro1P
        recurse hrun' hleg hfalse sub
        return true
  -- When `rhs` is a `U32` literal matcher like `nat_zero.match_1`, split struct FVar if `dR` is a field projection,
  -- else generalize `dR`, then split `m` and `split` `rhs`!
  if m.isAppOfArity ``dite 5 then
    if let some maR ← matchMatcherApp? rhs (alsoCasesOn := false) then
      let goal ← replaceRhsInGoal goal (← normTokExpr rhs)
      -- If `dR` is a structure projection `s.field` of an FVar `s` (e.g. `a.red` for `a : nbe.Slot`),
      -- split `s` via `cases` so both `m` (`a.3.bv`) and `rhs` (`a.red`) share the same FVar!
      if let some dR := maR.discrs[0]? then
        let structFV? : Option FVarId :=
          match dR.cleanupAnnotations with
          | .proj _ _ (.fvar fv) => some fv
          | .app (.const _ _) (.fvar fv) => some fv
          | _ => none
        if let some sfv := structFV? then
          let sTy ← goal.withContext do whnfR (← sfv.getType)
          if isStructure (← getEnv) (sTy.getAppFn.constName?.getD .anonymous) then
            let #[sg] ← goal.cases sfv | throwError "solveMBodySim: struct split failed"
            let sub := sg.mvarId
            let mapFV (old : FVarId) :=
              match sg.subst.apply (mkFVar old) with | .fvar fid => fid | _ => old
            let hrunN := mapFV hrun
            let hlegN := mapFV hleg
            let hfalseN := mapFV hfalse
            let (hrunN', sub) ← sub.withContext do
              let ht' ← dsimpClean (← instantiateMVars (← hrunN.getType))
              let gt' ← dsimpProdTok (← instantiateMVars (← sub.getType))
              let (hrunN', sub) ← retypeReducedHyp sub hrunN ht'
              let sub ← sub.withContext do sub.change gt' (checkDefEq := false)
              return (hrunN', sub)
            recurse hrunN' hlegN hfalseN sub
            return true
      let (hrunUse, hlegUse, hfalseUse, goal) ← goal.withContext do
        if let some dR := maR.discrs[0]? then
          if !dR.isFVar then
            let (reverted, g1) ← goal.revert #[hrun, hleg, hfalse]
            let (_, g2) ← g1.generalize #[{ expr := dR, xName? := `uval, hName? := some `huval }]
            let (reintros, g3) ← g2.introNP reverted.size
            let getNew (old : FVarId) := reintros[reverted.idxOf? old |>.getD 0]!
            return (getNew hrun, getNew hleg, getNew hfalse, g3)
        return (hrun, hleg, hfalse, goal)
      let [subT, subE] ← applyWithHyps goal ``mbody_sim_dite_split #[mkFVar hrunUse] (some ctx.tok₀)
        | throwError "solveMBodySim: mbody_sim_dite_split failed"
      for sub in [subT, subE] do
        let guardName ← mkFreshUserName `simGuard
        let (_, sub) ← sub.intro guardName
        let (hrun', sub) ← sub.intro1P
        let subs ← Tactic.run sub do
          evalTactic (← `(tactic| split))
        for s in subs do
          -- Try to close impossible branch (saving/restoring state if it doesn't close completely!)
          let closed ← match ← closeScalarMismatch s guardName with
            | some closed => pure closed
            | none => s.withContext do
                let saved ← saveState
                try
                  let rem ← Tactic.run s do
                    evalTactic (← `(tactic| first | contradiction | (exfalso; simp_all [UScalar.ext_iff, UScalar.mk.injEq]) | (exfalso; grind)))
                  if rem.isEmpty then
                    pure true
                  else
                    restoreState saved
                    pure false
                catch _ =>
                  restoreState saved
                  pure false
          unless closed do
            let (hrunN, hlegN, hfalseN, s') ← s.withContext do
              -- Re-locate `hrun`, `hleg`, `hfalse` after `split` in case `split` substituted variables
              let mut hrunF := hrun'
              let mut hlegF := hlegUse
              let mut hfalseF := hfalseUse
              for ld in ← getLCtx do
                if ld.isImplementationDetail then continue
                let t ← instantiateMVars ld.type
                if let some (_, l, _) := t.eq? then
                  if l.consumeMData.isAppOf ``MBody.evalWith then hrunF := ld.fvarId
                else if t.isAppOf ``AllReplies then hlegF := ld.fvarId
                else if t.isForall && t.bindingBody!.isForall then
                  if t.bindingBody!.bindingBody!.isAppOf ``AllFalsePolls then hfalseF := ld.fvarId
              let ht' ← dsimpClean (← instantiateMVars (← hrunF.getType))
              let gt' ← dsimpProdTok (← instantiateMVars (← s.getType))
              let (hrunN, s1) ← retypeReducedHyp s hrunF ht'
              let s2 ← s1.withContext do s1.change gt' (checkDefEq := false)
              return (hrunN, hlegF, hfalseF, s2)
            recurse hrunN hlegN hfalseN s'
      return true
  if m.isAppOfArity ``dite 5 && rhs.isAppOfArity ``dite 5 then
    let goal ← replaceRhsInGoal goal (← normTokExpr rhs)
    let [subT, subE] ← applyWithHyps goal ``mbody_sim_dite #[mkFVar hrun] (some ctx.tok₀)
      | throwError "solveMBodySim: mbody_sim_dite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (hrun', sub) ← sub.intro1P
      recurse hrun' hleg hfalse sub
    return true
  if m.isAppOfArity ``dite 5 && rhs.isAppOfArity ``ite 5 then
    let goal ← replaceRhsInGoal goal (← normTokExpr rhs)
    let [subT, subE] ← applyWithHyps goal ``mbody_sim_dite_ite #[mkFVar hrun] (some ctx.tok₀)
      | throwError "solveMBodySim: mbody_sim_dite_ite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (hrun', sub) ← sub.intro1P
      recurse hrun' hleg hfalse sub
    return true
  if m.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5 then
    let goal ← replaceRhsInGoal goal (← normTokExpr rhs)
    let [subT, subE] ← applyWithHyps goal ``mbody_sim_ite #[mkFVar hrun] (some ctx.tok₀)
      | throwError "solveMBodySim: mbody_sim_ite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (hrun', sub) ← sub.intro1P
      recurse hrun' hleg hfalse sub
    return true
  -- If `m` is `dite` while `rhs` is already reduced (e.g. after `split` introduced `huval : a.red = 4294967295#u32`),
  -- split `m` via `mbody_sim_dite_split` and discharge the impossible branch!
  if m.isAppOfArity ``dite 5 && !(rhs.isAppOfArity ``dite 5 || rhs.isAppOfArity ``ite 5) then
    let [subT, subE] ← applyWithHyps goal ``mbody_sim_dite_split #[mkFVar hrun] (some ctx.tok₀)
      | throwError "solveMBodySim: mbody_sim_dite_split (reduced rhs) failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (hrun', sub) ← sub.intro1P
      let closed ← sub.withContext do
        let saved ← saveState
        try
          let rem ← Tactic.run sub do
            evalTactic (← `(tactic| first | contradiction | (exfalso; simp_all [UScalar.ext_iff, UScalar.mk.injEq]) | (exfalso; grind)))
          if rem.isEmpty then pure true else do restoreState saved; pure false
        catch _ => do restoreState saved; pure false
      unless closed do
        recurse hrun' hleg hfalse sub
    return true
  return false

/-- Core lockstep recursive solver for `MBody` false-poll simulation + `TEUCFrame`. -/
private meta partial def solveMBodySim (parts : ProofParts) (fuel : Nat) (ctx : SimCtx)
    (hrun : FVarId) (hleg : FVarId) (hfalse : FVarId) (goal : MVarId) : TermElabM Unit :=
  goal.withContext do
    unless ← parts.takeStep do
      let names := #[(ctx.t₀.fvarId!, `simTerms), (ctx.env₀.fvarId!, `simEnv),
        (ctx.ctx₀.fvarId!, `simContext), (ctx.tok₀.fvarId!, `simToken), (ctx.hst.fvarId!, `simStatic),
        (ctx.hcc.fvarId!, `simCalls), (hrun, `simRun), (hleg, `simLegal), (hfalse, `simPolls)]
      return ← parts.defer names goal
    if fuel == 0 then
      throwError "solveMBodySim: out of fuel on\n  hrun: {← hrun.getType}\n  goal: {← goal.getType}"
    let fuel := fuel - 1
    let liftParts := { parts with steps := if ctx.splitLifts then parts.steps else none }
    let hTy ← instantiateMVars (← hrun.getType)
    let gTy ← instantiateMVars (← goal.getType)
    let (m0, q, w, rest) ← parseEvalWithEq hTy
    let m := stripMDataHead m0
    unless gTy.isAppOfArity ``And 2 do
      throwError "solveMBodySim: expected And goal, got {gTy}"
    let eqPart := gTy.getArg! 0
    let some (_, rhs0, _) := eqPart.eq? | throwError "solveMBodySim: expected Eq in And.left, got {eqPart}"
    let rhs := stripMDataHead rhs0

    -- 1. `let` expressions
    if m.isLet then
      let m' := m.letBody!.instantiate1 m.letValue!
      let (hrun', goal) ← replaceMBodyInRun goal hrun m'
      return ← solveMBodySim parts fuel ctx hrun' hleg hfalse goal
    if rhs.isLet then
      let rhs' := rhs.letBody!.instantiate1 rhs.letValue!
      let goal ← replaceRhsInGoal goal rhs'
      return ← solveMBodySim parts fuel ctx hrun hleg hfalse goal

    -- 2. `Aeneas.Std.uncurry` on `rhs`, or higher-order combinators (`guarded`, `under`, `FnOnce.call_once`)
    if rhs.isAppOf ``Aeneas.Std.uncurry then
      let [sub] ← applyWithHyps goal ``mbody_sim_uncurry_rhs #[]
        | throwError "solveMBodySim: mbody_sim_uncurry_rhs failed"
      return ← solveMBodySim parts fuel ctx hrun hleg hfalse sub
    if rhs.isAppOf ``nbe.Engine.guarded || rhs.isAppOf ``nbe.Engine.under then
      if let some rhs' ← unfoldDefinition? rhs then
        let goal ← replaceRhsInGoal goal rhs'.cleanupAnnotations
        return ← solveMBodySim parts fuel ctx hrun hleg hfalse goal
    if rhs.isAppOf ``core.ops.function.FnOnce.call_once then
      let args := rhs.getAppArgs
      if args.size ≥ 4 then
        let inst ← whnf args[3]!
        if inst.isAppOf ``core.ops.function.FnOnce.mk then
          let field := inst.getArg! 3
          let rhs' := (mkAppN field (args.extract 4 args.size)).headBeta
          let goal ← replaceRhsInGoal goal rhs'.cleanupAnnotations
          return ← solveMBodySim parts fuel ctx hrun hleg hfalse goal

    -- 2b. `MBody.bind (MBody.lift (Result.ok v)) k` when `rhs` is NOT a `bind`
    if m.isAppOf ``MBody.bind then
      let mArgs := m.getAppArgs
      let b := mArgs[mArgs.size - 2]!.consumeMData.headBeta
      if b.isAppOf ``MBody.lift then
        let m0 := b.getAppArgs.back!.consumeMData.headBeta
        if m0.isAppOf ``Result.ok &&
           !(rhs.isAppOf ``Aeneas.Std.bind || rhs.isAppOf ``Bind.bind) then
          let [sub] ← applyWithHyps goal ``mbody_sim_bind_lift_ok #[mkFVar hrun]
            | throwError "solveMBodySim: mbody_sim_bind_lift_ok failed"
          let (hrun2, sub) ← sub.intro1P
          return ← solveMBodySim parts fuel ctx hrun2 hleg hfalse sub

    -- 3. `MBody.lift m0`
    if m.isAppOf ``MBody.lift then
      let [subTok, subWF] ← applyWithHyps goal ``mbody_sim_lift #[mkFVar hrun] (some ctx.tok₀)
        | throwError "solveMBodySim: mbody_sim_lift failed"
      let (hm1, subTok) ← subTok.intro1P
      subTok.withContext do
        let m0 := m.getAppArgs.back!
        let rTy := (← whnfR (← inferType m0)).appArg!
        let rhsNorm ← normTokExpr rhs
        if !(mentionsTokenTy rTy) && (← withReducible (isDefEq m0 rhsNorm)) then
          if ← isDefEq (← hm1.getType) (← subTok.getType) then
            subTok.assign (mkFVar hm1)
          else
            solveLiftTok liftParts 60 ctx.tok₀ hm1 subTok
        else
          solveLiftTok liftParts 60 ctx.tok₀ hm1 subTok
      let (hm2, subWF) ← subWF.intro1P
      solveLiftTEUC liftParts 60 ctx.t₀ ctx.env₀ ctx.ctx₀ hm2 subWF
      return

    -- 4. `MBody.ofBody extBody`
    if m.isAppOf ``MBody.ofBody then
      let extBody := m.getAppArgs.back!.consumeMData.headBeta
      let some extFn := extBody.getAppFn.constName?
        | throwError "solveMBodySim: MBody.ofBody non-const {extBody}"
      let lemName := extSimThmName extFn
      let env ← getEnv
      unless env.contains lemName do
        throwError "solveMBodySim: missing ext_sim lemma {lemName} for {extFn}"
      let hrunBody ← mkAppM ``MBody.evalWith_ofBody_ok #[mkFVar hrun]
      let hrunBodyTy ← instantiateMVars (← inferType hrunBody)
      let lem ← mkConstWithFreshMVarLevels lemName
      let (mvars, _, concl) ← forallMetaTelescope (← inferType lem)
      let goal ← replaceRhsInGoal goal (← normTokExpr rhs)
      let gTy' ← instantiateMVars (← goal.getType)
      -- Supply `hrunBody`, `hst`, `tok₀`, `hleg`, `hfalse` by type matching, then unify `concl` with `gTy'`!
      for cand in #[hrunBody, ctx.hst, ctx.tok₀, mkFVar hleg, mkFVar hfalse] do
        let cTy ← instantiateMVars (← inferType cand)
        for mv in mvars do
          let mv ← instantiateMVars mv
          if mv.isMVar then
            let mTy ← instantiateMVars (← inferType mv)
            if ← isDefEq mTy cTy then
              mv.mvarId!.assign cand
              break
      let concl' ← instantiateMVars concl
      unless ← isDefEq concl' gTy' do
        throwError "solveMBodySim: ext_sim {lemName} conclusion mismatch\n  concl: {concl'}\n  goal:  {gTy'}\n  hrunBody: {hrunBodyTy}"
      -- Prove any remaining Prop mvars (like `TEUCFrame.holds`) via `proveTEUC` (plus `t.scope = t₀.scope` via `congrArg`)
      for mv in mvars do
        let mv ← instantiateMVars mv
        if mv.isMVar then
          let mTy ← instantiateMVars (← inferType mv)
          if ← isProp mTy then
            if let some p ← proveTEUC mTy then
              mv.mvarId!.assign p
            else
              let mTyU ← withTransparency .instances (whnf mTy)
              if let some (_, l, r) := mTyU.eq? then
                if l.isAppOf ``term.Terms.scope && r.isAppOf ``term.Terms.scope then
                  if let some ht ← proveTEUC (← mkEq l.appArg! r.appArg!) then
                    mv.mvarId!.assign (← mkCongrArg (mkConst ``term.Terms.scope) ht)
      let prf ← instantiateMVars (mkAppN lem mvars)
      if ← hasAssignableMVar prf then
        throwError "solveMBodySim: ext_sim {lemName} left unassigned mvars in {prf}"
      goal.assign prf
      return

    -- 5. `MBody.call j arg`
    if m.isAppOf ``MBody.call then
      let mArgs := m.getAppArgs
      let j := mArgs[mArgs.size - 2]!
      let arg := mArgs[mArgs.size - 1]!
      let hccCall ← mkAppM ``MBody.evalWith_call_ok #[mkFVar hrun]
      let hspec := mkAppN ctx.hcc #[j, arg, q, w, rest, hccCall]
      let himp := mkProj ``And 1 hspec
      let h1 := mkApp2 himp (mkFVar hleg) (mkFVar hfalse)
      let h1Ty ← whnf (← inferType h1)
      -- Keep the frame instance visible so trivial tuple components can be skipped.
      let inTeuc ← reduceFin147Table h1Ty.bindingDomain!
      let some hTeucPrf ← proveTEUC inTeuc
        | throwError "solveMBodySim: MBody.call {j}: cannot prove L014InTEUC:\n  {inTeuc}"
      let prf := mkApp h1 hTeucPrf
      let goal ← replaceRhsInGoal goal (← normTokExpr rhs)
      -- The kernel checks the source application against the member's postcondition.
      goal.assign prf
      return

    if m.isAppOf ``MBody.bind &&
       (rhs.isAppOf ``Aeneas.Std.bind || rhs.isAppOf ``Bind.bind) then
      return ← solveSimBind liftParts (solveMBodySim parts fuel ctx) ctx hrun hleg hfalse goal m rhs

    if ← solveSimConditional (solveMBodySim parts fuel ctx) ctx hrun hleg hfalse goal m rhs then
      return

    -- 8. Matcher / `casesOn` / `.rec` on `m`
    if let some d ← findElimScrutee? m then
      let goal ← replaceRhsInGoal goal (← normTokExpr rhs)
      -- If `d` is a projection of a pair FVar `p`, split `p` directly so `setTok` distributes cleanly
      let splitFVar? : Option FVarId :=
        if d.isFVar then some d.fvarId!
        else if (d.isAppOf ``Prod.fst || d.isAppOf ``Prod.snd) && d.appArg!.isFVar then
          some d.appArg!.fvarId!
        else if let .proj record field (.fvar fvar) := d then
          if record == ``Prod && field < 2 then some fvar else none
        else none
      let (discrFVar, hrunUse, hlegUse, hfalseUse, goal) ← goal.withContext do
        if let some fv := splitFVar? then
          return (fv, hrun, hleg, hfalse, goal)
        -- Frame facts about the scrutinee follow it into the cases.
        let frames ← (← getLCtx).foldlM (init := #[]) fun acc ld => do
          if ld.isImplementationDetail || ld.fvarId == hrun || ld.fvarId == hleg || ld.fvarId == hfalse then
            return acc
          let ty ← instantiateMVars ld.type
          if ty.isAppOf ``TEUCFrame.holds && (ty.find? (· == d)).isSome then return acc.push ld.fvarId
          return acc
        let (reverted, g1) ← goal.revert (#[hrun, hleg, hfalse] ++ frames)
        let (fvs, g2) ← g1.generalize #[{ expr := d, xName? := `discr, hName? := some `hdiscr }]
        let (reintros, g3) ← g2.introNP reverted.size
        let getNew (old : FVarId) := reintros[reverted.idxOf? old |>.getD 0]!
        return (fvs[0]!, getNew hrun, getNew hleg, getNew hfalse, g3)
      let subgoals ← goal.cases discrFVar
      for sg in subgoals do
        let sub := sg.mvarId
        let mapFV (old : FVarId) :=
          match sg.subst.apply (mkFVar old) with | .fvar fid => fid | _ => old
        let hrunN := mapFV hrunUse
        let hlegN := mapFV hlegUse
        let hfalseN := mapFV hfalseUse
        let (hrunN', sub) ← sub.withContext do
          let ht ← instantiateMVars (← hrunN.getType)
          let gt ← instantiateMVars (← sub.getType)
          let ht' ← dsimpClean ht
          let gt' ← dsimpProdTok gt
          let (hrunN', sub) ← retypeReducedHyp sub hrunN ht'
          let sub ← sub.withContext do sub.change gt' (checkDefEq := false)
          return (hrunN', sub)
        solveMBodySim parts fuel ctx hrunN' hlegN hfalseN sub
      return

    -- 9. Fallback: unfold matcher head if `m` is an opaque matcher
    if let some fnName := m.getAppFn.constName? then
      if (← isMatcher fnName) then
        let some m' ← unfoldDefinition? m | throwError "cannot unfold m matcher {fnName}"
        let rhs' := (← unfoldDefinition? rhs).getD rhs
        let (hrun', goal) ← replaceMBodyInRun goal hrun m'
        let goal ← replaceRhsInGoal goal rhs'
        return ← solveMBodySim parts fuel ctx hrun' hleg hfalse goal

    throwError "solveMBodySim: stuck on\n  m fn: {m.getAppFn} ({m.getAppArgs.size})\n  rhs fn: {rhs.getAppFn} ({rhs.getAppArgs.size})\n  m:   {m}\n  rhs: {rhs}"

private meta def startSimProof (splitLifts : Bool) (parts : ProofParts) (owner : Name) : TermElabM (Expr × Expr) := do
  let memName := owner ++ `member
  let srcName := owner.replacePrefix `Leap.Host.Twin.Body .anonymous
  let fin150 := mkApp (mkConst ``Fin) (mkNatLit 150)
  let kFin := mkConst (owner ++ `index)
  let outK := mkApp (mkConst ``Out) kFin
  let memK := mkApp (mkConst ``members) kFin
  let ccTy ← withLocalDeclD `i fin150 fun i => do
    mkForallFVars #[i] (← mkArrow (mkApp (mkConst ``In) i)
      (mkApp2 (mkConst ``Core) (mkConst ``pureSignature) (mkApp (mkConst ``Out) i)))
  let thmTy ←
    withLocalDeclD `own (← mkAppM ``Option #[mkConst ``InputId]) fun own =>
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ =>
    withLocalDeclD `tok₀ (mkConst ``limits.CancelToken) fun tok₀ =>
    withLocalDeclD `hst (mkApp2 (mkConst ``StaticTransferWF) t₀ env₀) fun hst =>
    withLocalDeclD `x (mkApp (mkConst ``In) kFin) fun x =>
    withLocalDeclD `cc ccTy fun cc => do
      let hccTy ←
        withLocalDeclD `j fin150 fun j =>
        withLocalDeclD `y (mkApp (mkConst ``In) j) fun y =>
        withLocalDeclD `q (mkApp (mkConst ``Cursor) (mkConst ``pureSignature)) fun q =>
        withLocalDeclD `w (mkApp (mkConst ``Out) j) fun w =>
        withLocalDeclD `rest (mkApp (mkConst ``Cursor) (mkConst ``pureSignature)) fun rest => do
          let eqTy ← mkEq (mkApp3 cc j y q) (← mkAppM ``Result.ok #[← mkAppM ``Prod.mk #[w, rest]])
          let specTy := mkAppN (mkConst ``L014Spec) #[own, t₀, env₀, ctx₀, tok₀, j, y, q, w, rest]
          mkForallFVars #[j, y, q, w, rest] (← mkArrow eqTy specTy)
      withLocalDeclD `hcc hccTy fun hcc =>
      withLocalDeclD `q (mkApp (mkConst ``Cursor) (mkConst ``pureSignature)) fun q =>
      withLocalDeclD `w outK fun w =>
      withLocalDeclD `rest (mkApp (mkConst ``Cursor) (mkConst ``pureSignature)) fun rest => do
        let mx := mkApp memK x
        let runTy ← mkEq
          (← mkAppM ``MBody.evalWith #[cc, mx, ← mkAppM ``MBody.entry #[mx], q])
          (← mkAppM ``Result.ok #[← mkAppM ``Prod.mk #[w, rest]])
        let specTy := mkAppN (mkConst ``L014Spec) #[own, t₀, env₀, ctx₀, tok₀, kFin, x, q, w, rest]
        mkForallFVars #[own, t₀, env₀, ctx₀, tok₀, hst, x, cc, hcc, q, w, rest]
          (← mkArrow runTy specTy)

  let mvar ← mkFreshExprMVar thmTy
  let (fvs, g0) ← mvar.mvarId!.introNP 13
  let t₀ := mkFVar fvs[1]!
  let env₀ := mkFVar fvs[2]!
  let ctx₀ := mkFVar fvs[3]!
  let tok₀ := mkFVar fvs[4]!
  let hst := mkFVar fvs[5]!
  let hcc := mkFVar fvs[8]!
  let xFV := fvs[6]!
  let hrunFV := fvs[12]!

  let [gPre, gMain] ← g0.apply (mkConst ``And.intro)
    | throwError "derive_l014_step {owner}: And.intro failed"

  -- 1. Prefix half: `member_prefix`
  let hpre ← g0.withContext do
    forallTelescope (← inferType hcc) fun args =>
      Function.const Expr (mkLambdaFVars args (mkProj ``And 0 (mkAppN hcc args)))
  gPre.withContext do
    let [] ← applyWithHyps gPre ``member_prefix #[hpre, mkFVar hrunFV]
      | throwError "derive_l014_step {owner}: member_prefix left subgoals"

  -- 2. Simulation half
  let (hlegFV, gMain) ← gMain.intro1P
  let (hfalseFV, gMain) ← gMain.intro1P
  let (hteucFV, gMain) ← gMain.intro1P
  gMain.withContext do
    -- Unfold `members k x` one step via `memName` (NEVER `whnf`, which unfolds `MBody.bind` into `MBody.mk`!)
    let srcConst := mkConst srcName
    let arity ← forallTelescope (← inferType srcConst) fun xs _ => pure xs.size
    let memConst := mkConst memName
    let memArity ← forallTelescope (← inferType memConst) fun xs _ => pure xs.size
    let xMemArgs ← unpackTuple (mkFVar xFV) memArity
    let m1 := mkAppN memConst xMemArgs
    let m2 ← match ← unfoldDefinition? m1 with | some v => pure v | none => pure m1
    let (hrun1, gMain) ← replaceMBodyInRun gMain hrunFV m2
    -- Unfold `L014InTEUC` in `hteucFV`
    let teucTy ← whnf (← reduceFin147Table (← instantiateMVars (← hteucFV.getType)))
    let (_, gMain) ← retypeReducedHyp gMain hteucFV teucTy
    -- Unfold `L014OutPost` in `gMain`, then unfold `srcName` one step via `.eq_def`!
    -- Build `srcArgs` directly per component (only wrapping token-bearing components with `setTok`)
    -- so 50+ tuple members like `projection_type_loop0` never create giant nested `setTok` projections!
    let gTy0 ← whnf (← reduceFin147Table (← instantiateMVars (← gMain.getType)))
    let gMain ← gMain.withContext do gMain.change gTy0 (checkDefEq := false)
    let xSrcArgs ← unpackTuple (mkFVar xFV) arity
    let srcArgs ← xSrcArgs.mapM fun xi => do
      let xiTy ← inferType xi
      if mentionsTokenTy xiTy then
        mkAppM ``HasWithToken.setTok #[tok₀, xi]
      else
        pure xi
    let rhsSrc := mkAppN srcConst srcArgs
    let gMain ← replaceRhsInGoal gMain rhsSrc
    let srcEqDef := srcName ++ `eq_def
    let gMain ← gMain.withContext do
      if (← getEnv).contains srcEqDef then
        let eqLem ← mkConstWithFreshMVarLevels srcEqDef
        let eqProof := mkAppN eqLem srcArgs
        let eqTy ← whnfR (← instantiateMVars (← inferType eqProof))
        let some (_, _, rhsBody) := eqTy.consumeMData.eq?
          | throwError "derive_l014_step {owner}: bad eq_def (fn={eqTy.getAppFn}, n={eqTy.getAppArgs.size}) {eqTy}"
        let rhsBody ← match ← Leap.Host.DeriveBodies.openHelperOf? srcName with
          | none => pure rhsBody
          | some helper =>
            unless rhsBody.getAppFn.isConstOf helper do
              throwError "derive_l014_step {owner}: expected unfolding to call {helper}"
            let some body := (← getConstInfo helper).value?
              | throwError "derive_l014_step {owner}: missing open body {helper}"
            pure (mkAppN body rhsBody.getAppArgs).cleanupAnnotations.headBeta
        let gTyNow ← instantiateMVars (← gMain.getType)
        let newEq ← mkEq rhsBody (gTyNow.getArg! 0 |>.getArg! 2)
        let newGoalTy ← mkAppM ``And #[newEq, gTyNow.getArg! 1]
        let newMVar ← mkFreshExprMVar newGoalTy
        let rwPrf ← mkAppM ``And.intro #[
          ← mkEqTrans eqProof (mkProj ``And 0 newMVar),
          mkProj ``And 1 newMVar
        ]
        gMain.assign rwPrf
        return newMVar.mvarId!
      else
        let some rhsBody ← unfoldDefinition? rhsSrc | throwError "derive_l014_step {owner}: cannot unfold {srcName}"
        replaceRhsInGoal gMain rhsBody
    let ctx : SimCtx := { splitLifts, t₀, env₀, ctx₀, tok₀, hst, hpre, hcc }
    solveMBodySim parts 400 ctx hrun1 hlegFV hfalseFV gMain
  return (thmTy, ← instantiateMVars mvar)

private meta def resumeSimProof (splitLifts : Bool) (parts : ProofParts) (ty : Expr) : TermElabM Expr := do
  let proof ← mkFreshExprMVar ty
  let (_, goal) ← proof.mvarId!.introNP ty.getForallArity
  goal.withContext do
    let arg (binderName : Name) : TermElabM Expr := return (← getLocalDeclFromUserName binderName).toExpr
    let lctx ← getLCtx
    if let some run := lctx.findFromUserName? `simFrameRun then
      return ← solveLiftTEUC parts 60 (← arg `simTerms) (← arg `simEnv) (← arg `simContext) run.fvarId goal
    if let some run := lctx.findFromUserName? `simPureRun then
      return ← solvePureTokenStep parts 120 (← arg `simToken) run.fvarId goal
    if let some run := lctx.findFromUserName? `simLiftRun then
      return ← solveLiftTok parts 60 (← arg `simToken) run.fvarId goal
    let hcc ← arg `simCalls
    let hpre ← forallTelescope (← inferType hcc) fun args _ =>
      mkLambdaFVars args (mkProj ``And 0 (mkAppN hcc args))
    let ctx : SimCtx := {
      splitLifts
      t₀ := ← arg `simTerms
      env₀ := ← arg `simEnv
      ctx₀ := ← arg `simContext
      tok₀ := ← arg `simToken
      hst := ← arg `simStatic
      hcc, hpre }
    solveMBodySim parts 400 ctx (← arg `simRun).fvarId! (← arg `simLegal).fvarId!
      (← arg `simPolls).fvarId! goal
  instantiateMVars proof

private meta def deriveL014Step (owner : Name) (steps : Option Nat) (splitLifts : Bool) : TermElabM Unit := do
  let theoremName := `Layered.Stateful.EvalPollSim.L014.Step ++ l014MemberKey owner
  assembleProofParts theoremName steps (startSimProof splitLifts · owner) (resumeSimProof splitLifts)

/-- Derive the false-poll induction step for the selected evaluator member. -/
elab "derive_l014_step " key:ident : command => liftTermElabM do
  deriveL014Step (← l014MemberOwner key) none false

/-- Factor a false-poll step through its remaining run continuations. With `including_lifts`,
count the token and frame proof steps inside each lifted computation as well. -/
elab "split_l014_step " key:ident steps:num lifts:(" including_lifts")? : command => liftTermElabM do
  let count := steps.getNat
  if count == 0 then throwErrorAt steps "a proof segment needs at least one solver step"
  deriveL014Step (← l014MemberOwner key) (some count) lifts.isSome

/-! ### 3. Direct proofs for `conv_lambdas`, `conv_pis` and their closure writebacks -/

theorem Step.Engine.conv_lambdas (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (tok₀ : limits.CancelToken) (_ : StaticTransferWF t₀ env₀)
    (x : In Engine.conv_lambdas.index) :
    MBodySpec (L014Spec own t₀ env₀ ctx₀ tok₀)
      (L014Spec own t₀ env₀ ctx₀ tok₀ Engine.conv_lambdas.index x)
      (members Engine.conv_lambdas.index x) := by
  intro cc hcc q w rest run
  refine ⟨member_prefix (fun j y q w mid h => (hcc j y q w mid h).1) _ _ run, ?_⟩
  intro hleg hfalse hteuc
  rw [show members Engine.conv_lambdas.index = Engine.conv_lambdas.member from
    member_eq% Engine.conv_lambdas.index] at run
  rcases x with ⟨self, vx, vy⟩
  rcases w with ⟨wres, wen⟩
  change TEUCFrame.holds t₀ env₀ ctx₀ (self, vx, vy) at hteuc
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.member at run
  obtain ⟨⟨res, c, b0, b1, back2⟩, mid, hcall, hlift⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hliftEq, rfl⟩ := MBody.evalWith_lift_ok hlift
  have hcall' := MBody.evalWith_call_ok hcall
  have hspec := (hcc Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
    ((vx, vy, self, self.d), PUnit.unit) q (res, c, b0, b1, back2) rest hcall').2
    hleg hfalse ⟨hteuc.1, trivial⟩
  obtain ⟨⟨b0', b1', hsrcWriteback⟩, hteucBack, hbackTok⟩ := hspec
  change nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
      (vx, vy, withToken tok₀ self, self.d) () =
      Result.ok (res, HasWithToken.setTok tok₀ c, b0', b1', back2) at hsrcWriteback
  change nbe.Engine.conv_lambdas (withToken tok₀ self) vx vy =
      Result.ok (wres, withToken tok₀ wen) ∧
    TEUCFrame.holds t₀ env₀ ctx₀ (wres, wen)
  rw [nbe.Engine.conv_lambdas.eq_def]
  dsimp only [nbe.Engine.conv_lambdas_open]
  change (do
    let (res', c', _, _, call_mut_back) ←
      nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
        (vx, vy, withToken tok₀ self, self.d) ()
    let (_, _, self1, _) := call_mut_back c'
    Result.ok (res', { self1 with d := self.d })) = Result.ok (wres, withToken tok₀ wen) ∧
    TEUCFrame.holds t₀ env₀ ctx₀ (wres, wen)
  rw [hsrcWriteback, bind_ok]
  dsimp only at hbackTok
  change Result.ok (res, { (back2 (HasWithToken.setTok tok₀ c)).2.2.1 with d := self.d }) =
      Result.ok (wres, withToken tok₀ wen) ∧
    TEUCFrame.holds t₀ env₀ ctx₀ (wres, wen)
  rw [hbackTok]
  change Result.ok (res, { (back2 c).2.2.1 with d := self.d }) = Result.ok (wres, wen) at hliftEq
  cases Result.ok_injective hliftEq
  exact ⟨rfl, trivial, hteucBack.1, hteucBack.2.1, hteucBack.2.2.1, hteucBack.2.2.2.1, hteucBack.2.2.2.2⟩

theorem Step.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (tok₀ : limits.CancelToken) (_ : StaticTransferWF t₀ env₀)
    (x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (L014Spec own t₀ env₀ ctx₀ tok₀)
      (L014Spec own t₀ env₀ ctx₀ tok₀ Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x)
      (members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro cc hcc q w rest run
  refine ⟨member_prefix (fun j y q w mid h => (hcc j y q w mid h).1) _ _ run, ?_⟩
  intro hleg hfalse hteuc
  rw [show members Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index = Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member from
    member_eq% Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  rcases x with ⟨⟨v, v1, e, i⟩, ⟨⟩⟩
  have he : TEUCFrame.holds t₀ env₀ ctx₀ e := hteuc.1
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member at run
  dsimp only at run
  obtain ⟨⟨r, v2, v3, e1⟩, mid, hcall, hlift⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hliftEq, rfl⟩ := MBody.evalWith_lift_ok hlift
  have hcall' := MBody.evalWith_call_ok hcall
  have hspec := (hcc Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index
    (v, v1, e, i) q (r, v2, v3, e1) rest hcall').2
    hleg hfalse ⟨trivial, trivial, he, trivial⟩
  obtain ⟨hsrcLoop, hteucLoop⟩ := hspec
  change nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
      v v1 (withToken tok₀ e) i = Result.ok (r, v2, v3, withToken tok₀ e1) at hsrcLoop
  cases Result.ok_injective hliftEq
  change (∃ b b1, nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
      (v, v1, withToken tok₀ e, i) () =
      Result.ok (r, (v2, v3, withToken tok₀ e1, i), b, b1,
        fun c1 => let (_, _, e2, _) := c1; (v, v1, e2, i))) ∧
    TEUCFrame.holds t₀ env₀ ctx₀ e1 ∧
    (v, v1, withToken tok₀ e1, i) = (v, v1, withToken tok₀ e1, i)
  refine ⟨⟨fun c1 => let (v4, _, _, _) := c1; (v4, v1, withToken tok₀ e, i),
    fun c1 => let (_, v4, _, _) := c1; (v, v4, withToken tok₀ e, i), ?_⟩,
    hteucLoop.2.2.2, rfl⟩
  refine Eq.trans
    (nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.eq_def
      (v, v1, withToken tok₀ e, i) ()) ?_
  dsimp only [nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_open]
  change (do
    let (r', v2', v3', e1') ←
      nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
        v v1 (withToken tok₀ e) i
    Result.ok (r', (v2', v3', e1', i), _, _, _)) = _
  rw [hsrcLoop]
  exact bind_ok (r, v2, v3, withToken tok₀ e1) _

theorem Step.Engine.conv_pis (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (tok₀ : limits.CancelToken) (_ : StaticTransferWF t₀ env₀)
    (x : In Engine.conv_pis.index) :
    MBodySpec (L014Spec own t₀ env₀ ctx₀ tok₀)
      (L014Spec own t₀ env₀ ctx₀ tok₀ Engine.conv_pis.index x)
      (members Engine.conv_pis.index x) := by
  intro cc hcc q w rest run
  refine ⟨member_prefix (fun j y q w mid h => (hcc j y q w mid h).1) _ _ run, ?_⟩
  intro hleg hfalse hteuc
  rw [show members Engine.conv_pis.index = Engine.conv_pis.member from
    member_eq% Engine.conv_pis.index] at run
  rcases x with ⟨self, vx, vy⟩
  rcases w with ⟨wres, wen⟩
  change TEUCFrame.holds t₀ env₀ ctx₀ (self, vx, vy) at hteuc
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.member at run
  obtain ⟨⟨res, c, b0, b1, back2⟩, mid, hcall, hlift⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hliftEq, rfl⟩ := MBody.evalWith_lift_ok hlift
  have hcall' := MBody.evalWith_call_ok hcall
  have hspec := (hcc Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index
    ((vx, vy, self, self.d), PUnit.unit) q (res, c, b0, b1, back2) rest hcall').2
    hleg hfalse ⟨hteuc.1, trivial⟩
  obtain ⟨⟨b0', b1', hsrcWriteback⟩, hteucBack, hbackTok⟩ := hspec
  change nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
      (vx, vy, withToken tok₀ self, self.d) () =
      Result.ok (res, HasWithToken.setTok tok₀ c, b0', b1', back2) at hsrcWriteback
  change nbe.Engine.conv_pis (withToken tok₀ self) vx vy =
      Result.ok (wres, withToken tok₀ wen) ∧
    TEUCFrame.holds t₀ env₀ ctx₀ (wres, wen)
  rw [nbe.Engine.conv_pis.eq_def]
  dsimp only [nbe.Engine.conv_pis_open]
  change (do
    let (res', c', _, _, call_mut_back) ←
      nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
        (vx, vy, withToken tok₀ self, self.d) ()
    let (_, _, self1, _) := call_mut_back c'
    Result.ok (res', { self1 with d := self.d })) = Result.ok (wres, withToken tok₀ wen) ∧
    TEUCFrame.holds t₀ env₀ ctx₀ (wres, wen)
  rw [hsrcWriteback, bind_ok]
  dsimp only at hbackTok
  change Result.ok (res, { (back2 (HasWithToken.setTok tok₀ c)).2.2.1 with d := self.d }) =
      Result.ok (wres, withToken tok₀ wen) ∧
    TEUCFrame.holds t₀ env₀ ctx₀ (wres, wen)
  rw [hbackTok]
  change Result.ok (res, { (back2 c).2.2.1 with d := self.d }) = Result.ok (wres, wen) at hliftEq
  cases Result.ok_injective hliftEq
  exact ⟨rfl, trivial, hteucBack.1, hteucBack.2.1, hteucBack.2.2.1, hteucBack.2.2.2.1, hteucBack.2.2.2.2⟩

theorem Step.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (tok₀ : limits.CancelToken) (_ : StaticTransferWF t₀ env₀)
    (x : In Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (L014Spec own t₀ env₀ ctx₀ tok₀)
      (L014Spec own t₀ env₀ ctx₀ tok₀ Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x)
      (members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro cc hcc q w rest run
  refine ⟨member_prefix (fun j y q w mid h => (hcc j y q w mid h).1) _ _ run, ?_⟩
  intro hleg hfalse hteuc
  rw [show members Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index = Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member from
    member_eq% Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  rcases x with ⟨⟨v, v1, e, i⟩, ⟨⟩⟩
  have he : TEUCFrame.holds t₀ env₀ ctx₀ e := hteuc.1
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member at run
  dsimp only at run
  obtain ⟨⟨r, v2, v3, e1⟩, mid, hcall, hlift⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hliftEq, rfl⟩ := MBody.evalWith_lift_ok hlift
  have hcall' := MBody.evalWith_call_ok hcall
  have hspec := (hcc Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index
    (v, v1, e, i) q (r, v2, v3, e1) rest hcall').2
    hleg hfalse ⟨trivial, trivial, he, trivial⟩
  obtain ⟨hsrcLoop, hteucLoop⟩ := hspec
  change nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
      v v1 (withToken tok₀ e) i = Result.ok (r, v2, v3, withToken tok₀ e1) at hsrcLoop
  cases Result.ok_injective hliftEq
  change (∃ b b1, nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
      (v, v1, withToken tok₀ e, i) () =
      Result.ok (r, (v2, v3, withToken tok₀ e1, i), b, b1,
        fun c1 => let (_, _, e2, _) := c1; (v, v1, e2, i))) ∧
    TEUCFrame.holds t₀ env₀ ctx₀ e1 ∧
    (v, v1, withToken tok₀ e1, i) = (v, v1, withToken tok₀ e1, i)
  refine ⟨⟨fun c1 => let (v4, _, _, _) := c1; (v4, v1, withToken tok₀ e, i),
    fun c1 => let (_, v4, _, _) := c1; (v, v4, withToken tok₀ e, i), ?_⟩,
    hteucLoop.2.2.2, rfl⟩
  refine Eq.trans
    (nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.eq_def
      (v, v1, withToken tok₀ e, i) ()) ?_
  dsimp only [nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_open]
  change (do
    let (r', v2', v3', e1') ←
      nbe.Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
        v v1 (withToken tok₀ e) i
    Result.ok (r', (v2', v3', e1', i), _, _, _)) = _
  rw [hsrcLoop]
  exact bind_ok (r, v2, v3, withToken tok₀ e1) _

theorem Step.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
    (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (tok₀ : limits.CancelToken) (_ : StaticTransferWF t₀ env₀)
    (x : In Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    MBodySpec (L014Spec own t₀ env₀ ctx₀ tok₀)
      (L014Spec own t₀ env₀ ctx₀ tok₀ Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x)
      (members Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x) := by
  intro cc hcc q w rest run
  refine ⟨member_prefix (fun j y q w mid h => (hcc j y q w mid h).1) _ _ run, ?_⟩
  intro hleg hfalse hteuc
  rw [show members Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index = Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member from
    member_eq% Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index] at run
  rcases x with ⟨⟨vx, vy, vt, i, i1, e, i2, i3, i4, i5⟩, ⟨⟩⟩
  have he : TEUCFrame.holds t₀ env₀ ctx₀ e := hteuc.1
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.member at run
  dsimp only at run
  obtain ⟨⟨r, e1⟩, mid, hcall, hlift⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hliftEq, rfl⟩ := MBody.evalWith_lift_ok hlift
  have hcall' := MBody.evalWith_call_ok hcall
  have hspec := (hcc Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop.index
    ({ start := i, «end» := i1 }, e, i2, i3, i4, i5, vx, vy, vt) q (r, e1) rest hcall').2
    hleg hfalse ⟨trivial, he, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨hsrcLoop, hteucLoop⟩ := hspec
  change nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
      { start := i, «end» := i1 } (withToken tok₀ e) i2 i3 i4 i5 vx vy vt = Result.ok (r, withToken tok₀ e1) at hsrcLoop
  cases Result.ok_injective hliftEq
  change nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
      (vx, vy, vt, i, i1, withToken tok₀ e, i2, i3, i4, i5) () =
      Result.ok (r, (vx, vy, vt, i, i1, withToken tok₀ e1, i2, i3, i4, i5),
        fun c1 => let (_, _, _, _, _, e2, _, _, _, _) := c1; (vx, vy, vt, i, i1, e2, i2, i3, i4, i5)) ∧
    TEUCFrame.holds t₀ env₀ ctx₀ e1 ∧
    (vx, vy, vt, i, i1, withToken tok₀ e1, i2, i3, i4, i5) = (vx, vy, vt, i, i1, withToken tok₀ e1, i2, i3, i4, i5)
  refine ⟨?_, hteucLoop.2, rfl⟩
  refine Eq.trans
    (nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.eq_def
      (vx, vy, vt, i, i1, withToken tok₀ e, i2, i3, i4, i5) ()) ?_
  dsimp only [nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_open]
  change (do
    let (r', e1') ←
      nbe.Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop
        { start := i, «end» := i1 } (withToken tok₀ e) i2 i3 i4 i5 vx vy vt
    Result.ok (r', (vx, vy, vt, i, i1, e1', i2, i3, i4, i5), _)) = _
  rw [hsrcLoop]
  exact bind_ok (r, withToken tok₀ e1) _

end Layered.Stateful.EvalPollSim.L014
