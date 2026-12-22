import LeapRefinement.Fixpoint
import Layered.Stateful.EvalPollSimExt
import Lean

/-!
# Automated Unconditional Token-Replacement (`derive_tok_ok`) for Pure & External Engine Helpers

Derives unconditional `withToken` commutation:
```
fn a₁ ... aₙ = Result.ok r → fn (setTok tok₀ a₁) ... (setTok tok₀ aₙ) = Result.ok (setTok tok₀ r)
```
across all transitive `nbe.Engine` / `nbe.Store` / `limits.Budget` helpers reachable from `L014_0`'s
`MBody.lift` and non-polling `MBody.ofBody` calls, with zero `sorry`s and zero `EvalTransferWF`
premises.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext

namespace Layered.Stateful.EvalPollSim.Pure

/-! ### 1. `HasWithToken` typeclass -/

class HasWithToken (α : Type) where
  setTok : limits.CancelToken → α → α

instance (priority := low) hasWithTokenDefault {α : Type} : HasWithToken α where
  setTok := fun _ x => x

instance : HasWithToken limits.Budget where
  setTok := withTokenBudget

instance : HasWithToken nbe.Engine where
  setTok := withToken

instance : HasWithToken check.Checker where
  setTok := withTokenChecker

instance : HasWithToken nbe.Engine.conv_pis.closure where
  setTok := fun tok c => (c.1, c.2.1, withToken tok c.2.2.1, c.2.2.2)

instance : HasWithToken nbe.Engine.conv_lambdas.closure where
  setTok := fun tok c => (c.1, c.2.1, withToken tok c.2.2.1, c.2.2.2)

instance : HasWithToken nbe.Engine.conv_structure_eta.closure where
  setTok := fun tok c =>
    (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, withToken tok c.2.2.2.2.2.1, c.2.2.2.2.2.2)

instance {α β : Type} [HasWithToken α] [HasWithToken β] : HasWithToken (α × β) where
  setTok := fun tok p => (HasWithToken.setTok tok p.1, HasWithToken.setTok tok p.2)

-- The extracted loop states are long right-nested tuples. Traverse two
-- fields per instance so synthesis reaches the budget inside each sum arm
-- before it can fall back to the identity instance for the whole tuple.
local instance (priority := high) {α β γ : Type} [HasWithToken α] [HasWithToken β]
    [HasWithToken γ] : HasWithToken (α × β × γ) where
  setTok := fun tok p =>
    (HasWithToken.setTok tok p.1, HasWithToken.setTok tok p.2.1, HasWithToken.setTok tok p.2.2)

instance {α β : Type} [HasWithToken α] [HasWithToken β] : HasWithToken (_root_.Sum α β) where
  setTok := fun tok s => match s with
    | .inl a => .inl (HasWithToken.setTok tok a)
    | .inr b => .inr (HasWithToken.setTok tok b)

/-! ### 2. Structural combinator lemmas -/

theorem tok_ok_bind {α β : Type} [HasWithToken α] [HasWithToken β]
    {m m' : Result α} {k k' : α → Result β} {r : β} {tok₀ : limits.CancelToken}
    (h : Aeneas.Std.bind m k = Result.ok r)
    (hm : ∀ a, m = Result.ok a → m' = Result.ok (HasWithToken.setTok tok₀ a))
    (hk : ∀ a, m = Result.ok a → k a = Result.ok r →
      k' (HasWithToken.setTok tok₀ a) = Result.ok (HasWithToken.setTok tok₀ r)) :
    Aeneas.Std.bind m' k' = Result.ok (HasWithToken.setTok tok₀ r) := by
  obtain ⟨a, ha, hka⟩ := bind_eq_ok h
  rw [hm a ha, bind_ok]
  exact hk a ha hka

theorem tok_ok_bind_same {α β : Type} [HasWithToken β]
    {m : Result α} {k k' : α → Result β} {r : β} {tok₀ : limits.CancelToken}
    (h : Aeneas.Std.bind m k = Result.ok r)
    (hk : ∀ a, m = Result.ok a → k a = Result.ok r →
      k' a = Result.ok (HasWithToken.setTok tok₀ r)) :
    Aeneas.Std.bind m k' = Result.ok (HasWithToken.setTok tok₀ r) := by
  obtain ⟨a, ha, hka⟩ := bind_eq_ok h
  rw [ha, bind_ok]
  exact hk a ha hka

theorem tok_ok_ite {α : Type} [HasWithToken α]
    {c : Prop} [Decidable c] {t t' e e' : Result α} {r : α} {tok₀ : limits.CancelToken}
    (h : (if c then t else e) = Result.ok r)
    (ht : c → t = Result.ok r → t' = Result.ok (HasWithToken.setTok tok₀ r))
    (he : ¬ c → e = Result.ok r → e' = Result.ok (HasWithToken.setTok tok₀ r)) :
    (if c then t' else e') = Result.ok (HasWithToken.setTok tok₀ r) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢; exact ht hc h
  · simp only [hc, ↓reduceIte] at h ⊢; exact he hc h

theorem tok_ok_dite {α : Type} [HasWithToken α]
    {c : Prop} [Decidable c] {t t' : c → Result α} {e e' : ¬ c → Result α}
    {r : α} {tok₀ : limits.CancelToken}
    (h : (if hc : c then t hc else e hc) = Result.ok r)
    (ht : ∀ hc : c, t hc = Result.ok r → t' hc = Result.ok (HasWithToken.setTok tok₀ r))
    (he : ∀ hc : ¬ c, e hc = Result.ok r → e' hc = Result.ok (HasWithToken.setTok tok₀ r)) :
    (if hc : c then t' hc else e' hc) = Result.ok (HasWithToken.setTok tok₀ r) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte] at h ⊢; exact ht hc h
  · simp only [hc, ↓reduceDIte] at h ⊢; exact he hc h

theorem tok_ok_ok {α : Type} [HasWithToken α]
    {v v' r : α} {tok₀ : limits.CancelToken}
    (h : Result.ok v = Result.ok r)
    (heq : v' = HasWithToken.setTok tok₀ v) :
    Result.ok v' = Result.ok (HasWithToken.setTok tok₀ r) := by
  cases Result.ok_injective h
  exact congrArg Result.ok heq

theorem tok_ok_fail {α : Type} [HasWithToken α]
    {err : Aeneas.Std.Error} {rhs : Result α} {r : α} {tok₀ : limits.CancelToken}
    (h : Result.fail err = Result.ok r) :
    rhs = Result.ok (HasWithToken.setTok tok₀ r) :=
  absurd h (by simp)

theorem tok_ok_div {α : Type} [HasWithToken α]
    {rhs : Result α} {r : α} {tok₀ : limits.CancelToken}
    (h : Result.div = Result.ok r) :
    rhs = Result.ok (HasWithToken.setTok tok₀ r) :=
  absurd h (by simp)

theorem uncurry_pair_eq {α β γ : Type} (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by
  cases p; rfl

theorem tok_ok_uncurry {α β γ : Type} [HasWithToken γ]
    {f f' : α → β → Result γ} {p p' : α × β} {r : γ} {tok₀ : limits.CancelToken}
    (h : Aeneas.Std.uncurry f p = Result.ok r)
    (hk : f p.1 p.2 = Result.ok r → f' p'.1 p'.2 = Result.ok (HasWithToken.setTok tok₀ r)) :
    Aeneas.Std.uncurry f' p' = Result.ok (HasWithToken.setTok tok₀ r) := by
  rw [uncurry_pair_eq] at h ⊢
  exact hk h

theorem budget_stop_tok (b : limits.Budget) (r : limits.Budget)
    (h : limits.Budget.stop b = Result.ok r) (tok₀ : limits.CancelToken) :
    limits.Budget.stop (withTokenBudget tok₀ b) = Result.ok (withTokenBudget tok₀ r) := by
  unfold limits.Budget.stop at h ⊢
  cases Result.ok_injective h; rfl

theorem budget_is_limited_tok (b : limits.Budget) (r : Bool)
    (h : limits.Budget.is_limited b = Result.ok r) (tok₀ : limits.CancelToken) :
    limits.Budget.is_limited (withTokenBudget tok₀ b) = Result.ok r := by
  unfold limits.Budget.is_limited at h ⊢
  exact h

theorem engine_view_tok (en : nbe.Engine) (tok₀ : limits.CancelToken) :
    nbe.Engine.view (withToken tok₀ en) = nbe.Engine.view en := rfl

/-! ### 3. Metaprogram `derive_tok_ok` -/

open Lean Meta Elab Command Tactic

meta def tokOkThmName (fnName : Name) : Name :=
  `Layered.Stateful.EvalPollSim.Pure ++ (fnName.replacePrefix `Kernel .anonymous) ++ `tok_ok

/-- Check whether type `ty` carries a `CancelToken` (needs non-trivial `setTok`). -/
meta def mentionsTokenTy (ty : Expr) : Bool :=
  ty.foldConsts false fun c acc =>
    acc || c == ``nbe.Engine || c == ``limits.Budget || c == ``check.Checker ||
      c == ``nbe.Engine.conv_pis.closure || c == ``nbe.Engine.conv_lambdas.closure ||
      c == ``nbe.Engine.conv_structure_eta.closure

/-- Replace hypothesis `h` with a defeq type `newTy`, returning the fresh `FVarId` and updated goal. -/
meta def changeHyp (goal : MVarId) (h : FVarId) (newTy : Expr) : MetaM (FVarId × MVarId) :=
  goal.withContext do
    let g1 ← goal.assert `h newTy (mkFVar h)
    let (hNew, g2) ← g1.intro1P
    let g3 ← try g2.clear h catch _ => pure g2
    return (hNew, g3)

/-- Apply a combinator lemma matching `goal` and `h`, returning remaining proof subgoals. -/
meta def applyWithH (goal : MVarId) (lemName : Name) (h : FVarId) : MetaM (List MVarId) :=
  goal.withContext do
    let lem ← mkConstWithFreshMVarLevels lemName
    let (mvars, binderInfos, concl) ← forallMetaTelescope (← inferType lem)
    unless ← isDefEq concl (← goal.getType) do
      throwError "applyWithH {lemName}: conclusion mismatch\n  concl: {concl}\n  goal: {← goal.getType}"
    let hTy ← instantiateMVars (← h.getType)
    let mut assignedH := false
    for mv in mvars do
      let mv ← instantiateMVars mv
      if mv.isMVar then
        let mTy ← instantiateMVars (← inferType mv)
        if ← isDefEq mTy hTy then
          mv.mvarId!.assign (mkFVar h)
          assignedH := true
          break
    unless assignedH do
      throwError "applyWithH {lemName}: could not match h : {hTy}"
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
          throwError "applyWithH {lemName}: unassigned non-Prop mvar of type {mTy}"
    goal.assign (← instantiateMVars (mkAppN lem mvars))
    return remaining

/-- Normalize `HasWithToken.setTok` / `withToken` / `withTokenBudget` projections. -/
meta def normTokExpr (e : Expr) : MetaM Expr := do
  let simpCtx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[← SimpTheorems.addDeclToUnfold {} ``HasWithToken.setTok
      >>= fun s => s.addDeclToUnfold ``withToken
      >>= fun s => s.addDeclToUnfold ``withTokenBudget
      >>= fun s => s.addDeclToUnfold ``withTokenChecker
      >>= fun s => s.addDeclToUnfold ``hasWithTokenDefault])
  let (res, _) ← Meta.dsimp e simpCtx
  return res

/-- Expose one layer of a token-replacement proof with its recursive premises. -/
meta def solveTokOkStep (recurse : FVarId → MVarId → TermElabM Unit)
    (tok₀ : Expr) (ihInfo : Array (FVarId × Expr)) (h : FVarId) (goal : MVarId) :
    TermElabM Unit := goal.withContext do
  let hTy ← instantiateMVars (← h.getType)
  let gTy ← instantiateMVars (← goal.getType)
  let some (_, lhs0, _) := hTy.eq? | throwError "solveTokOk: expected eq hyp, got {hTy}"
  let lhs := lhs0.consumeMData.headBeta
  let some (_, rhs0, _) := gTy.eq? | throwError "solveTokOk: expected eq goal, got {gTy}"
  let rhs := rhs0.consumeMData.headBeta

  -- 1. `let` expressions
  if lhs.isLet || rhs.isLet then
    let lhs' := if lhs.isLet then lhs.letBody!.instantiate1 lhs.letValue! else lhs
    let rhs' := if rhs.isLet then rhs.letBody!.instantiate1 rhs.letValue! else rhs
    let (h', goal) ← changeHyp goal h (← mkEq lhs' (hTy.getArg! 2))
    let goal ← goal.withContext do goal.change (← mkEq rhs' (gTy.getArg! 2))
    return ← recurse h' goal

  -- 2. `Aeneas.Std.uncurry`
  if lhs.isAppOf ``Aeneas.Std.uncurry && rhs.isAppOf ``Aeneas.Std.uncurry then
    let [sub] ← applyWithH goal ``tok_ok_uncurry h
      | throwError "solveTokOk: tok_ok_uncurry failed"
    let (h', sub) ← sub.intro1P
    return ← recurse h' sub

  -- 3. `Result.ok`
  if lhs.isAppOf ``Result.ok && rhs.isAppOf ``Result.ok then
    let [gEqSub] ← applyWithH goal ``tok_ok_ok h
      | throwError "solveTokOk: tok_ok_ok unexpected subgoals"
    gEqSub.withContext do
      let eqTy ← instantiateMVars (← gEqSub.getType)
      let some (_, l, r) := eqTy.eq? | throwError "solveTokOk: expected eq"
      let l' ← normTokExpr l
      let r' ← normTokExpr r
      if ← isDefEq l' r' then
        gEqSub.assign (← mkEqRefl l')
      else
        let rem ← Tactic.run gEqSub do
          evalTactic (← `(tactic| simp only [HasWithToken.setTok, withToken, withTokenBudget,
            withTokenChecker, hasWithTokenDefault, Option.map_id', Option.map_id, id_eq, *]))
        unless rem.isEmpty do
          throwError "solveTokOk: Result.ok mismatch:\n  lhs: {l'}\n  rhs: {r'}"
    return

  -- 4. `Result.fail` / `Result.div`
  if lhs.isAppOf ``Result.fail then
    let [] ← applyWithH goal ``tok_ok_fail h | throwError "tok_ok_fail"
    return
  if lhs.isAppOf ``Result.div then
    let [] ← applyWithH goal ``tok_ok_div h | throwError "tok_ok_div"
    return

  -- 5. `Aeneas.Std.bind` / `Bind.bind`
  if (lhs.isAppOfArity ``Aeneas.Std.bind 4 || lhs.isAppOfArity ``Bind.bind 6) &&
     (rhs.isAppOfArity ``Aeneas.Std.bind 4 || rhs.isAppOfArity ``Bind.bind 6) then
    let lArgs := lhs.getAppArgs
    let rArgs := rhs.getAppArgs
    let m := lArgs[lArgs.size - 2]!
    let m' := rArgs[rArgs.size - 2]!
    let mTy ← whnfR (← inferType m)
    let aTy := mTy.appArg!
    let mNorm ← normTokExpr m'
    if !(mentionsTokenTy aTy) && (← withReducible (isDefEq m mNorm)) then
      let [sub] ← applyWithH goal ``tok_ok_bind_same h
        | throwError "solveTokOk: tok_ok_bind_same failed"
      let (_, sub) ← sub.intro1P
      let (_, sub) ← sub.intro1P
      let (hk, sub) ← sub.intro1P
      return ← recurse hk sub
    let [subM, subK] ← applyWithH goal ``tok_ok_bind h
      | throwError "solveTokOk: tok_ok_bind failed"
    let (_, subM) ← subM.intro1P
    let (ha, subM) ← subM.intro1P
    recurse ha subM
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (hk, subK) ← subK.intro1P
    return ← recurse hk subK

  -- 6. `ite` / `dite`
  if lhs.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5 then
    let goal ← goal.change (← mkEq (← normTokExpr rhs) (gTy.getArg! 2))
    let [subT, subE] ← applyWithH goal ``tok_ok_ite h
      | throwError "solveTokOk: tok_ok_ite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      recurse h' sub
    return
  if lhs.isAppOfArity ``dite 5 && rhs.isAppOfArity ``dite 5 then
    let goal ← goal.change (← mkEq (← normTokExpr rhs) (gTy.getArg! 2))
    let [subT, subE] ← applyWithH goal ``tok_ok_dite h
      | throwError "solveTokOk: tok_ok_dite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      recurse h' sub
    return

  -- 7a. Defeq pure call whose output carries no token!
  let rTy ← instantiateMVars ((← whnfR (← inferType lhs)).appArg!)
  let rhsNorm ← normTokExpr rhs
  if !(mentionsTokenTy rTy) && (← withReducible (isDefEq lhs rhsNorm)) then
    if ← isDefEq hTy gTy then
      goal.assign (mkFVar h)
      return

  -- 7b. IH call!
  for (ihFVar, ihFn) in ihInfo do
    if lhs.getAppFn == ihFn then
      let (mvars, _, concl) ← forallMetaTelescope (← inferType (mkFVar ihFVar))
      let mut matchedH := false
      for mv in mvars do
        let mv ← instantiateMVars mv
        if mv.isMVar then
          let mTy ← instantiateMVars (← inferType mv)
          if ← isDefEq mTy hTy then
            mv.mvarId!.assign (mkFVar h)
            matchedH := true
            break
      if matchedH then
        let concl' ← instantiateMVars concl
        if ← isDefEq concl' gTy then
          let prf ← instantiateMVars (mkAppN (mkFVar ihFVar) mvars)
          if !(← hasAssignableMVar prf) then
            goal.assign prf
            return

  -- 7c. Registered `tok_ok` lemma by deterministic name! Match `h` FIRST!
  if let some fnName := lhs.getAppFn.constName? then
    let env ← getEnv
    let lemName := tokOkThmName fnName
    if env.contains lemName then
      let lem ← mkConstWithFreshMVarLevels lemName
      let (mvars, _, concl) ← forallMetaTelescope (← inferType lem)
      if mvars.size > 0 then
        let _ ← isDefEq mvars[0]! tok₀
      let mut matchedH := false
      for mv in mvars do
        let mv ← instantiateMVars mv
        if mv.isMVar then
          let mTy ← instantiateMVars (← inferType mv)
          if ← isDefEq mTy hTy then
            mv.mvarId!.assign (mkFVar h)
            matchedH := true
            break
      if matchedH then
        let concl' ← instantiateMVars concl
        if ← isDefEq concl' gTy then
          let prf ← instantiateMVars (mkAppN lem mvars)
          if !(← hasAssignableMVar prf) then
            goal.assign prf
            return
    if fnName == ``limits.Budget.stop then
      let rVal := (hTy.getArg! 2).appArg!
      let prf ← mkAppM ``budget_stop_tok #[lhs.getArg! 0, rVal, mkFVar h, tok₀]
      if ← isDefEq (← inferType prf) gTy then
        goal.assign prf
        return
    if fnName == ``limits.Budget.is_limited then
      let rVal := (hTy.getArg! 2).appArg!
      let prf ← mkAppM ``budget_is_limited_tok #[lhs.getArg! 0, rVal, mkFVar h, tok₀]
      if ← isDefEq (← inferType prf) gTy then
        goal.assign prf
        return
    if fnName == ``nbe.Engine.view then
      let eqv ← mkAppM ``engine_view_tok #[lhs.getArg! 0, tok₀]
      let prf ← mkEqTrans eqv (mkFVar h)
      if ← isDefEq (← inferType prf) gTy then
        goal.assign prf
        return

  -- 8. Matcher / inductive `casesOn`!
  if let some m ← matchMatcherApp? lhs (alsoCasesOn := true) then
    if let some d := m.discrs[0]? then
      -- Keep the engine opaque while generalizing a projection. Expanding it
      -- first would also replace the field inside every use of the engine.
      let rhs' ← (do
        if let some mr ← matchMatcherApp? rhs (alsoCasesOn := true) then
          if let some dr := mr.discrs[0]? then
            if !d.isFVar && (← isDefEq d dr) then
              return rhs.replace fun x => if x == dr then some d else none
        normTokExpr rhs : MetaM Expr)
      let goal ← goal.change (← mkEq rhs' (gTy.getArg! 2))
      let (discrFVar, hUse, goal) ← goal.withContext do
        if d.isFVar then return (d.fvarId!, h, goal)
        let (reverted, g1) ← goal.revert #[h]
        let (fvs, g2) ← g1.generalize #[{ expr := d, xName? := `discr, hName? := some `hdiscr }]
        let (reintros, g3) ← g2.introNP reverted.size
        let hIdx := reverted.idxOf? h |>.getD 0
        return (fvs[0]!, reintros[hIdx]!, g3)
      let subgoals ← goal.cases discrFVar
      for sg in subgoals do
        let sub := sg.mvarId
        let hNew := match sg.subst.apply (mkFVar hUse) with
          | .fvar fid => fid
          | _ => hUse
        let (hNew', sub) ← sub.withContext do
          let ht ← instantiateMVars (← hNew.getType)
          let gt ← instantiateMVars (← sub.getType)
          let ht' ← Core.betaReduce (← dsimpExpr ht)
          let gt' ← Core.betaReduce (← dsimpExpr gt)
          let (hNew', sub) ← changeHyp sub hNew ht'
          let sub ← sub.withContext do sub.change gt'
          return (hNew', sub)
        recurse hNew' sub
      return

  -- 9. Fallback: unfold matcher head
  if let some fnName := lhs.getAppFn.constName? then
    if (← isMatcher fnName) then
      let some lhs' ← unfoldDefinition? lhs | throwError "cannot unfold matcher {fnName}"
      let some rhs' ← unfoldDefinition? rhs | throwError "cannot unfold rhs matcher {fnName}"
      let (h', goal) ← changeHyp goal h (← mkEq lhs' (hTy.getArg! 2))
      let goal ← goal.withContext do goal.change (← mkEq rhs' (gTy.getArg! 2))
      return ← recurse h' goal

  throwError "solveTokOk: stuck on\n  lhs: {lhs}\n  rhs: {rhs}"
where
  dsimpExpr (e : Expr) : MetaM Expr := do
    let (res, _) ← Meta.dsimp e (← Simp.mkContext)
    return res

/-- Solve token replacement through a pure generated body. -/
meta partial def solveTokOk (fuel : Nat) (tok₀ : Expr) (ihInfo : Array (FVarId × Expr))
    (h : FVarId) (goal : MVarId) : TermElabM Unit := goal.withContext do
  if fuel == 0 then
    throwError "solveTokOk: out of fuel on\n  h: {← h.getType}\n  goal: {← goal.getType}"
  solveTokOkStep (solveTokOk (fuel - 1) tok₀ ihInfo) tok₀ ihInfo h goal

/-- Command `derive_tok_ok <fn>` derives and registers `<fn>.tok_ok`. -/
elab "derive_tok_ok " fnIdent:ident : command => liftTermElabM do
  let fnName ← realizeGlobalConstNoOverloadWithInfo fnIdent
  let env ← getEnv
  let some ci := env.find? fnName | throwError "unknown constant {fnName}"
  let fnConst := mkConst fnName (ci.levelParams.map Level.param)
  let fnTy ← inferType fnConst
  let (fullTy, argCount, fnParamNames) ←
    withLocalDeclD `tok₀ (mkConst ``limits.CancelToken) fun tok₀ =>
      forallTelescope fnTy fun xs retTy => do
        let retTy ← whnfR retTy
        unless retTy.isAppOfArity ``Result 1 do
          throwError "derive_tok_ok: {fnName} does not return Result, got {retTy}"
        let rTy := retTy.appArg!
        let xsTok ← xs.mapM fun x => do
          let xTy ← inferType x
          if mentionsTokenTy xTy then mkAppM ``HasWithToken.setTok #[tok₀, x]
          else pure x
        let fullBody ←
          withLocalDeclD `r rTy fun r => do
            let hEqTy ← mkEq (mkAppN fnConst xs) (← mkAppM ``Result.ok #[r])
            withLocalDeclD `h hEqTy fun h => do
              let rTok ← mkAppM ``HasWithToken.setTok #[tok₀, r]
              let rhsEq ← mkEq (mkAppN fnConst xsTok) (← mkAppM ``Result.ok #[rTok])
              mkForallFVars #[r, h] rhsEq
        let fullTy ← mkForallFVars (#[tok₀] ++ xs) fullBody
        let fnParamNames ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName
        pure (fullTy, xs.size, fnParamNames)
  let isPartial ← Leap.Refinement.Fixpoint.singletonFixpoint env fnName
  let mvar ← mkFreshExprSyntheticOpaqueMVar fullTy
  let mut g := mvar.mvarId!
  if isPartial then
    let fiName := fnName ++ `fixpoint_induct
    executeReservedNameAction fiName
    let fi ← mkConstWithFreshMVarLevels fiName
    let fiParams ← forallTelescope (← inferType fi) fun ys _ =>
      ys.extract 0 (ys.size - 3) |>.mapM fun y => return (← y.fvarId!.getDecl).userName
    let isFixed := fnParamNames.map fun nm => fiParams.contains nm
    -- Introduce `tok₀` and ALL `xs`, then revert ONLY non-fixed `xs` so ANY fixed-param order works!
    let (tokFVar, g1) ← g.intro1P
    g := g1
    let mut xFVars : Array FVarId := #[]
    for _ in [:argCount] do
      let (fv, g') ← g.intro1P
      xFVars := xFVars.push fv
      g := g'
    let nonFixed : Array FVarId := (xFVars.zip isFixed).filterMap fun (fv, b) =>
      if b then none else some fv
    let (reverted, gRev) ← g.revert nonFixed
    g := gRev
    g ← g.withContext do
      let curTy ← instantiateMVars (← g.getType)
      let targetTy ← inferType fnConst
      let (_, gLet) ← (← g.define `target targetTy fnConst).intro1P
      gLet.withContext do
        let lctx ← getLCtx
        let targetFVar := lctx.lastDecl.get!.toExpr
        let rec replaceRhs (e : Expr) : Expr :=
          match e with
          | .forallE n d b bi => .forallE n d (replaceRhs b) bi
          | .app (.app (.app (.const c us) ty) lhs) rhs =>
            if c == ``Eq then
              let lhs' := lhs.replace fun sub => if sub == fnConst then some targetFVar else none
              mkApp3 (mkConst c us) ty lhs' rhs
            else e
          | _ => e
        gLet.change (replaceRhs curTy)
    let goalsAfter ← Tactic.run g do
      evalTactic (← `(tactic| partial_induct $fnIdent))
    let [gStep] := goalsAfter | throwError "derive_tok_ok: partial_induct left {goalsAfter.length} goals"
    let (fFVar, gStep) ← gStep.intro1P
    let (ihFVar, gStep) ← gStep.intro1P
    let mut gCur := gStep
    for _ in [:reverted.size] do
      let (_, g') ← gCur.intro1P
      gCur := g'
    let (_, g') ← gCur.intro1P -- r
    gCur := g'
    let (hFVar, g') ← gCur.intro1P
    gCur := g'
    gCur ← gCur.withContext do
      let gTy ← instantiateMVars (← gCur.getType)
      let some (_, rhs, rhsOk) := gTy.eq? | throwError "expected Eq"
      let lctx ← getLCtx
      let targetDecl := lctx.findFromUserName? `target |>.get!
      let rhs1 := rhs.replace fun sub => if sub == targetDecl.toExpr then some fnConst else none
      let eqDefName := fnName ++ `eq_def
      let eqDef ← mkConstWithFreshMVarLevels eqDefName
      let eqApp := mkAppN eqDef rhs1.getAppArgs
      let eqTy ← inferType eqApp
      let some (_, _, unfolded) := eqTy.eq? | throwError "eq_def not eq"
      let nextGoalTy ← mkEq unfolded rhsOk
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextGoalTy
      gCur.assign (← mkEqTrans eqApp nextMVar)
      return nextMVar.mvarId!
    solveTokOk 250 (mkFVar tokFVar) #[(ihFVar, mkFVar fFVar)] hFVar gCur
  else
    let (tokFVar, g1) ← g.intro1P
    g := g1
    for _ in [:argCount] do
      let (_, g') ← g.intro1P
      g := g'
    let (_, g') ← g.intro1P -- r
    g := g'
    let (hFVar, g') ← g.intro1P
    g := g'
    let (hFVar', g') ← g.withContext do
      let hTy ← instantiateMVars (← hFVar.getType)
      let some (_, lhs, lhsOk) := hTy.eq? | throwError "expected eq"
      let some lhs' ← unfoldDefinition? lhs | throwError "cannot unfold {fnName}"
      let gTy ← instantiateMVars (← g.getType)
      let some (_, rhs, rhsOk) := gTy.eq? | throwError "expected eq"
      let some rhs' ← unfoldDefinition? rhs | throwError "cannot unfold rhs {fnName}"
      let (hFVar', g1) ← changeHyp g hFVar (← mkEq lhs' lhsOk)
      let g2 ← g1.withContext do g1.change (← mkEq rhs' rhsOk)
      return (hFVar', g2)
    solveTokOk 250 (mkFVar tokFVar) #[] hFVar' g'
  let thmVal ← instantiateMVars mvar
  let thmName := tokOkThmName fnName
  addDecl (.thmDecl {
    «name» := thmName
    levelParams := ci.levelParams
    type := fullTy
    value := thmVal
  })

/-! ### 4. The transitive `Engine` / `Store` / `Budget` helpers in topological order -/

-- Deriving unconditional token-replacement lemmas across the pure/external helpers.
derive_tok_ok Kernel.nbe.region.Engine.lookup_nat_id
derive_tok_ok Kernel.nbe.region.Engine.in_region
derive_tok_ok Kernel.nbe.region.Engine.lookup_head
derive_tok_ok Kernel.nbe.region.Engine.lookup_literal
derive_tok_ok Kernel.nbe.region.Engine.active_envs_mark
derive_tok_ok Kernel.nbe.region.Engine.lookup_subst_id
derive_tok_ok Kernel.nbe.region.Engine.lookup_var
derive_tok_ok Kernel.nbe.region.Engine.lookup_sort
derive_tok_ok Kernel.nbe.region.Engine.lookup_eval_region
derive_tok_ok Kernel.nbe.region.Engine.lookup_closure
derive_tok_ok Kernel.nbe.region.Engine.lookup_unfolded
derive_tok_ok Kernel.nbe.region.Engine.is_incongruent
derive_tok_ok Kernel.nbe.region.Engine.is_unequal
derive_tok_ok Kernel.nbe.region.Engine.is_equal
derive_tok_ok Kernel.nbe.region.Engine.lookup_prop
derive_tok_ok Kernel.nbe.region.Engine.lookup_checked
derive_tok_ok Kernel.nbe.region.Engine.lookup_type
derive_tok_ok Kernel.nbe.region.Engine.lookup_infer
derive_tok_ok Kernel.nbe.region.Engine.region_should_checkpoint
derive_tok_ok Kernel.nbe.region.Engine.get_whnf
derive_tok_ok Kernel.nbe.region.Engine.active_vals_mark
derive_tok_ok Kernel.nbe.region.Engine.insert_nat_id
derive_tok_ok Kernel.nbe.region.Engine.insert_head
derive_tok_ok Kernel.nbe.region.Engine.set_whnf
derive_tok_ok Kernel.nbe.region.Engine.set_red
derive_tok_ok Kernel.nbe.region.Engine.insert_literal
derive_tok_ok Kernel.nbe.region.Engine.insert_subst_id
derive_tok_ok Kernel.nbe.region.Engine.insert_var
derive_tok_ok Kernel.nbe.region.Engine.insert_sort
derive_tok_ok Kernel.nbe.region.Engine.insert_eval_region
derive_tok_ok Kernel.nbe.region.Engine.insert_closure
derive_tok_ok Kernel.nbe.region.Engine.insert_unfolded
derive_tok_ok Kernel.nbe.region.Engine.record_congruence_region
derive_tok_ok Kernel.nbe.region.Engine.insert_conv_verdict
derive_tok_ok Kernel.nbe.region.Engine.insert_prop
derive_tok_ok Kernel.nbe.region.Engine.insert_checked
derive_tok_ok Kernel.nbe.region.Engine.insert_type
derive_tok_ok Kernel.nbe.region.Engine.insert_infer

/-- Replay the two mutually recursive fingerprint functions using both induction hypotheses. -/
local elab "replayFingerprint " tok:ident loop:ident fp:ident hl:ident hf:ident h:ident : tactic =>
  withMainContext do
    let find := fun (id : TSyntax `ident) => getFVarId id
    solveTokOk 250 (mkFVar (← find tok))
      #[(← find hl, mkFVar (← find loop)), (← find hf, mkFVar (← find fp))]
      (← find h) (← getMainGoal)
    replaceMainGoal []

theorem nbe.region.Engine.val_fingerprint.tok_ok (tok : limits.CancelToken) :
    ∀ e v depth r, Kernel.nbe.region.Engine.val_fingerprint e v depth = Result.ok r →
      Kernel.nbe.region.Engine.val_fingerprint (withToken tok e) v depth = Result.ok (HasWithToken.setTok tok r) := by
  refine Kernel.nbe.region.Engine.val_fingerprint.fixpoint_induct
    (fun loop => ∀ e iter t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5
      o2 hm hm1 hm2 o3 b4 o4 depth hash r,
      loop e iter t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1
        hm2 o3 b4 o4 depth hash = Result.ok r →
      Kernel.nbe.region.Engine.val_fingerprint_loop (withToken tok e) iter t s v v1 v2 t1 t2 v3
        i b k cf o b1 n o1 i1 i2 i3 (withTokenBudget tok b2) a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4
        o4 depth hash = Result.ok (HasWithToken.setTok tok r))
    (fun fp => ∀ e v depth r, fp e v depth = Result.ok r →
      Kernel.nbe.region.Engine.val_fingerprint (withToken tok e) v depth = Result.ok (HasWithToken.setTok tok r))
    (by admissible_call_eq_ok) (by admissible_call_eq_ok) ?_ ?_
  · intro loop fp hl hf e iter t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5
      o2 hm hm1 hm2 o3 b4 o4 depth hash r h
    rw [Kernel.nbe.region.Engine.val_fingerprint_loop.eq_def]
    replayFingerprint tok loop fp hl hf h
  · intro loop fp hl hf e v depth r h
    rw [Kernel.nbe.region.Engine.val_fingerprint.eq_def]
    replayFingerprint tok loop fp hl hf h

derive_tok_ok Kernel.nbe.region.Engine.record_expensive_whnf

derive_tok_ok Kernel.nbe.Engine.absent_arguments_loop0
derive_tok_ok Kernel.nbe.Engine.absent_arguments_loop1
derive_tok_ok Kernel.nbe.Engine.absent_arguments
derive_tok_ok Kernel.nbe.Engine.apply_many_loop0_loop0
derive_tok_ok Kernel.nbe.Engine.binds_unused
derive_tok_ok Kernel.nbe.Engine.fail
derive_tok_ok Kernel.nbe.Engine.unknown_decl
derive_tok_ok Kernel.nbe.Engine.decl
derive_tok_ok Kernel.nbe.Engine.check_constant
derive_tok_ok Kernel.nbe.Engine.import_level
derive_tok_ok Kernel.nbe.Engine.const_levels_loop
derive_tok_ok Kernel.nbe.Engine.list
derive_tok_ok Kernel.nbe.Engine.const_levels
derive_tok_ok Kernel.nbe.Engine.push
derive_tok_ok Kernel.nbe.Engine.constant
derive_tok_ok Kernel.nbe.Engine.subst_level
derive_tok_ok Kernel.nbe.Engine.subst_list_loop
derive_tok_ok Kernel.nbe.Engine.subst_list
derive_tok_ok Kernel.nbe.Engine.eval_const_head
derive_tok_ok Kernel.nbe.Engine.fail_str
derive_tok_ok Kernel.nbe.Engine.collect_values_slice_loop0_loop0
derive_tok_ok Kernel.nbe.Engine.collect_values_slice_loop0_loop1
derive_tok_ok Kernel.nbe.Engine.collect_values_slice_loop0
derive_tok_ok Kernel.nbe.Engine.collect_values_slice
derive_tok_ok Kernel.nbe.Engine.fail_lookup
derive_tok_ok Kernel.nbe.Engine.intern_frame_one_inner
derive_tok_ok Kernel.nbe.Engine.intern_frame_one_scratch
derive_tok_ok Kernel.nbe.Engine.intern_frame_one
derive_tok_ok Kernel.nbe.Engine.intern_frame_inner
derive_tok_ok Kernel.nbe.Engine.intern_frame_scratch
derive_tok_ok Kernel.nbe.Engine.intern_frame
derive_tok_ok Kernel.nbe.Engine.lookup
derive_tok_ok Kernel.nbe.Engine.prune
derive_tok_ok Kernel.nbe.Engine.masked_key
derive_tok_ok Kernel.nbe.Engine.complete_env_loop0
derive_tok_ok Kernel.nbe.Engine.complete_env_loop1
derive_tok_ok Kernel.nbe.Engine.complete_env
derive_tok_ok Kernel.nbe.Engine.exact_vars_loop0_loop0
derive_tok_ok Kernel.nbe.Engine.exact_vars_loop0
derive_tok_ok Kernel.nbe.Engine.exact_vars
derive_tok_ok Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_tok_ok Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_tok_ok Kernel.nbe.Engine.sparse_frame
derive_tok_ok Kernel.nbe.Engine.prune_sparse_loop0
derive_tok_ok Kernel.nbe.Engine.prune_sparse
derive_tok_ok Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_tok_ok Kernel.nbe.Engine.sparse_key_loop1_loop1
derive_tok_ok Kernel.nbe.Engine.sparse_key_loop1
derive_tok_ok Kernel.nbe.Engine.sparse_key
derive_tok_ok Kernel.nbe.Engine.fast_key_env_slow
derive_tok_ok Kernel.nbe.Engine.fast_key_env_inline
derive_tok_ok Kernel.nbe.Engine.impl.known
derive_tok_ok Kernel.nbe.Engine.impl.string_expansion_supported
derive_tok_ok Kernel.nbe.Engine.infer_compound_loop1_loop0
derive_tok_ok Kernel.nbe.Engine.level_eq
derive_tok_ok Kernel.nbe.Engine.levels_eq_loop
derive_tok_ok Kernel.nbe.Engine.levels_eq
derive_tok_ok Kernel.nbe.Engine.nat
derive_tok_ok Kernel.nbe.Engine.literal
derive_tok_ok Kernel.nbe.Engine.neutral_apply_head_inner
derive_tok_ok Kernel.nbe.Engine.neutral_apply_head_scratch
derive_tok_ok Kernel.nbe.Engine.neutral_apply_head
derive_tok_ok Kernel.nbe.Engine.neutral_apply_slice_inner
derive_tok_ok Kernel.nbe.Engine.neutral_apply_slice_scratch
derive_tok_ok Kernel.nbe.Engine.neutral_apply_slice
derive_tok_ok Kernel.nbe.diagnostic.Engine.diagnostic_state
derive_tok_ok Kernel.nbe.diagnostic.Engine.diagnostic'
derive_tok_ok Kernel.nbe.Engine.major_function_expected
derive_tok_ok Kernel.nbe.Engine.named
derive_tok_ok Kernel.nbe.Engine.neutral_apply
derive_tok_ok Kernel.nbe.Engine.nat_constructor
derive_tok_ok Kernel.nbe.Engine.never_zero
derive_tok_ok Kernel.nbe.Engine.pi_uses_binder
derive_tok_ok Kernel.nbe.Engine.same_closure
derive_tok_ok Kernel.nbe.Engine.same_head
derive_tok_ok Kernel.nbe.Engine.absent_pair_loop
derive_tok_ok Kernel.nbe.Engine.absent_pair
derive_tok_ok Kernel.nbe.Engine.congruent_chain_loop0_loop0
derive_tok_ok Kernel.nbe.Engine.congruent_chain_loop0
derive_tok_ok Kernel.nbe.Engine.congruent_chain
derive_tok_ok Kernel.nbe.Engine.apply_stuck
derive_tok_ok Kernel.nbe.Engine.cached_proj_receiver
derive_tok_ok Kernel.nbe.Engine.check_proj_opaque_loop
derive_tok_ok Kernel.nbe.Engine.check_proj_opaque
private noncomputable def sameOpaquePureBody (en0 : nbe.Engine) (x y : nbe.V)
    (recCall : nbe.V → nbe.V → Result (Bool × nbe.Engine)) (v6 v8 : nbe.Val) :
    Result (Bool × nbe.Engine) :=
  match v6 with
  | nbe.Val.Neutral hdx i6 =>
    match v8 with
    | nbe.Val.Neutral hdy i7 =>
      match hdx with
      | nbe.Head.Proj nx ix sx =>
        match i6 with
        | 0#uscalar =>
          match hdy with
          | nbe.Head.Proj ny iy sy =>
            match i7 with
            | 0#uscalar =>
              if nx = ny then if ix = iy then recCall sx sy else Result.ok (false, en0)
              else Result.ok (false, en0)
            | _ => Result.ok (false, en0)
          | _ => Result.ok (false, en0)
        | _ => Result.ok (false, en0)
      | nbe.Head.Const _ _ cx =>
        match i6 with
        | 0#uscalar =>
          match hdy with
          | nbe.Head.Const _ _ cy =>
            match i7 with
            | 0#uscalar =>
              match cx with
              | nbe.Class.Opaque =>
                match cy with
                | nbe.Class.Opaque => nbe.Engine.same_head en0 x y
                | _ => Result.ok (false, en0)
              | _ => Result.ok (false, en0)
            | _ => Result.ok (false, en0)
          | _ => Result.ok (false, en0)
        | _ => Result.ok (false, en0)
      | _ => Result.ok (false, en0)
    | _ => Result.ok (false, en0)
  | _ => Result.ok (false, en0)

private theorem same_opaque_pure_body_tok_ok (tok₀ : limits.CancelToken) (en0 : nbe.Engine)
    (x y : nbe.V) (rec1 rec2 : nbe.V → nbe.V → Result (Bool × nbe.Engine))
    (v6 v8 : nbe.Val) (r : Bool × nbe.Engine)
    (hrec : ∀ sx sy, rec1 sx sy = Result.ok r → rec2 sx sy = Result.ok (HasWithToken.setTok tok₀ r))
    (h : sameOpaquePureBody en0 x y rec1 v6 v8 = Result.ok r) :
    sameOpaquePureBody (HasWithToken.setTok tok₀ en0) x y rec2 v6 v8 = Result.ok (HasWithToken.setTok tok₀ r) := by
  unfold sameOpaquePureBody at h ⊢
  cases v6 with
  | Neutral hdx i6 =>
    cases v8 with
    | Neutral hdy i7 =>
      cases hdx with
      | Proj nx ix sx =>
        dsimp only at h ⊢
        split at h
        · cases hdy with
          | Proj ny iy sy =>
            dsimp only at h ⊢
            split at h
            · by_cases hne : nx = ny
              · simp only [hne, ↓reduceIte] at h ⊢
                by_cases hie : ix = iy
                · simp only [hie, ↓reduceIte] at h ⊢
                  exact hrec sx sy h
                · simp only [hie, ↓reduceIte] at h ⊢; cases Result.ok_injective h; rfl
              · simp only [hne, ↓reduceIte] at h ⊢; cases Result.ok_injective h; rfl
            · cases Result.ok_injective h; rfl
          | _ => cases Result.ok_injective h; rfl
        · cases Result.ok_injective h; rfl
      | Const _ _ cx =>
        dsimp only at h ⊢
        split at h
        · cases hdy with
          | Const _ _ cy =>
            dsimp only at h ⊢
            split at h
            · cases cx with
              | Opaque =>
                cases cy with
                | Opaque => exact nbe.Engine.same_head.tok_ok tok₀ en0 x y r h
                | _ => cases Result.ok_injective h; rfl
              | _ => cases Result.ok_injective h; rfl
            · cases Result.ok_injective h; rfl
          | _ => cases Result.ok_injective h; rfl
        · cases Result.ok_injective h; rfl
      | _ => cases Result.ok_injective h; rfl
    | _ => cases Result.ok_injective h; rfl
  | _ => cases Result.ok_injective h; rfl

theorem nbe.Engine.same_opaque_atom_loop.tok_ok (tok₀ : limits.CancelToken)
    (self : nbe.Engine) (t : term.Terms) (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known)
    (c1 : limits.Config) (o : Option Bool) (b1 : Bool) (n : nbe.Native)
    (o1 : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission)
    (b3 : Bool) (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation) (i5 : Usize)
    (o2 : Option nbe.region.RegionFrame)
    (hm : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hm1 : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hm2 : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o3 : Option U32) (b4 : Bool) (o4 : Option nbe.Failure) :
    ∀ (x y : nbe.V) (r : Bool × nbe.Engine),
      nbe.Engine.same_opaque_atom_loop self t e c s v v1 v2 t1 t2 v3 i b k c1 o b1 n o1 i1 i2 i3
        b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 x y = Result.ok r →
      nbe.Engine.same_opaque_atom_loop (HasWithToken.setTok tok₀ self) t e c s v v1 v2 t1 t2 v3 i b
        k c1 o b1 n o1 i1 i2 i3 (HasWithToken.setTok tok₀ b2) a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4
        x y = Result.ok (HasWithToken.setTok tok₀ r) := by
  let target := nbe.Engine.same_opaque_atom_loop
  change ∀ (x y : nbe.V) (r : Bool × nbe.Engine),
    nbe.Engine.same_opaque_atom_loop self t e c s v v1 v2 t1 t2 v3 i b k c1 o b1 n o1 i1 i2 i3
      b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 x y = Result.ok r →
    target (HasWithToken.setTok tok₀ self) t e c s v v1 v2 t1 t2 v3 i b
      k c1 o b1 n o1 i1 i2 i3 (HasWithToken.setTok tok₀ b2) a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4
      x y = Result.ok (HasWithToken.setTok tok₀ r)
  partial_induct nbe.Engine.same_opaque_atom_loop
  intro fn ih x y r h
  dsimp only [target]
  rw [nbe.Engine.same_opaque_atom_loop.eq_def]
  obtain ⟨b5, hb5, h⟩ := bind_eq_ok h
  rw [hb5, bind_ok]
  cases b5 with
  | true =>
    simp only [↓reduceIte] at h ⊢
    cases Result.ok_injective h
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨vw1, hvw1, h1⟩ := bind_eq_ok h
    obtain ⟨v6, hv6, h2⟩ := bind_eq_ok h1
    obtain ⟨vw2, hvw2, h3⟩ := bind_eq_ok h2
    obtain ⟨v8, hv8, h4⟩ := bind_eq_ok h3
    cases Result.ok_injective (hvw1.symm.trans hvw2)
    rw [show nbe.Engine.view { HasWithToken.setTok tok₀ self with
        t := t, env := e, context := c, s := s, params := v, locals := v1,
        local_binders := v2, local_infer := t1, local_eval := t2, local_values := v3, scope := i,
        unsafe_ := b, known := k, config := c1, string_expansion_supported := o, eager := b1,
        native := n, wanted := o1, d := i1, depth := i2, depth_limit := i3,
        budget := HasWithToken.setTok tok₀ b2, admission := a, in_whnf := b3,
        first_trial_env := i4, trial_evals := v4, region_at := i5, region := o2,
        dropped_whnf_fps := hm, region_subst_keys := hm1, closures := hm2, probe := o3,
        aborted := b4, failure := o4 } = Result.ok vw1 from hvw1,
      bind_ok, hv6, bind_ok, bind_ok, hv8, bind_ok]
    exact same_opaque_pure_body_tok_ok tok₀
      { self with
        t := t, env := e, context := c, s := s, params := v, locals := v1,
        local_binders := v2, local_infer := t1, local_eval := t2, local_values := v3, scope := i,
        unsafe_ := b, known := k, config := c1, string_expansion_supported := o, eager := b1,
        native := n, wanted := o1, d := i1, depth := i2, depth_limit := i3, budget := b2,
        admission := a, in_whnf := b3, first_trial_env := i4, trial_evals := v4, region_at := i5,
        region := o2, dropped_whnf_fps := hm, region_subst_keys := hm1, closures := hm2,
        probe := o3, aborted := b4, failure := o4 }
      x y fn
      (fun sx sy => nbe.Engine.same_opaque_atom_loop (HasWithToken.setTok tok₀ self) t e c s v v1
        v2 t1 t2 v3 i b k c1 o b1 n o1 i1 i2 i3 (HasWithToken.setTok tok₀ b2) a b3 i4 v4 i5 o2 hm
        hm1 hm2 o3 b4 o4 sx sy)
      v6 v8 r (fun sx sy hr => ih sx sy r hr) h4

derive_tok_ok Kernel.nbe.Engine.same_opaque_atom
derive_tok_ok Kernel.nbe.Engine.string_parts
derive_tok_ok Kernel.nbe.Engine.string_type
derive_tok_ok Kernel.nbe.Engine.subst_root
derive_tok_ok Kernel.limits.Budget.spent
derive_tok_ok Kernel.nbe.Engine.can_reclaim
derive_tok_ok Kernel.nbe.Engine.closed_loop_loop
derive_tok_ok Kernel.nbe.Engine.closed_loop
derive_tok_ok Kernel.nbe.Engine.closed
derive_tok_ok Kernel.nbe.Engine.conv_loop
derive_tok_ok Kernel.nbe.Engine.extend_inner_loop
derive_tok_ok Kernel.nbe.Engine.extend_inner
derive_tok_ok Kernel.nbe.Engine.extend_scratch
derive_tok_ok Kernel.nbe.Engine.extend
derive_tok_ok Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_tok_ok Kernel.nbe.Engine.eval_under_args_mut_loop
derive_tok_ok Kernel.nbe.Engine.fail_depth_limit
derive_tok_ok Kernel.nbe.Engine.finish_increment_pending_loop
derive_tok_ok Kernel.nbe.Engine.finish_increment_pending
derive_tok_ok Kernel.nbe.Engine.fresh
derive_tok_ok Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_tok_ok Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_tok_ok Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_tok_ok Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_tok_ok Kernel.nbe.Engine.nat_predecessor
derive_tok_ok Kernel.nbe.Engine.native_count
derive_tok_ok Kernel.nbe.Engine.oversized_nat
derive_tok_ok Kernel.nbe.Engine.neutral_proj
derive_tok_ok Kernel.nbe.Engine.projection_error
derive_tok_ok Kernel.nbe.Engine.collect_values_pushed
derive_tok_ok Kernel.nbe.Engine.prune_pushed
derive_tok_ok Kernel.nbe.Engine.sort
derive_tok_ok Kernel.nbe.Engine.take_error_if_msg
derive_tok_ok Kernel.nbe.Engine.value_type_expected
derive_tok_ok Kernel.nbe.Engine.whnf_walk_loop0
derive_tok_ok Kernel.nbe.Engine.whnf_walk_loop1
derive_tok_ok Kernel.nbe.Engine.nat_from_whnf_loop1
derive_tok_ok Kernel.nbe.diagnostic.Engine.binder_failure
derive_tok_ok Kernel.nbe.diagnostic.Engine.replace_invalid_proj
derive_tok_ok Kernel.nbe.diagnostic.Engine.source_binder
derive_tok_ok Kernel.nbe.reduction.ReductionCheckpoint.new
derive_tok_ok Kernel.nbe.reduction.ReductionCheckpoint.restore

derive_tok_ok Kernel.nbe.region.Engine.truncate_to_frame
derive_tok_ok Kernel.nbe.region.Engine.exit_conv_region_loop
derive_tok_ok Kernel.nbe.region.Engine.exit_conv_region
derive_tok_ok Kernel.nbe.region.Engine.stamp_region_whnf_on_exit
derive_tok_ok Kernel.nbe.region.Engine.set_domain
derive_tok_ok Kernel.nbe.region.Engine.reinstall_plan_loop0_loop0
derive_tok_ok Kernel.nbe.region.Engine.reinstall_plan_loop0
derive_tok_ok Kernel.nbe.region.Engine.reinstall_plan_loop1
derive_tok_ok Kernel.nbe.region.Engine.reinstall_plan
derive_tok_ok Kernel.nbe.region.Engine.evacuate_loop0_loop0_loop0_loop0
derive_tok_ok Kernel.nbe.region.Engine.evacuate_loop0_loop0_loop0_loop1
derive_tok_ok Kernel.nbe.region.Engine.evacuate_loop0_loop0_loop0_loop2
derive_tok_ok Kernel.nbe.region.Engine.evacuate_loop0_loop0_loop0
derive_tok_ok Kernel.nbe.region.Engine.evacuate_loop0_loop0
derive_tok_ok Kernel.nbe.region.Engine.evacuate_loop0_loop1
derive_tok_ok Kernel.nbe.region.Engine.evacuate_loop0
derive_tok_ok Kernel.nbe.region.Engine.evacuate
derive_tok_ok Kernel.nbe.region.Engine.transfer_region_loop2
derive_tok_ok Kernel.nbe.region.Engine.transfer_region_loop3
derive_tok_ok Kernel.nbe.region.Engine.transfer_region_loop4
derive_tok_ok Kernel.nbe.region.Engine.transfer_region
derive_tok_ok Kernel.nbe.region.Engine.exit_whnf_region_loop0
derive_tok_ok Kernel.nbe.region.Engine.exit_whnf_region_loop1
derive_tok_ok Kernel.nbe.region.Engine.exit_whnf_region
derive_tok_ok Kernel.nbe.region.Engine.checkpoint_region
derive_tok_ok Kernel.nbe.region.Engine.open_region
derive_tok_ok Kernel.nbe.region.Engine.maybe_open_region
derive_tok_ok Kernel.nbe.Engine.whnf_walk_inner_loop0_loop0
derive_tok_ok Kernel.nbe.Engine.conv_inner_loop0_loop0


end Layered.Stateful.EvalPollSim.Pure
