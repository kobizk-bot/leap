import LeapRefinement.Fixpoint
import Layered.Stateful.EvalPollSimWF
import Lean

/-!
# Automated `RecordedModeOK` / `HasRecMode` Base Lemmas (`EvalPollSimRecBase`)

Proves exact preservation of `(native, wanted, aborted, probe)` across the pure/external
helpers of `L014_0`, plus unconditional `HasRecMode strict` preservation for `heartbeat` and
`charge_probe` on any returning twin run (both false-poll and true-poll cancelled runs).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure Layered.Stateful.EvalPollSim.WF

namespace Layered.Stateful.EvalPollSim.Rec

/-! ### 1. `HasRecMode` and `RecModeFrame` typeclass -/

/-- Parameterized recorded-mode invariant:
- `strict = false`: `en.native = .Recorded ∧ en.wanted = none` (holds even inside an argument probe).
- `strict = true`: additionally `en.aborted = false ∧ en.probe = none` (equivalent to `RecordedModeOK en`). -/
def HasRecMode (strict : Bool) (en : nbe.Engine) : Prop :=
  en.native = .Recorded ∧ en.wanted = none ∧ (strict = true → en.aborted = false ∧ en.probe = none)

theorem HasRecMode.toRecordedModeOK {en : nbe.Engine} (h : HasRecMode true en) :
    RecordedModeOK en :=
  let ⟨hn, hw, hp⟩ := h
  let ⟨ha, hpr⟩ := hp rfl
  ⟨ha, hn, hw, hpr⟩

theorem HasRecMode.ofRecordedModeOK {en : nbe.Engine} (h : RecordedModeOK en) :
    HasRecMode true en :=
  ⟨h.2.1, h.2.2.1, fun _ => ⟨h.1, h.2.2.2⟩⟩

theorem HasRecMode.weaken {strict : Bool} {en : nbe.Engine} (h : HasRecMode strict en) :
    HasRecMode false en :=
  ⟨h.1, h.2.1, fun hc => by cases hc⟩

theorem HasRecMode.of_eq {strict : Bool} {en en' : nbe.Engine}
    (h : HasRecMode strict en)
    (hn : en'.native = en.native) (hw : en'.wanted = en.wanted)
    (ha : en'.aborted = en.aborted) (hp : en'.probe = en.probe) :
    HasRecMode strict en' :=
  ⟨hn.trans h.1, hw.trans h.2.1, fun hs => ⟨ha.trans (h.2.2 hs).1, hp.trans (h.2.2 hs).2⟩⟩

theorem HasRecMode.restore_probe {strict : Bool} {en : nbe.Engine}
    (h : HasRecMode false en) {f : Option nbe.Failure} :
    HasRecMode strict { en with probe := none, aborted := false, failure := f } :=
  ⟨h.1, h.2.1, fun _ => ⟨rfl, rfl⟩⟩

theorem HasRecMode.restore_probe' {strict : Bool} {en : nbe.Engine}
    (h : HasRecMode false en) :
    HasRecMode strict { en with probe := none, aborted := false } :=
  ⟨h.1, h.2.1, fun _ => ⟨rfl, rfl⟩⟩

/-- Exact preservation of `(native, wanted, aborted, probe)` across pure/external helpers. -/
class RecModeFrame (α : Type) where
  holds : nbe.Native → Option U32 → Bool → Option U32 → α → Prop

instance (priority := low) recModeFrameDefault {α : Type} : RecModeFrame α where
  holds := fun _ _ _ _ _ => True

instance : RecModeFrame nbe.Engine where
  holds := fun nv₀ wn₀ ab₀ pr₀ en =>
    en.native = nv₀ ∧ en.wanted = wn₀ ∧ en.aborted = ab₀ ∧ en.probe = pr₀

instance : RecModeFrame nbe.Engine.conv_pis.closure where
  holds := fun nv₀ wn₀ ab₀ pr₀ c => RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ c.2.2.1

instance : RecModeFrame nbe.Engine.conv_lambdas.closure where
  holds := fun nv₀ wn₀ ab₀ pr₀ c => RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ c.2.2.1

instance : RecModeFrame nbe.Engine.conv_structure_eta.closure where
  holds := fun nv₀ wn₀ ab₀ pr₀ c => RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ c.2.2.2.2.2.1

instance : RecModeFrame nbe.Native where
  holds := fun nv₀ _ _ _ n => n = nv₀

instance (priority := high) {α : Type} :
    RecModeFrame (nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget ×
      nbe.reduction.Admission × Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
      Usize × Option nbe.region.RegionFrame ×
      std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global ×
      Option U32 × Bool × Option nbe.Failure × α) where
  holds := fun nv₀ wn₀ ab₀ pr₀ p =>
    p.1 = nv₀ ∧ p.2.1 = wn₀ ∧ p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = pr₀ ∧ p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ab₀

instance {α β : Type} [RecModeFrame α] [RecModeFrame β] : RecModeFrame (α × β) where
  holds := fun nv₀ wn₀ ab₀ pr₀ p =>
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ p.1 ∧ RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ p.2

instance {α β : Type} [RecModeFrame α] [RecModeFrame β] : RecModeFrame (_root_.Sum α β) where
  holds := fun nv₀ wn₀ ab₀ pr₀ s => match s with
    | .inl a => RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ a
    | .inr b => RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ b

/-! ### 2. Structural combinators -/

theorem rec_bind {α β : Type} [RecModeFrame α] [RecModeFrame β]
    {nv₀ : nbe.Native} {wn₀ : Option U32} {ab₀ : Bool} {pr₀ : Option U32}
    {m : Result α} {k : α → Result β} {r : β}
    (h : Aeneas.Std.bind m k = Result.ok r)
    (hm : ∀ a, m = Result.ok a → RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ a)
    (hk : ∀ a, m = Result.ok a → RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ a → k a = Result.ok r →
      RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r := by
  obtain ⟨a, ha, hka⟩ := bind_eq_ok h
  exact hk a ha (hm a ha) hka

theorem rec_bind_skip {α β : Type} [RecModeFrame β]
    {nv₀ : nbe.Native} {wn₀ : Option U32} {ab₀ : Bool} {pr₀ : Option U32}
    {m : Result α} {k : α → Result β} {r : β}
    (h : Aeneas.Std.bind m k = Result.ok r)
    (hk : ∀ a, m = Result.ok a → k a = Result.ok r → RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r := by
  obtain ⟨a, ha, hka⟩ := bind_eq_ok h
  exact hk a ha hka

theorem rec_ite {α : Type} [RecModeFrame α]
    {nv₀ : nbe.Native} {wn₀ : Option U32} {ab₀ : Bool} {pr₀ : Option U32}
    {c : Prop} [Decidable c] {t e : Result α} {r : α}
    (h : (if c then t else e) = Result.ok r)
    (ht : c → t = Result.ok r → RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r)
    (he : ¬ c → e = Result.ok r → RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ht hc h
  · simp only [hc, ↓reduceIte] at h; exact he hc h

theorem rec_dite {α : Type} [RecModeFrame α]
    {nv₀ : nbe.Native} {wn₀ : Option U32} {ab₀ : Bool} {pr₀ : Option U32}
    {c : Prop} [Decidable c] {t : c → Result α} {e : ¬ c → Result α} {r : α}
    (h : (if hc : c then t hc else e hc) = Result.ok r)
    (ht : ∀ hc : c, t hc = Result.ok r → RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r)
    (he : ∀ hc : ¬ c, e hc = Result.ok r → RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte] at h; exact ht hc h
  · simp only [hc, ↓reduceDIte] at h; exact he hc h

theorem rec_ok {α : Type} [RecModeFrame α]
    {nv₀ : nbe.Native} {wn₀ : Option U32} {ab₀ : Bool} {pr₀ : Option U32}
    {v r : α} (h : Result.ok v = Result.ok r)
    (hv : RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ v) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r := by
  cases Result.ok_injective h; exact hv

theorem rec_fail {α : Type} [RecModeFrame α]
    {nv₀ : nbe.Native} {wn₀ : Option U32} {ab₀ : Bool} {pr₀ : Option U32}
    {err : Aeneas.Std.Error} {r : α} (h : Result.fail err = Result.ok r) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r :=
  absurd h (by simp)

theorem rec_div {α : Type} [RecModeFrame α]
    {nv₀ : nbe.Native} {wn₀ : Option U32} {ab₀ : Bool} {pr₀ : Option U32}
    {r : α} (h : Result.div = Result.ok r) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r :=
  absurd h (by simp)

theorem rec_uncurry {α β γ : Type} [RecModeFrame γ]
    {nv₀ : nbe.Native} {wn₀ : Option U32} {ab₀ : Bool} {pr₀ : Option U32}
    {f : α → β → Result γ} {p : α × β} {r : γ}
    (h : Aeneas.Std.uncurry f p = Result.ok r)
    (hk : f p.1 p.2 = Result.ok r → RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r := by
  rw [uncurry_pair_eq] at h; exact hk h

/-! ### 3. Metaprogram `derive_rec_mode` -/

open Lean Meta Elab Command Tactic

meta def recThmName (fnName : Name) : Name :=
  `Layered.Stateful.EvalPollSim.Rec ++ (fnName.replacePrefix `Kernel .anonymous) ++ `rec_mode

meta def mentionsRecTy (ty : Expr) : Bool :=
  ty.foldConsts false fun c acc =>
    acc || c == ``nbe.Engine || c == ``nbe.Native ||
      c == ``nbe.Engine.conv_pis.closure || c == ``nbe.Engine.conv_lambdas.closure ||
      c == ``nbe.Engine.conv_structure_eta.closure

private meta def unfoldRec (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if e.isAppOf ``RecModeFrame.holds then
    withTransparency .instances (whnf e)
  else
    return e

meta partial def proveRec (goal : Expr) : MetaM (Option Expr) := do
  let goal ← unfoldRec goal
  if goal.isConstOf ``True then
    return some (mkConst ``True.intro)
  if goal.isAppOfArity ``And 2 then
    let some p1 ← proveRec (goal.getArg! 0) | return none
    let some p2 ← proveRec (goal.getArg! 1) | return none
    return some (← mkAppM ``And.intro #[p1, p2])
  let goalR ← whnfR goal
  if goalR != goal then
    return ← proveRec goalR
  if let some (_, l, r) := goal.eq? then
    if ← withReducible (isDefEq l r) then
      return some (← mkEqRefl l)
  let lctx ← getLCtx
  let mut hyps : Array (Expr × Expr) := #[]
  let rec collect (e ty : Expr) : MetaM (Array (Expr × Expr)) := do
    let ty ← unfoldRec ty
    if ty.isAppOfArity ``And 2 then
      let a ← collect (mkProj ``And 0 e) (ty.getArg! 0)
      let b ← collect (mkProj ``And 1 e) (ty.getArg! 1)
      return a ++ b
    return #[(e, ty)]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ldeclTy ← instantiateMVars ldecl.type
    if ← isProp ldeclTy then
      hyps := hyps ++ (← collect ldecl.toExpr ldeclTy)
  for (e, ty) in hyps do
    if ← withReducible (isDefEq ty goal) then return some e
  if let some (_, l, r) := goal.eq? then
    for (e, ty) in hyps do
      if let some (_, hl, hr) := ty.eq? then
        if (← withReducible (isDefEq hl l)) && (← withReducible (isDefEq hr r)) then
          return some e
        if (← withReducible (isDefEq hl r)) && (← withReducible (isDefEq hr l)) then
          return some (← mkEqSymm e)
  return none

meta partial def solveRec (fuel : Nat) (nv₀ wn₀ ab₀ pr₀ : Expr) (ihInfo : Option (FVarId × Expr))
    (h : FVarId) (goal : MVarId) : MetaM Unit := goal.withContext do
  if fuel == 0 then
    throwError "solveRec: out of fuel on\n  h: {← h.getType}\n  goal: {← goal.getType}"
  let fuel := fuel - 1
  let gTy ← instantiateMVars (← goal.getType)
  if let some prf ← proveRec gTy then
    goal.assign prf
    return
  let hTy ← instantiateMVars (← h.getType)
  let some (_, lhs0, _) := hTy.eq? | throwError "solveRec: expected eq hyp, got {hTy}"
  let lhs := lhs0.consumeMData.headBeta

  if lhs.isLet then
    let lhs' := lhs.letBody!.instantiate1 lhs.letValue!
    let (h', goal) ← changeHyp goal h (← mkEq lhs' (hTy.getArg! 2))
    return ← solveRec fuel nv₀ wn₀ ab₀ pr₀ ihInfo h' goal

  if lhs.isAppOf ``Aeneas.Std.uncurry then
    let [sub] ← applyWithH goal ``rec_uncurry h | throwError "solveRec: rec_uncurry failed"
    let (h', sub) ← sub.intro1P
    return ← solveRec fuel nv₀ wn₀ ab₀ pr₀ ihInfo h' sub

  if lhs.isAppOf ``Result.ok then
    let [sub] ← applyWithH goal ``rec_ok h | throwError "solveRec: rec_ok failed"
    sub.withContext do
      let subTy ← instantiateMVars (← sub.getType)
      let some prf ← proveRec subTy | throwError "solveRec: cannot prove {subTy}"
      sub.assign prf
    return

  if lhs.isAppOf ``Result.fail then
    let [] ← applyWithH goal ``rec_fail h | throwError "rec_fail"
    return
  if lhs.isAppOf ``Result.div then
    let [] ← applyWithH goal ``rec_div h | throwError "rec_div"
    return

  if lhs.isAppOfArity ``Aeneas.Std.bind 4 || lhs.isAppOfArity ``Bind.bind 6 then
    let lArgs := lhs.getAppArgs
    let m := lArgs[lArgs.size - 2]!
    let aTy ← instantiateMVars ((← whnfR (← inferType m)).appArg!)
    if !(mentionsRecTy aTy) then
      let [sub] ← applyWithH goal ``rec_bind_skip h | throwError "solveRec: rec_bind_skip failed"
      let (_, sub) ← sub.intro1P
      let (_, sub) ← sub.intro1P
      let (hk, sub) ← sub.intro1P
      return ← solveRec fuel nv₀ wn₀ ab₀ pr₀ ihInfo hk sub
    let [subM, subK] ← applyWithH goal ``rec_bind h | throwError "solveRec: rec_bind failed"
    let (_, subM) ← subM.intro1P
    let (ha, subM) ← subM.intro1P
    solveRec fuel nv₀ wn₀ ab₀ pr₀ ihInfo ha subM
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (hk, subK) ← subK.intro1P
    return ← solveRec fuel nv₀ wn₀ ab₀ pr₀ ihInfo hk subK

  if lhs.isAppOfArity ``ite 5 then
    let [subT, subE] ← applyWithH goal ``rec_ite h | throwError "solveRec: rec_ite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      solveRec fuel nv₀ wn₀ ab₀ pr₀ ihInfo h' sub
    return
  if lhs.isAppOfArity ``dite 5 then
    let [subT, subE] ← applyWithH goal ``rec_dite h | throwError "solveRec: rec_dite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      solveRec fuel nv₀ wn₀ ab₀ pr₀ ihInfo h' sub
    return

  if let some (ihFVar, ihFn) := ihInfo then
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
        for mv in mvars do
          let mv ← instantiateMVars mv
          if mv.isMVar then
            let mTy ← instantiateMVars (← inferType mv)
            if ← isProp mTy then
              if let some p ← proveRec mTy then
                mv.mvarId!.assign p
        let concl' ← instantiateMVars concl
        if ← withReducible (isDefEq concl' gTy) then
          let prf ← instantiateMVars (mkAppN (mkFVar ihFVar) mvars)
          if !(← hasAssignableMVar prf) then
            goal.assign prf
            return

  if let some fnName := lhs.getAppFn.constName? then
    let env ← getEnv
    let lemName := recThmName fnName
    if env.contains lemName then
      let lem ← mkConstWithFreshMVarLevels lemName
      let (mvars, _, concl) ← forallMetaTelescope (← inferType lem)
      if mvars.size ≥ 4 then
        let _ ← isDefEq mvars[0]! nv₀
        let _ ← isDefEq mvars[1]! wn₀
        let _ ← isDefEq mvars[2]! ab₀
        let _ ← isDefEq mvars[3]! pr₀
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
        for mv in mvars do
          let mv ← instantiateMVars mv
          if mv.isMVar then
            let mTy ← instantiateMVars (← inferType mv)
            if ← isProp mTy then
              if let some p ← proveRec mTy then
                mv.mvarId!.assign p
        let concl' ← instantiateMVars concl
        if ← withReducible (isDefEq concl' gTy) then
          let prf ← instantiateMVars (mkAppN lem mvars)
          if !(← hasAssignableMVar prf) then
            goal.assign prf
            return

  if let some m ← matchMatcherApp? lhs (alsoCasesOn := true) then
    if let some d := m.discrs[0]? then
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
          let ht' ← Core.betaReduce (← dsimpExpr ht)
          changeHyp sub hNew ht'
        solveRec fuel nv₀ wn₀ ab₀ pr₀ ihInfo hNew' sub
      return

  if let some fnName := lhs.getAppFn.constName? then
    if (← isMatcher fnName) then
      let some lhs' ← unfoldDefinition? lhs | throwError "cannot unfold matcher {fnName}"
      let (h', goal) ← changeHyp goal h (← mkEq lhs' (hTy.getArg! 2))
      return ← solveRec fuel nv₀ wn₀ ab₀ pr₀ ihInfo h' goal

  throwError "solveRec: stuck on\n  lhs: {lhs}\n  goal: {gTy}"
where
  dsimpExpr (e : Expr) : MetaM Expr := do
    let (res, _) ← Meta.dsimp e (← Simp.mkContext)
    return res

elab "derive_rec_mode " fnIdent:ident : command => liftTermElabM do
  let fnName ← realizeGlobalConstNoOverloadWithInfo fnIdent
  let env ← getEnv
  let some ci := env.find? fnName | throwError "unknown constant {fnName}"
  let fnConst := mkConst fnName (ci.levelParams.map Level.param)
  let fnTy ← inferType fnConst
  let (fullTy, argCount, wfCount, fnParamNames) ←
    withLocalDeclD `nv₀ (mkConst ``nbe.Native) fun nv₀ =>
    withLocalDeclD `wn₀ (mkApp (mkConst ``Option (List.cons Level.zero List.nil)) (mkConst ``U32)) fun wn₀ =>
    withLocalDeclD `ab₀ (mkConst ``Bool) fun ab₀ =>
    withLocalDeclD `pr₀ (mkApp (mkConst ``Option (List.cons Level.zero List.nil)) (mkConst ``U32)) fun pr₀ =>
      forallTelescope fnTy fun xs retTy => do
        let retTy ← whnfR retTy
        unless retTy.isAppOfArity ``Result 1 do
          throwError "derive_rec_mode: {fnName} does not return Result"
        let rTy := retTy.appArg!
        let mut wfDecls : Array (Name × Expr) := #[]
        for x in xs do
          let xTy ← inferType x
          let xNm := (← x.fvarId!.getDecl).userName
          if mentionsRecTy xTy then
            wfDecls := wfDecls.push (`hrm, ← mkAppM ``RecModeFrame.holds #[nv₀, wn₀, ab₀, pr₀, x])
          if fnName == ``nbe.Engine.complete_env_loop0 then
            if xNm == `o1 then wfDecls := wfDecls.push (`hw, ← mkEq x wn₀)
            else if xNm == `b4 then wfDecls := wfDecls.push (`hab, ← mkEq x ab₀)
            else if xNm == `o3 then wfDecls := wfDecls.push (`hpr, ← mkEq x pr₀)
        let fullBody ←
          withLocalDeclD `r rTy fun r =>
            withLocalDeclsDND wfDecls fun wfFVars => do
              let hEqTy ← mkEq (mkAppN fnConst xs) (← mkAppM ``Result.ok #[r])
              withLocalDeclD `h hEqTy fun h => do
                let concl ← mkAppM ``RecModeFrame.holds #[nv₀, wn₀, ab₀, pr₀, r]
                mkForallFVars (#[r] ++ wfFVars ++ #[h]) concl
        let fullTy ← mkForallFVars (#[nv₀, wn₀, ab₀, pr₀] ++ xs) fullBody
        let fnParamNames ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName
        pure (fullTy, xs.size, wfDecls.size, fnParamNames)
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
    let (nvFV, g1) ← g.intro1P
    let (wnFV, g2) ← g1.intro1P
    let (abFV, g3) ← g2.intro1P
    let (prFV, g4) ← g3.intro1P
    g := g4
    let mut xFVars : Array FVarId := #[]
    for _ in [:argCount] do
      let (fv, g') ← g.intro1P
      xFVars := xFVars.push fv
      g := g'
    let nonFixed : Array FVarId := (xFVars.zip isFixed).filterMap fun (fv, b) =>
      if b then none else some fv
    let (reverted, gRev) ← g.revert nonFixed
    let goalsAfter ← Tactic.run gRev do
      evalTactic (← `(tactic| partial_induct $fnIdent))
    let [gStep] := goalsAfter | throwError "derive_rec_mode: partial_induct left {goalsAfter.length} goals"
    let (fFVar, gStep) ← gStep.intro1P
    let (ihFVar, gStep) ← gStep.intro1P
    let mut gCur := gStep
    for _ in [:reverted.size] do
      let (_, g') ← gCur.intro1P
      gCur := g'
    let (_, g') ← gCur.intro1P
    gCur := g'
    for _ in [:wfCount] do
      let (_, g') ← gCur.intro1P
      gCur := g'
    let (hFVar, g') ← gCur.intro1P
    gCur := g'
    solveRec 250 (mkFVar nvFV) (mkFVar wnFV) (mkFVar abFV) (mkFVar prFV) (some (ihFVar, mkFVar fFVar)) hFVar gCur
  else
    let (nvFV, g1) ← g.intro1P
    let (wnFV, g2) ← g1.intro1P
    let (abFV, g3) ← g2.intro1P
    let (prFV, g4) ← g3.intro1P
    g := g4
    for _ in [:argCount] do
      let (_, g') ← g.intro1P
      g := g'
    let (_, g') ← g.intro1P
    g := g'
    for _ in [:wfCount] do
      let (_, g') ← g.intro1P
      g := g'
    let (hFVar, g') ← g.intro1P
    g := g'
    let (hFVar', g') ← g.withContext do
      let hTy ← instantiateMVars (← hFVar.getType)
      let some (_, lhs, lhsOk) := hTy.eq? | throwError "expected eq"
      let some lhs' ← unfoldDefinition? lhs | throwError "cannot unfold {fnName}"
      changeHyp g hFVar (← mkEq lhs' lhsOk)
    solveRec 250 (mkFVar nvFV) (mkFVar wnFV) (mkFVar abFV) (mkFVar prFV) none hFVar' g'
  let thmVal ← instantiateMVars mvar
  let thmName := recThmName fnName
  addDecl (.thmDecl {
    «name» := thmName
    levelParams := ci.levelParams
    type := fullTy
    value := thmVal
  })

/-! ### 4. The transitive pure/external helpers -/

-- Deriving `(native, wanted, aborted, probe)` preservation across the pure/external helpers.
derive_rec_mode Kernel.nbe.region.Engine.insert_nat_id
derive_rec_mode Kernel.nbe.region.Engine.insert_head
derive_rec_mode Kernel.nbe.region.Engine.set_whnf
derive_rec_mode Kernel.nbe.region.Engine.set_red
derive_rec_mode Kernel.nbe.region.Engine.insert_literal
derive_rec_mode Kernel.nbe.region.Engine.insert_subst_id
derive_rec_mode Kernel.nbe.region.Engine.insert_var
derive_rec_mode Kernel.nbe.region.Engine.insert_sort
derive_rec_mode Kernel.nbe.region.Engine.insert_eval_region
derive_rec_mode Kernel.nbe.region.Engine.insert_closure
derive_rec_mode Kernel.nbe.region.Engine.insert_unfolded
derive_rec_mode Kernel.nbe.region.Engine.record_congruence_region
derive_rec_mode Kernel.nbe.region.Engine.insert_conv_verdict
derive_rec_mode Kernel.nbe.region.Engine.insert_prop
derive_rec_mode Kernel.nbe.region.Engine.insert_checked
derive_rec_mode Kernel.nbe.region.Engine.insert_type
derive_rec_mode Kernel.nbe.region.Engine.insert_infer
derive_rec_mode Kernel.nbe.region.Engine.record_expensive_whnf

derive_rec_mode Kernel.nbe.Engine.absent_arguments_loop0
derive_rec_mode Kernel.nbe.Engine.absent_arguments_loop1
derive_rec_mode Kernel.nbe.Engine.absent_arguments
derive_rec_mode Kernel.nbe.Engine.apply_many_loop0_loop0
derive_rec_mode Kernel.nbe.Engine.binds_unused
derive_rec_mode Kernel.nbe.Engine.fail
derive_rec_mode Kernel.nbe.Engine.unknown_decl
derive_rec_mode Kernel.nbe.Engine.decl
derive_rec_mode Kernel.nbe.Engine.check_constant
derive_rec_mode Kernel.nbe.Engine.import_level
derive_rec_mode Kernel.nbe.Engine.const_levels_loop
derive_rec_mode Kernel.nbe.Engine.list
derive_rec_mode Kernel.nbe.Engine.const_levels
derive_rec_mode Kernel.nbe.Engine.push
derive_rec_mode Kernel.nbe.Engine.constant
derive_rec_mode Kernel.nbe.Engine.subst_level
derive_rec_mode Kernel.nbe.Engine.subst_list_loop
derive_rec_mode Kernel.nbe.Engine.subst_list
derive_rec_mode Kernel.nbe.Engine.eval_const_head
derive_rec_mode Kernel.nbe.Engine.fail_str
derive_rec_mode Kernel.nbe.Engine.collect_values_slice_loop0_loop0
derive_rec_mode Kernel.nbe.Engine.collect_values_slice_loop0_loop1
derive_rec_mode Kernel.nbe.Engine.collect_values_slice_loop0
derive_rec_mode Kernel.nbe.Engine.collect_values_slice
derive_rec_mode Kernel.nbe.Engine.fail_lookup
derive_rec_mode Kernel.nbe.Engine.intern_frame_one_inner
derive_rec_mode Kernel.nbe.Engine.intern_frame_one_scratch
derive_rec_mode Kernel.nbe.Engine.intern_frame_one
derive_rec_mode Kernel.nbe.Engine.intern_frame_inner
derive_rec_mode Kernel.nbe.Engine.intern_frame_scratch
derive_rec_mode Kernel.nbe.Engine.intern_frame
derive_rec_mode Kernel.nbe.Engine.lookup
derive_rec_mode Kernel.nbe.Engine.prune
derive_rec_mode Kernel.nbe.Engine.masked_key
derive_rec_mode Kernel.nbe.Engine.complete_env_loop0
derive_rec_mode Kernel.nbe.Engine.complete_env_loop1
derive_rec_mode Kernel.nbe.Engine.complete_env
derive_rec_mode Kernel.nbe.Engine.exact_vars_loop0_loop0
derive_rec_mode Kernel.nbe.Engine.exact_vars_loop0
derive_rec_mode Kernel.nbe.Engine.exact_vars
derive_rec_mode Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_rec_mode Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_rec_mode Kernel.nbe.Engine.sparse_frame
derive_rec_mode Kernel.nbe.Engine.prune_sparse_loop0
derive_rec_mode Kernel.nbe.Engine.prune_sparse
derive_rec_mode Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_rec_mode Kernel.nbe.Engine.sparse_key_loop1_loop1
derive_rec_mode Kernel.nbe.Engine.sparse_key_loop1
derive_rec_mode Kernel.nbe.Engine.sparse_key
derive_rec_mode Kernel.nbe.Engine.fast_key_env_slow
derive_rec_mode Kernel.nbe.Engine.fast_key_env_inline
derive_rec_mode Kernel.nbe.Engine.impl.known
derive_rec_mode Kernel.nbe.Engine.impl.string_expansion_supported
derive_rec_mode Kernel.nbe.Engine.infer_compound_loop1_loop0
derive_rec_mode Kernel.nbe.Engine.level_eq
derive_rec_mode Kernel.nbe.Engine.levels_eq_loop
derive_rec_mode Kernel.nbe.Engine.levels_eq
derive_rec_mode Kernel.nbe.Engine.nat
derive_rec_mode Kernel.nbe.Engine.literal
derive_rec_mode Kernel.nbe.Engine.neutral_apply_head_inner
derive_rec_mode Kernel.nbe.Engine.neutral_apply_head_scratch
derive_rec_mode Kernel.nbe.Engine.neutral_apply_head
derive_rec_mode Kernel.nbe.Engine.neutral_apply_slice_inner
derive_rec_mode Kernel.nbe.Engine.neutral_apply_slice_scratch
derive_rec_mode Kernel.nbe.Engine.neutral_apply_slice
derive_rec_mode Kernel.nbe.diagnostic.Engine.diagnostic_state
derive_rec_mode Kernel.nbe.diagnostic.Engine.diagnostic'
derive_rec_mode Kernel.nbe.Engine.major_function_expected
derive_rec_mode Kernel.nbe.Engine.named
derive_rec_mode Kernel.nbe.Engine.neutral_apply
derive_rec_mode Kernel.nbe.Engine.nat_constructor
derive_rec_mode Kernel.nbe.Engine.never_zero
derive_rec_mode Kernel.nbe.Engine.pi_uses_binder
derive_rec_mode Kernel.nbe.Engine.same_closure
derive_rec_mode Kernel.nbe.Engine.same_head
derive_rec_mode Kernel.nbe.Engine.absent_pair_loop
derive_rec_mode Kernel.nbe.Engine.absent_pair
derive_rec_mode Kernel.nbe.Engine.congruent_chain_loop0_loop0
derive_rec_mode Kernel.nbe.Engine.congruent_chain_loop0
derive_rec_mode Kernel.nbe.Engine.congruent_chain
derive_rec_mode Kernel.nbe.Engine.apply_stuck
derive_rec_mode Kernel.nbe.Engine.check_proj_opaque
private noncomputable def sameOpaqueRecBody (en0 : nbe.Engine) (x y : nbe.V)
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

private theorem same_opaque_rec_body_holds
    (nv₀ : nbe.Native) (wn₀ : Option U32) (ab₀ : Bool) (pr₀ : Option U32)
    (en0 : nbe.Engine) (x y : nbe.V)
    (recCall : nbe.V → nbe.V → Result (Bool × nbe.Engine)) (v6 v8 : nbe.Val) (r : Bool × nbe.Engine)
    (hen0 : RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ en0)
    (hrec : ∀ sx sy, recCall sx sy = Result.ok r → RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r)
    (h : sameOpaqueRecBody en0 x y recCall v6 v8 = Result.ok r) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r := by
  unfold sameOpaqueRecBody at h
  cases v6 with
  | Neutral hdx i6 =>
    cases v8 with
    | Neutral hdy i7 =>
      cases hdx with
      | Proj nx ix sx =>
        dsimp only at h
        split at h
        · cases hdy with
          | Proj ny iy sy =>
            dsimp only at h
            split at h
            · split at h
              · split at h
                · exact hrec sx sy h
                · cases Result.ok_injective h; exact ⟨trivial, hen0⟩
              · cases Result.ok_injective h; exact ⟨trivial, hen0⟩
            · cases Result.ok_injective h; exact ⟨trivial, hen0⟩
          | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩
        · cases Result.ok_injective h; exact ⟨trivial, hen0⟩
      | Const _ _ cx =>
        dsimp only at h
        split at h
        · cases hdy with
          | Const _ _ cy =>
            dsimp only at h
            split at h
            · cases cx with
              | Opaque =>
                cases cy with
                | Opaque => exact nbe.Engine.same_head.rec_mode nv₀ wn₀ ab₀ pr₀ en0 x y r hen0 h
                | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩
              | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩
            · cases Result.ok_injective h; exact ⟨trivial, hen0⟩
          | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩
        · cases Result.ok_injective h; exact ⟨trivial, hen0⟩
      | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩
    | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩
  | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩

private theorem same_opaque_atom_loop_rec_mode
    (nv₀ : nbe.Native) (wn₀ : Option U32) (ab₀ : Bool) (pr₀ : Option U32)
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
      n = nv₀ → o1 = wn₀ → b4 = ab₀ → o3 = pr₀ →
      nbe.Engine.same_opaque_atom_loop self t e c s v v1 v2 t1 t2 v3 i b k c1 o b1 n o1 i1 i2 i3
        b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 x y = Result.ok r →
      RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r := by
  partial_induct nbe.Engine.same_opaque_atom_loop
  intro fn ih x y r hn hw hab hpr h
  have hen0 : RecModeFrame.holds nv₀ wn₀ ab₀ pr₀
      { self with
        t := t, env := e, context := c, s := s, params := v, locals := v1,
        local_binders := v2, local_infer := t1, local_eval := t2, local_values := v3, scope := i,
        unsafe_ := b, known := k, config := c1, string_expansion_supported := o, eager := b1,
        native := n, wanted := o1, d := i1, depth := i2, depth_limit := i3, budget := b2,
        admission := a, in_whnf := b3, first_trial_env := i4, trial_evals := v4, region_at := i5,
        region := o2, dropped_whnf_fps := hm, region_subst_keys := hm1, closures := hm2,
        probe := o3, aborted := b4, failure := o4 } := ⟨hn, hw, hab, hpr⟩
  obtain ⟨b5, -, h0⟩ := bind_eq_ok h
  cases b5 with
  | true =>
    simp only [↓reduceIte] at h0
    cases Result.ok_injective h0
    exact ⟨trivial, hen0⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    obtain ⟨vw1, -, h1⟩ := bind_eq_ok h0
    obtain ⟨v6, -, h2⟩ := bind_eq_ok h1
    obtain ⟨vw2, -, h3⟩ := bind_eq_ok h2
    obtain ⟨v8, -, h4⟩ := bind_eq_ok h3
    exact same_opaque_rec_body_holds nv₀ wn₀ ab₀ pr₀ _ x y fn v6 v8 r hen0
      (fun sx sy hr => ih sx sy r hn hw hab hpr hr) h4

theorem nbe.Engine.same_opaque_atom.rec_mode
    (nv₀ : nbe.Native) (wn₀ : Option U32) (ab₀ : Bool) (pr₀ : Option U32)
    (self : nbe.Engine) (x y : nbe.V) (r : Bool × nbe.Engine)
    (hself : RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ self)
    (h : nbe.Engine.same_opaque_atom self x y = Result.ok r) :
    RecModeFrame.holds nv₀ wn₀ ab₀ pr₀ r :=
  same_opaque_atom_loop_rec_mode nv₀ wn₀ ab₀ pr₀ self self.t self.env self.context self.s
    self.params self.locals self.local_binders self.local_infer self.local_eval self.local_values
    self.scope self.unsafe_ self.known self.config self.string_expansion_supported self.eager
    self.native self.wanted self.d self.depth self.depth_limit self.budget self.admission
    self.in_whnf self.first_trial_env self.trial_evals self.region_at self.region
    self.dropped_whnf_fps self.region_subst_keys self.closures self.probe self.aborted self.failure
    x y r hself.1 hself.2.1 hself.2.2.1 hself.2.2.2 h
derive_rec_mode Kernel.nbe.Engine.string_parts
derive_rec_mode Kernel.nbe.Engine.string_type
derive_rec_mode Kernel.nbe.Engine.subst_root
derive_rec_mode Kernel.limits.Budget.spent
derive_rec_mode Kernel.nbe.Engine.can_reclaim
derive_rec_mode Kernel.nbe.Engine.closed_loop_loop
derive_rec_mode Kernel.nbe.Engine.closed_loop
derive_rec_mode Kernel.nbe.Engine.closed
derive_rec_mode Kernel.nbe.Engine.conv_loop
derive_rec_mode Kernel.nbe.Engine.extend_inner_loop
derive_rec_mode Kernel.nbe.Engine.extend_inner
derive_rec_mode Kernel.nbe.Engine.extend_scratch
derive_rec_mode Kernel.nbe.Engine.extend
derive_rec_mode Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_rec_mode Kernel.nbe.Engine.eval_under_args_mut_loop
derive_rec_mode Kernel.nbe.Engine.fail_depth_limit
derive_rec_mode Kernel.nbe.Engine.finish_increment_pending_loop
derive_rec_mode Kernel.nbe.Engine.finish_increment_pending
derive_rec_mode Kernel.nbe.Engine.fresh
derive_rec_mode Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_rec_mode Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_rec_mode Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_rec_mode Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_rec_mode Kernel.nbe.Engine.nat_predecessor
derive_rec_mode Kernel.nbe.Engine.native_count
derive_rec_mode Kernel.nbe.Engine.oversized_nat
derive_rec_mode Kernel.nbe.Engine.neutral_proj
derive_rec_mode Kernel.nbe.Engine.projection_error
derive_rec_mode Kernel.nbe.Engine.collect_values_pushed
derive_rec_mode Kernel.nbe.Engine.prune_pushed
derive_rec_mode Kernel.nbe.Engine.sort
derive_rec_mode Kernel.nbe.Engine.take_error_if_msg
derive_rec_mode Kernel.nbe.Engine.value_type_expected
derive_rec_mode Kernel.nbe.Engine.whnf_walk_loop0
derive_rec_mode Kernel.nbe.Engine.whnf_walk_loop1
derive_rec_mode Kernel.nbe.Engine.nat_from_whnf_loop1
derive_rec_mode Kernel.nbe.diagnostic.Engine.binder_failure
derive_rec_mode Kernel.nbe.diagnostic.Engine.replace_invalid_proj
derive_rec_mode Kernel.nbe.diagnostic.Engine.source_binder
derive_rec_mode Kernel.nbe.reduction.ReductionCheckpoint.new
derive_rec_mode Kernel.nbe.reduction.ReductionCheckpoint.restore

derive_rec_mode Kernel.nbe.region.Engine.truncate_to_frame
derive_rec_mode Kernel.nbe.region.Engine.exit_conv_region_loop
derive_rec_mode Kernel.nbe.region.Engine.exit_conv_region
derive_rec_mode Kernel.nbe.region.Engine.stamp_region_whnf_on_exit
derive_rec_mode Kernel.nbe.region.Engine.set_domain
derive_rec_mode Kernel.nbe.region.Engine.reinstall_plan_loop0_loop0
derive_rec_mode Kernel.nbe.region.Engine.reinstall_plan_loop0
derive_rec_mode Kernel.nbe.region.Engine.reinstall_plan_loop1
derive_rec_mode Kernel.nbe.region.Engine.reinstall_plan
derive_rec_mode Kernel.nbe.region.Engine.transfer_region_loop2
derive_rec_mode Kernel.nbe.region.Engine.transfer_region_loop3
derive_rec_mode Kernel.nbe.region.Engine.transfer_region_loop4
derive_rec_mode Kernel.nbe.region.Engine.transfer_region
derive_rec_mode Kernel.nbe.region.Engine.exit_whnf_region_loop0
derive_rec_mode Kernel.nbe.region.Engine.exit_whnf_region_loop1
derive_rec_mode Kernel.nbe.region.Engine.exit_whnf_region
derive_rec_mode Kernel.nbe.region.Engine.checkpoint_region
derive_rec_mode Kernel.nbe.region.Engine.open_region
derive_rec_mode Kernel.nbe.region.Engine.maybe_open_region
derive_rec_mode Kernel.nbe.Engine.whnf_walk_inner_loop0_loop0
derive_rec_mode Kernel.nbe.Engine.conv_inner_loop0_loop0


/-! ### 5. Unconditional `heartbeat` and `charge_probe` twin lemmas (any cursor) -/

/-- Any returning twin run of `nbe.Engine.heartbeat` (on any cursor, false or true polls)
preserves `t`, `env`, `context`, `s`, `aborted`, `native`, `wanted`, and `probe`. -/
theorem heartbeat_rec_uncond {en en' : nbe.Engine}
    {r : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat en).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat en).entry q = .ok ((r, en'), rest)) :
    en'.t = en.t ∧ en'.env = en.env ∧ en'.context = en.context ∧ en'.s = en.s ∧
    en'.native = en.native ∧ en'.wanted = en.wanted ∧ en'.aborted = en.aborted ∧
    en'.probe = en.probe := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat.eq_body] at run
  obtain ⟨⟨rb, b'⟩, mid, _, htail0⟩ := body_bind_ok run
  obtain ⟨htail, _⟩ := body_lift_ok (by exact htail0)
  cases rb with
  | Ok u =>
    cases Result.ok_injective htail
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Err err =>
    obtain ⟨⟨f, self1⟩, hfail, hok⟩ := bind_eq_ok htail
    cases Result.ok_injective hok
    obtain ⟨_, ht, henv, hctx, hs, hab, hnat, hwan, hpr⟩ := engine_fail_withToken _ hfail
    exact ⟨ht, henv, hctx, hs, hnat, hwan, hab, hpr⟩

/-- A returning probe charge keeps the physical engine fields on either verdict. If
the input has recorded mode, the output also has it at the same strictness. -/
theorem charge_probe_run_frame {en en' : nbe.Engine}
    {r : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = .ok ((r, en'), rest)) :
    en'.t = en.t ∧ en'.env = en.env ∧ en'.context = en.context ∧ en'.s = en.s ∧
    ∀ strict, HasRecMode strict en → HasRecMode strict en' := by
  rw [Twin.Body.Kernel.nbe.Engine.charge_probe.eq_body] at run
  obtain ⟨⟨rh, self1⟩, _, heartbeat, tail⟩ := body_bind_ok run
  obtain ⟨tail, _⟩ := body_lift_ok tail
  simp only [Aeneas.Std.uncurry_apply_pair] at tail
  obtain ⟨ht, henv, hctx, hs, hnat, hwan, hab, hpr⟩ := heartbeat_rec_uncond heartbeat
  have mode (strict : Bool) (hrec : HasRecMode strict en) : HasRecMode strict self1 :=
    hrec.of_eq hnat hwan hab hpr
  cases rh with
  | Err err =>
    cases Result.ok_injective tail
    exact ⟨ht, henv, hctx, hs, mode⟩
  | Ok u =>
    cases probe : self1.probe with
    | none =>
      simp only [probe] at tail
      cases Result.ok_injective tail
      exact ⟨ht, henv, hctx, hs, mode⟩
    | some left =>
      have loose {strict : Bool} (hrec : HasRecMode strict en) (eq : strict = true) : False := by
        have none := ((mode strict hrec).2.2 eq).2
        rw [probe] at none
        cases none
      simp only [probe] at tail
      by_cases zero : left = 0#u32
      · simp only [zero, ↓reduceIte] at tail
        obtain ⟨_, _, tail⟩ := bind_eq_ok tail
        obtain ⟨⟨_, _⟩, failure, done⟩ := bind_eq_ok tail
        cases Result.ok_injective done
        obtain ⟨_, ht', henv', hctx', hs', _, hnat', hwan', _⟩ := engine_fail_withToken _ failure
        exact ⟨ht'.trans ht, henv'.trans henv, hctx'.trans hctx, hs'.trans hs, fun strict hrec =>
          ⟨hnat'.trans (mode strict hrec).1, hwan'.trans (mode strict hrec).2.1, fun eq => (loose hrec eq).elim⟩⟩
      · simp only [zero, ↓reduceIte] at tail
        obtain ⟨_, _, done⟩ := bind_eq_ok tail
        cases Result.ok_injective done
        exact ⟨ht, henv, hctx, hs, fun strict hrec =>
          ⟨(mode strict hrec).1, (mode strict hrec).2.1, fun eq => (loose hrec eq).elim⟩⟩

/-- Any returning twin run of `nbe.Engine.charge_probe` (on any cursor, false or true polls)
preserves `t`, `env`, `context`, `s`, and `HasRecMode strict`. -/
theorem charge_probe_rec_uncond {strict : Bool} {en en' : nbe.Engine}
    {r : core.result.Result Unit nbe.Fail} {q rest : Cursor pureSignature}
    (hrec : HasRecMode strict en)
    (run : (Leap.Host.Twin.Body.Kernel.nbe.Engine.charge_probe en).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.charge_probe en).entry q = .ok ((r, en'), rest)) :
    en'.t = en.t ∧ en'.env = en.env ∧ en'.context = en.context ∧ en'.s = en.s ∧
    HasRecMode strict en' := by
  obtain ⟨terms, env, ctx, store, mode⟩ := charge_probe_run_frame run
  exact ⟨terms, env, ctx, store, mode strict hrec⟩

end Layered.Stateful.EvalPollSim.Rec
