import LeapRefinement.Fixpoint
import Layered.Stateful.EvalPollSimPure
import Lean

/-!
# Automated `t`/`env`/`context`/`s.u` Frame & `EvalTransferWF` Preservation (`EvalPollSimWF`)

Proves `TEUCFrame t₀ env₀ ctx₀` (exact preservation of `t = t₀`, `env = env₀`, `context = ctx₀`,
and `ArenaWF s.u.levels ∧ LevelMapFlatOK s.u`) across the pure/external helpers of `L014_0`.
Paired with `StaticTransferWF t₀ env₀`, this immediately yields `EvalTransferWF en' ∧ EngineStepFrame en en'`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext Layered.Stateful.EvalPollSim.Pure

namespace Layered.Stateful.EvalPollSim.WF

/-! ### 1. `StaticTransferWF` and `TEUCFrame` typeclass -/

/-- The static (read-only inside `L014_0`) part of `EvalTransferWF`, depending only on `t` and `env`. -/
structure StaticTransferWF (t : term.Terms) (ev : env.Environment) : Prop where
  storeWF : TermStoreWF t.scope
  termLevelsWF : ArenaWF t.u.levels
  termLevelMapFlat : Layered.Nbe.LevelMapFlatOK t.u
  namesWF : ArenaWF ev.names
  declsFlat : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameMapFlat : NameMapFlatOK ev

theorem EvalTransferWF.toStatic {en : nbe.Engine} (h : EvalTransferWF en) :
    StaticTransferWF en.t en.env where
  storeWF := h.storeWF
  termLevelsWF := h.termLevelsWF
  termLevelMapFlat := h.termLevelMapFlat
  namesWF := h.namesWF
  declsFlat := h.declsFlat
  nameMapFlat := h.nameMapFlat

theorem StaticTransferWF.toEvalTransferWF {t : term.Terms} {ev : env.Environment} {en : nbe.Engine}
    (hs : StaticTransferWF t ev) (ht : en.t = t) (henv : en.env = ev)
    (hu : ArenaWF en.s.u.levels) (huf : Layered.Nbe.LevelMapFlatOK en.s.u) :
    EvalTransferWF en where
  storeWF := ht ▸ hs.storeWF
  termLevelsWF := ht ▸ hs.termLevelsWF
  termLevelMapFlat := ht ▸ hs.termLevelMapFlat
  namesWF := henv ▸ hs.namesWF
  declsFlat := henv ▸ hs.declsFlat
  nameMapFlat := henv ▸ hs.nameMapFlat
  storeLevelsWF := hu
  storeLevelMapFlat := huf

/-- Typeclass tracking `t = t₀`, `env = env₀`, `context = ctx₀`, and `ArenaWF u.levels ∧ LevelMapFlatOK u`. -/
class TEUCFrame (α : Type) where
  holds : term.Terms → env.Environment → synthetic.Context → α → Prop

instance (priority := low) teucFrameDefault {α : Type} : TEUCFrame α where
  holds := fun _ _ _ _ => True

instance : TEUCFrame term.Terms where
  holds := fun t₀ _ _ t => t = t₀

instance : TEUCFrame env.Environment where
  holds := fun _ env₀ _ ev => ev = env₀

instance : TEUCFrame synthetic.Context where
  holds := fun _ _ ctx₀ ctx => ctx = ctx₀

instance : TEUCFrame term.Universes where
  holds := fun _ _ _ u => ArenaWF u.levels ∧ Layered.Nbe.LevelMapFlatOK u

instance : TEUCFrame nbe.Store where
  holds := fun _ _ _ s => ArenaWF s.u.levels ∧ Layered.Nbe.LevelMapFlatOK s.u

instance : TEUCFrame nbe.Engine where
  holds := fun t₀ env₀ ctx₀ en =>
    en.t = t₀ ∧ en.env = env₀ ∧ en.context = ctx₀ ∧
    ArenaWF en.s.u.levels ∧ Layered.Nbe.LevelMapFlatOK en.s.u

instance : TEUCFrame nbe.Engine.conv_pis.closure where
  holds := fun t₀ env₀ ctx₀ c => TEUCFrame.holds t₀ env₀ ctx₀ c.2.2.1

instance : TEUCFrame nbe.Engine.conv_lambdas.closure where
  holds := fun t₀ env₀ ctx₀ c => TEUCFrame.holds t₀ env₀ ctx₀ c.2.2.1

instance : TEUCFrame nbe.Engine.conv_structure_eta.closure where
  holds := fun t₀ env₀ ctx₀ c => TEUCFrame.holds t₀ env₀ ctx₀ c.2.2.2.2.2.1

instance {α β : Type} [TEUCFrame α] [TEUCFrame β] : TEUCFrame (α × β) where
  holds := fun t₀ env₀ ctx₀ p => TEUCFrame.holds t₀ env₀ ctx₀ p.1 ∧ TEUCFrame.holds t₀ env₀ ctx₀ p.2

instance {α β : Type} [TEUCFrame α] [TEUCFrame β] : TEUCFrame (_root_.Sum α β) where
  holds := fun t₀ env₀ ctx₀ s => match s with
    | .inl a => TEUCFrame.holds t₀ env₀ ctx₀ a
    | .inr b => TEUCFrame.holds t₀ env₀ ctx₀ b

theorem teuc_of_evalTransferWF (en : nbe.Engine) (hwf : EvalTransferWF en) :
    TEUCFrame.holds en.t en.env en.context en :=
  ⟨rfl, rfl, rfl, hwf.storeLevelsWF, hwf.storeLevelMapFlat⟩

theorem evalTransferWF_of_teuc {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {en : nbe.Engine} (hs : StaticTransferWF t₀ env₀) (h : TEUCFrame.holds t₀ env₀ ctx₀ en) :
    EvalTransferWF en :=
  hs.toEvalTransferWF h.1 h.2.1 h.2.2.2.1 h.2.2.2.2

theorem engineStepFrame_of_teuc {en en' : nbe.Engine}
    (h : TEUCFrame.holds en.t en.env en.context en') :
    EngineStepFrame en en' :=
  ⟨h.2.1, h.2.2.1, h.1 ▸ Layered.Check.TermsPrefix.refl en.t⟩

/-! ### 2. Structural combinators & universe WF pair wrappers -/

theorem wf_bind {α β : Type} [TEUCFrame α] [TEUCFrame β]
    {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {m : Result α} {k : α → Result β} {r : β}
    (h : Aeneas.Std.bind m k = Result.ok r)
    (hm : ∀ a, m = Result.ok a → TEUCFrame.holds t₀ env₀ ctx₀ a)
    (hk : ∀ a, m = Result.ok a → TEUCFrame.holds t₀ env₀ ctx₀ a → k a = Result.ok r →
      TEUCFrame.holds t₀ env₀ ctx₀ r) :
    TEUCFrame.holds t₀ env₀ ctx₀ r := by
  obtain ⟨a, ha, hka⟩ := bind_eq_ok h
  exact hk a ha (hm a ha) hka

theorem wf_bind_skip {α β : Type} [TEUCFrame β]
    {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {m : Result α} {k : α → Result β} {r : β}
    (h : Aeneas.Std.bind m k = Result.ok r)
    (hk : ∀ a, m = Result.ok a → k a = Result.ok r → TEUCFrame.holds t₀ env₀ ctx₀ r) :
    TEUCFrame.holds t₀ env₀ ctx₀ r := by
  obtain ⟨a, ha, hka⟩ := bind_eq_ok h
  exact hk a ha hka

theorem wf_ite {α : Type} [TEUCFrame α]
    {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {c : Prop} [Decidable c] {t e : Result α} {r : α}
    (h : (if c then t else e) = Result.ok r)
    (ht : c → t = Result.ok r → TEUCFrame.holds t₀ env₀ ctx₀ r)
    (he : ¬ c → e = Result.ok r → TEUCFrame.holds t₀ env₀ ctx₀ r) :
    TEUCFrame.holds t₀ env₀ ctx₀ r := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ht hc h
  · simp only [hc, ↓reduceIte] at h; exact he hc h

theorem wf_dite {α : Type} [TEUCFrame α]
    {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {c : Prop} [Decidable c] {t : c → Result α} {e : ¬ c → Result α} {r : α}
    (h : (if hc : c then t hc else e hc) = Result.ok r)
    (ht : ∀ hc : c, t hc = Result.ok r → TEUCFrame.holds t₀ env₀ ctx₀ r)
    (he : ∀ hc : ¬ c, e hc = Result.ok r → TEUCFrame.holds t₀ env₀ ctx₀ r) :
    TEUCFrame.holds t₀ env₀ ctx₀ r := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte] at h; exact ht hc h
  · simp only [hc, ↓reduceDIte] at h; exact he hc h

theorem wf_ok {α : Type} [TEUCFrame α]
    {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {v r : α} (h : Result.ok v = Result.ok r)
    (hv : TEUCFrame.holds t₀ env₀ ctx₀ v) :
    TEUCFrame.holds t₀ env₀ ctx₀ r := by
  cases Result.ok_injective h; exact hv

theorem wf_fail {α : Type} [TEUCFrame α]
    {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {err : Aeneas.Std.Error} {r : α} (h : Result.fail err = Result.ok r) :
    TEUCFrame.holds t₀ env₀ ctx₀ r :=
  absurd h (by simp)

theorem wf_div {α : Type} [TEUCFrame α]
    {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {r : α} (h : Result.div = Result.ok r) :
    TEUCFrame.holds t₀ env₀ ctx₀ r :=
  absurd h (by simp)

theorem wf_uncurry {α β γ : Type} [TEUCFrame γ]
    {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
    {f : α → β → Result γ} {p : α × β} {r : γ}
    (h : Aeneas.Std.uncurry f p = Result.ok r)
    (hk : f p.1 p.2 = Result.ok r → TEUCFrame.holds t₀ env₀ ctx₀ r) :
    TEUCFrame.holds t₀ env₀ ctx₀ r := by
  rw [uncurry_pair_eq] at h; exact hk h

theorem universes_level_wf_pair {u : term.Universes} {node : level_ast.Univ} {out : U32 × term.Universes}
    (hw : ArenaWF u.levels) (hfm : Layered.Nbe.LevelMapFlatOK u)
    (h : term.Universes.level u node = Result.ok out) :
    ArenaWF out.2.levels ∧ Layered.Nbe.LevelMapFlatOK out.2 := by
  cases out; exact term.Universes.level_wf hw hfm h

theorem universes_subst_level_wf_pair {u : term.Universes} {l : U32} {params args : Slice U32}
    {out : U32 × term.Universes}
    (hw : ArenaWF u.levels) (hfm : Layered.Nbe.LevelMapFlatOK u)
    (h : term.Universes.subst_level u l params args = Result.ok out) :
    ArenaWF out.2.levels ∧ Layered.Nbe.LevelMapFlatOK out.2 := by
  cases out; exact universes_subst_level_wf hw hfm h

theorem universes_succ_wf_pair {u : term.Universes} {a : U32} {out : U32 × term.Universes}
    (hw : ArenaWF u.levels) (hfm : Layered.Nbe.LevelMapFlatOK u)
    (h : term.Universes.succ u a = Result.ok out) :
    ArenaWF out.2.levels ∧ Layered.Nbe.LevelMapFlatOK out.2 := by
  cases out; exact universes_succ_wf hw hfm h

theorem universes_imax_wf_pair {u : term.Universes} {a b : U32} {out : U32 × term.Universes}
    (hw : ArenaWF u.levels) (hfm : Layered.Nbe.LevelMapFlatOK u)
    (h : term.Universes.imax u a b = Result.ok out) :
    ArenaWF out.2.levels ∧ Layered.Nbe.LevelMapFlatOK out.2 := by
  cases out; exact universes_imax_wf hw hfm h

theorem universes_param_levels_wf_pair {u : term.Universes} {ps : Slice U32}
    {out : alloc.vec.Vec U32 × term.Universes}
    (hw : ArenaWF u.levels) (hfm : Layered.Nbe.LevelMapFlatOK u)
    (h : term.Universes.param_levels u ps = Result.ok out) :
    ArenaWF out.2.levels ∧ Layered.Nbe.LevelMapFlatOK out.2 := by
  cases out; exact universes_param_levels_wf hw hfm h

/-! ### 3. Metaprogram `derive_teuc_wf` -/

open Lean Meta Elab Command Tactic

meta def teucThmName (fnName : Name) : Name :=
  `Layered.Stateful.EvalPollSim.WF ++ (fnName.replacePrefix `Kernel .anonymous) ++ `teuc_wf

meta def mentionsTEUCTy (ty : Expr) : Bool :=
  ty.foldConsts false fun c acc =>
    acc || c == ``nbe.Engine || c == ``nbe.Store || c == ``term.Universes ||
      c == ``term.Terms || c == ``env.Environment || c == ``synthetic.Context ||
      c == ``nbe.Engine.conv_pis.closure || c == ``nbe.Engine.conv_lambdas.closure ||
      c == ``nbe.Engine.conv_structure_eta.closure

private meta def unfoldTEUC (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if e.isAppOf ``TEUCFrame.holds then
    withTransparency .instances (whnf e)
  else
    return e

private meta partial def isTrivTEUCInst (inst : Expr) : Bool :=
  let inst := inst.consumeMData
  if inst.isAppOf ``teucFrameDefault then true
  else if inst.isAppOfArity ``instTEUCFrameProd 4 then
    isTrivTEUCInst (inst.getArg! 2) && isTrivTEUCInst (inst.getArg! 3)
  else false

private meta partial def normProdProj (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Prod.fst 3 then
    mkProj ``Prod 0 (normProdProj (e.getArg! 2))
  else if e.isAppOfArity ``Prod.snd 3 then
    mkProj ``Prod 1 (normProdProj (e.getArg! 2))
  else match e with
  | .proj s i x => .proj s i (normProdProj x)
  | .app f a => .app (normProdProj f) (normProdProj a)
  | _ => e

private meta partial def collectTEUCHyps : MetaM (Array (Expr × Expr × Expr)) := do
  let lctx ← getLCtx
  let mut hyps : Array (Expr × Expr × Expr) := #[]
  let rec collect (e ty : Expr) : MetaM (Array (Expr × Expr × Expr)) := do
    let ty := ty.consumeMData.headBeta
    if ty.isConstOf ``True then return #[]
    if ty.isAppOfArity ``TEUCFrame.holds 6 then
      let inst := (ty.getArg! 1).consumeMData
      if isTrivTEUCInst inst then return #[]
      if inst.isAppOfArity ``instTEUCFrameProd 4 then
        let t₀ := ty.getArg! 2; let env₀ := ty.getArg! 3; let ctx₀ := ty.getArg! 4; let x := ty.getArg! 5
        let α := inst.getArg! 0; let β := inst.getArg! 1
        let instA := inst.getArg! 2; let instB := inst.getArg! 3
        let a ← if isTrivTEUCInst instA then pure #[] else
          collect (mkProj ``And 0 e) (mkAppN (mkConst ``TEUCFrame.holds) #[α, instA, t₀, env₀, ctx₀, mkProj ``Prod 0 x])
        let b ← if isTrivTEUCInst instB then pure #[] else
          collect (mkProj ``And 1 e) (mkAppN (mkConst ``TEUCFrame.holds) #[β, instB, t₀, env₀, ctx₀, mkProj ``Prod 1 x])
        return a ++ b
    let ty ← unfoldTEUC ty
    if ty.isConstOf ``True then return #[]
    if ty.isAppOfArity ``And 2 then
      let a ← collect (mkProj ``And 0 e) (ty.getArg! 0)
      let b ← collect (mkProj ``And 1 e) (ty.getArg! 1)
      return a ++ b
    return #[(e, ty, normProdProj ty)]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ldeclTy ← instantiateMVars ldecl.type
    if ldeclTy.isForall then continue
    let head := ldeclTy.consumeMData.getAppFn
    if head.isConstOf ``TEUCFrame.holds || head.isConstOf ``And || head.isConstOf ``Eq ||
       head.isConstOf ``ArenaWF || head.isConstOf ``Layered.Nbe.LevelMapFlatOK ||
       head.isConstOf ``EvalTransferWF || head.isConstOf ``StaticTransferWF then
      hyps := hyps ++ (← collect ldecl.toExpr ldeclTy)
  return hyps

private meta partial def trivProdTEUC (inst : Expr) : Option (Expr × Expr) :=
  let inst := inst.consumeMData
  if inst.isAppOf ``teucFrameDefault then
    some (mkConst ``True, mkConst ``True.intro)
  else if inst.isAppOfArity ``instTEUCFrameProd 4 then do
    let (t1, p1) ← trivProdTEUC (inst.getArg! 2)
    let (t2, p2) ← trivProdTEUC (inst.getArg! 3)
    pure (mkApp2 (mkConst ``And) t1 t2, mkApp4 (mkConst ``And.intro) t1 t2 p1 p2)
  else none

private meta partial def proveTEUCWith (hypsRef : IO.Ref (Option (Array (Expr × Expr × Expr))))
    (goal : Expr) : MetaM (Option Expr) := do
  let goal := goal.consumeMData.headBeta
  if goal.isAppOfArity ``TEUCFrame.holds 6 then
    let inst := (goal.getArg! 1).consumeMData
    if let some (_, p) := trivProdTEUC inst then
      return some p
    if inst.isAppOfArity ``instTEUCFrameProd 4 then
      let t₀ := goal.getArg! 2; let env₀ := goal.getArg! 3; let ctx₀ := goal.getArg! 4
      let x := (goal.getArg! 5).consumeMData
      let α := inst.getArg! 0; let β := inst.getArg! 1
      let instA := inst.getArg! 2; let instB := inst.getArg! 3
      let (x1, x2) :=
        if x.isAppOfArity ``Prod.mk 4 then (x.getArg! 2, x.getArg! 3)
        else (mkProj ``Prod 0 x, mkProj ``Prod 1 x)
      let (g1, p1) ← match trivProdTEUC instA with
        | some tp => pure tp
        | none =>
          let g1 := mkAppN (mkConst ``TEUCFrame.holds) #[α, instA, t₀, env₀, ctx₀, x1]
          let some p1 ← proveTEUCWith hypsRef g1 | return none
          pure (g1, p1)
      let (g2, p2) ← match trivProdTEUC instB with
        | some tp => pure tp
        | none =>
          let g2 := mkAppN (mkConst ``TEUCFrame.holds) #[β, instB, t₀, env₀, ctx₀, x2]
          let some p2 ← proveTEUCWith hypsRef g2 | return none
          pure (g2, p2)
      return some (mkApp4 (mkConst ``And.intro) g1 g2 p1 p2)
  let goal ← unfoldTEUC goal
  if goal.isConstOf ``True then
    return some (mkConst ``True.intro)
  if goal.isAppOfArity ``And 2 then
    let g1 := goal.getArg! 0; let g2 := goal.getArg! 1
    let some p1 ← proveTEUCWith hypsRef g1 | return none
    let some p2 ← proveTEUCWith hypsRef g2 | return none
    return some (mkApp4 (mkConst ``And.intro) g1 g2 p1 p2)
  let goalR ← whnfR goal
  if goalR != goal then
    return ← proveTEUCWith hypsRef goalR
  if let some (_, l, r) := goal.eq? then
    if ← withReducible (isDefEq l r) then
      return some (← mkEqRefl l)
  let hyps ← match ← hypsRef.get with
    | some h => pure h
    | none =>
      let h ← collectTEUCHyps
      hypsRef.set (some h)
      pure h
  let goalN := normProdProj goal
  for (e, _, tyN) in hyps do
    if tyN == goalN then return some e
  if let some (_, lN, rN) := goalN.eq? then
    for (e, _, tyN) in hyps do
      if let some (_, hlN, hrN) := tyN.eq? then
        if hlN == lN && hrN == rN then return some e
        if hlN == rN && hrN == lN then return some (← mkEqSymm e)
  -- An equation between values of another type, such as a run hypothesis `MBody.evalWith … = ok …`, cannot prove
  -- an equation goal; comparing its sides with the goal's would only fail, at the size of the run.
  let sameType (ty : Expr) : MetaM Bool := do
    match goal.eq?, ty.eq? with
    | some (α, _, _), some (hα, _, _) => withReducible (isDefEq hα α)
    | _, _ => return true
  for (e, ty, _) in hyps do
    unless ← sameType ty do continue
    if ← withReducible (isDefEq ty goal) then return some e
  if let some (_, l, r) := goal.eq? then
    for (e, ty, _) in hyps do
      unless ← sameType ty do continue
      if let some (_, hl, hr) := ty.eq? then
        if (← withReducible (isDefEq hl l)) && (← withReducible (isDefEq hr r)) then
          return some e
        if (← withReducible (isDefEq hl r)) && (← withReducible (isDefEq hr l)) then
          return some (← mkEqSymm e)
  return none

/-- Prove a `TEUCFrame.holds t₀ env₀ ctx₀ x` (or `t = t₀`, `env = env₀`, `ctx = ctx₀`, `ArenaWF`,
`LevelMapFlatOK`) goal from local hypotheses. -/
meta def proveTEUC (goal : Expr) : MetaM (Option Expr) := do
  let hypsRef ← IO.mkRef none
  proveTEUCWith hypsRef goal

/-- Core recursive solver for `h : lhs = Result.ok r ⊢ TEUCFrame.holds t₀ env₀ ctx₀ r`. -/
meta partial def solveTEUC (fuel : Nat) (t₀ env₀ ctx₀ : Expr) (ihInfo : Option (FVarId × Expr))
    (h : FVarId) (goal : MVarId) : MetaM Unit := goal.withContext do
  if fuel == 0 then
    throwError "solveTEUC: out of fuel on\n  h: {← h.getType}\n  goal: {← goal.getType}"
  let fuel := fuel - 1
  -- Trivial target (e.g. `TEUCFrame.holds ... r` where `r` has no TEUC types)
  let gTy ← instantiateMVars (← goal.getType)
  if let some prf ← proveTEUC gTy then
    goal.assign prf
    return
  let hTy ← instantiateMVars (← h.getType)
  let some (_, lhs0, _) := hTy.eq? | throwError "solveTEUC: expected eq hyp, got {hTy}"
  let lhs := lhs0.consumeMData.headBeta

  -- 1. `let`
  if lhs.isLet then
    let lhs' := lhs.letBody!.instantiate1 lhs.letValue!
    let (h', goal) ← changeHyp goal h (← mkEq lhs' (hTy.getArg! 2))
    return ← solveTEUC fuel t₀ env₀ ctx₀ ihInfo h' goal

  -- 2. `Aeneas.Std.uncurry`
  if lhs.isAppOf ``Aeneas.Std.uncurry then
    let [sub] ← applyWithH goal ``wf_uncurry h | throwError "solveTEUC: wf_uncurry failed"
    let (h', sub) ← sub.intro1P
    return ← solveTEUC fuel t₀ env₀ ctx₀ ihInfo h' sub

  -- 3. `Result.ok`
  if lhs.isAppOf ``Result.ok then
    let [sub] ← applyWithH goal ``wf_ok h | throwError "solveTEUC: wf_ok failed"
    sub.withContext do
      let subTy ← instantiateMVars (← sub.getType)
      let some prf ← proveTEUC subTy | throwError "solveTEUC: cannot prove {subTy}"
      sub.assign prf
    return

  -- 4. `Result.fail` / `Result.div`
  if lhs.isAppOf ``Result.fail then
    let [] ← applyWithH goal ``wf_fail h | throwError "wf_fail"
    return
  if lhs.isAppOf ``Result.div then
    let [] ← applyWithH goal ``wf_div h | throwError "wf_div"
    return

  -- 5. `Aeneas.Std.bind` / `Bind.bind`
  if lhs.isAppOfArity ``Aeneas.Std.bind 4 || lhs.isAppOfArity ``Bind.bind 6 then
    let lArgs := lhs.getAppArgs
    let m := lArgs[lArgs.size - 2]!
    let aTy ← instantiateMVars ((← whnfR (← inferType m)).appArg!)
    if !(mentionsTEUCTy aTy) then
      let [sub] ← applyWithH goal ``wf_bind_skip h | throwError "solveTEUC: wf_bind_skip failed"
      let (_, sub) ← sub.intro1P
      let (_, sub) ← sub.intro1P
      let (hk, sub) ← sub.intro1P
      return ← solveTEUC fuel t₀ env₀ ctx₀ ihInfo hk sub
    let [subM, subK] ← applyWithH goal ``wf_bind h | throwError "solveTEUC: wf_bind failed"
    let (_, subM) ← subM.intro1P
    let (ha, subM) ← subM.intro1P
    solveTEUC fuel t₀ env₀ ctx₀ ihInfo ha subM
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (_, subK) ← subK.intro1P
    let (hk, subK) ← subK.intro1P
    return ← solveTEUC fuel t₀ env₀ ctx₀ ihInfo hk subK

  -- 6. `ite` / `dite`
  if lhs.isAppOfArity ``ite 5 then
    let [subT, subE] ← applyWithH goal ``wf_ite h | throwError "solveTEUC: wf_ite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      solveTEUC fuel t₀ env₀ ctx₀ ihInfo h' sub
    return
  if lhs.isAppOfArity ``dite 5 then
    let [subT, subE] ← applyWithH goal ``wf_dite h | throwError "solveTEUC: wf_dite failed"
    for sub in [subT, subE] do
      let (_, sub) ← sub.intro1P
      let (h', sub) ← sub.intro1P
      solveTEUC fuel t₀ env₀ ctx₀ ihInfo h' sub
    return

  -- 7a. IH call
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
              if let some p ← proveTEUC mTy then
                mv.mvarId!.assign p
        let concl' ← instantiateMVars concl
        if ← withReducible (isDefEq concl' gTy) then
          let prf ← instantiateMVars (mkAppN (mkFVar ihFVar) mvars)
          if !(← hasAssignableMVar prf) then
            goal.assign prf
            return

  -- 7b. Registered `teuc_wf` lemma or universe primitive
  if let some fnName := lhs.getAppFn.constName? then
    let env ← getEnv
    let lemName := teucThmName fnName
    if env.contains lemName then
      let lem ← mkConstWithFreshMVarLevels lemName
      let (mvars, _, concl) ← forallMetaTelescope (← inferType lem)
      if mvars.size ≥ 3 then
        let _ ← isDefEq mvars[0]! t₀
        let _ ← isDefEq mvars[1]! env₀
        let _ ← isDefEq mvars[2]! ctx₀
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
              if let some p ← proveTEUC mTy then
                mv.mvarId!.assign p
        let concl' ← instantiateMVars concl
        if ← withReducible (isDefEq concl' gTy) then
          let prf ← instantiateMVars (mkAppN lem mvars)
          if !(← hasAssignableMVar prf) then
            goal.assign prf
            return
    -- Universe primitives
    let univLemOpt : Option Name :=
      if fnName == ``term.Universes.level then some ``universes_level_wf_pair
      else if fnName == ``term.Universes.subst_level then some ``universes_subst_level_wf_pair
      else if fnName == ``term.Universes.succ then some ``universes_succ_wf_pair
      else if fnName == ``term.Universes.imax then some ``universes_imax_wf_pair
      else if fnName == ``term.Universes.param_levels then some ``universes_param_levels_wf_pair
      else none
    if let some uLem := univLemOpt then
      let args := lhs.getAppArgs
      if args.size > 0 then
        let u := args[0]!
        let lv ← mkProjection u `levels
        if let (some hw, some hf) := (← proveTEUC (← mkAppM ``ArenaWF #[lv]),
                                      ← proveTEUC (← mkAppM ``Layered.Nbe.LevelMapFlatOK #[u])) then
          let uwf ← mkAppM uLem #[hw, hf, mkFVar h]
          let prf ← mkAppM ``And.intro #[mkConst ``True.intro, uwf]
          if ← isDefEq (← inferType prf) gTy then
            goal.assign prf
            return

  -- 8. Matcher / `casesOn`
  if let some m ← matchMatcherApp? lhs (alsoCasesOn := true) then
    if let some d := m.discrs[0]? then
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
        solveTEUC fuel t₀ env₀ ctx₀ ihInfo hNew' sub
      return

  -- 9. Unfold matcher head
  if let some fnName := lhs.getAppFn.constName? then
    if (← isMatcher fnName) then
      let some lhs' ← unfoldDefinition? lhs | throwError "cannot unfold matcher {fnName}"
      let (h', goal) ← changeHyp goal h (← mkEq lhs' (hTy.getArg! 2))
      return ← solveTEUC fuel t₀ env₀ ctx₀ ihInfo h' goal

  throwError "solveTEUC: stuck on\n  lhs: {lhs}\n  goal: {gTy}"
where
  dsimpExpr (e : Expr) : MetaM Expr := do
    let (res, _) ← Meta.dsimp e (← Simp.mkContext)
    return res

/-- Command `derive_teuc_wf <fn>` derives and registers `<fn>.teuc_wf`. -/
elab "derive_teuc_wf " fnIdent:ident : command => liftTermElabM do
  let fnName ← realizeGlobalConstNoOverloadWithInfo fnIdent
  let env ← getEnv
  let some ci := env.find? fnName | throwError "unknown constant {fnName}"
  let fnConst := mkConst fnName (ci.levelParams.map Level.param)
  let fnTy ← inferType fnConst
  let (fullTy, argCount, wfCount, fnParamNames) ←
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ =>
      forallTelescope fnTy fun xs retTy => do
        let retTy ← whnfR retTy
        unless retTy.isAppOfArity ``Result 1 do
          throwError "derive_teuc_wf: {fnName} does not return Result"
        let rTy := retTy.appArg!
        let mut wfDecls : Array (Name × Expr) := #[]
        for x in xs do
          let xTy ← inferType x
          if mentionsTEUCTy xTy then
            wfDecls := wfDecls.push (`hwf, ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, x])
        let fullBody ←
          withLocalDeclD `r rTy fun r =>
            withLocalDeclsDND wfDecls fun wfFVars => do
              let hEqTy ← mkEq (mkAppN fnConst xs) (← mkAppM ``Result.ok #[r])
              withLocalDeclD `h hEqTy fun h => do
                let concl ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, r]
                mkForallFVars (#[r] ++ wfFVars ++ #[h]) concl
        let fullTy ← mkForallFVars (#[t₀, env₀, ctx₀] ++ xs) fullBody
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
    let (t0FV, g1) ← g.intro1P
    let (e0FV, g2) ← g1.intro1P
    let (c0FV, g3) ← g2.intro1P
    g := g3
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
    let [gStep] := goalsAfter | throwError "derive_teuc_wf: partial_induct left {goalsAfter.length} goals"
    let (fFVar, gStep) ← gStep.intro1P
    let (ihFVar, gStep) ← gStep.intro1P
    let mut gCur := gStep
    for _ in [:reverted.size] do
      let (_, g') ← gCur.intro1P
      gCur := g'
    let (_, g') ← gCur.intro1P -- r
    gCur := g'
    for _ in [:wfCount] do
      let (_, g') ← gCur.intro1P
      gCur := g'
    let (hFVar, g') ← gCur.intro1P
    gCur := g'
    solveTEUC 250 (mkFVar t0FV) (mkFVar e0FV) (mkFVar c0FV) (some (ihFVar, mkFVar fFVar)) hFVar gCur
  else
    let (t0FV, g1) ← g.intro1P
    let (e0FV, g2) ← g1.intro1P
    let (c0FV, g3) ← g2.intro1P
    g := g3
    for _ in [:argCount] do
      let (_, g') ← g.intro1P
      g := g'
    let (_, g') ← g.intro1P -- r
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
    solveTEUC 250 (mkFVar t0FV) (mkFVar e0FV) (mkFVar c0FV) none hFVar' g'
  let thmVal ← instantiateMVars mvar
  let thmName := teucThmName fnName
  addDecl (.thmDecl {
    «name» := thmName
    levelParams := ci.levelParams
    type := fullTy
    value := thmVal
  })

/-! ### 4. The transitive `Engine` / `Store` / `Budget` helpers in topological order -/

-- Deriving `t`/`env`/`context`/`s.u` frame & WF preservation across the pure/external helpers.
derive_teuc_wf Kernel.nbe.region.Engine.insert_nat_id
derive_teuc_wf Kernel.nbe.region.Engine.insert_head
derive_teuc_wf Kernel.nbe.region.Engine.set_whnf
derive_teuc_wf Kernel.nbe.region.Engine.set_red
derive_teuc_wf Kernel.nbe.region.Engine.insert_literal
derive_teuc_wf Kernel.nbe.region.Engine.insert_subst_id
derive_teuc_wf Kernel.nbe.region.Engine.insert_var
derive_teuc_wf Kernel.nbe.region.Engine.insert_sort
derive_teuc_wf Kernel.nbe.region.Engine.insert_eval_region
derive_teuc_wf Kernel.nbe.region.Engine.insert_closure
derive_teuc_wf Kernel.nbe.region.Engine.insert_unfolded
derive_teuc_wf Kernel.nbe.Store.record_congruence
derive_teuc_wf Kernel.nbe.region.Engine.record_congruence_region
derive_teuc_wf Kernel.nbe.region.Engine.insert_conv_verdict
derive_teuc_wf Kernel.nbe.region.Engine.insert_prop
derive_teuc_wf Kernel.nbe.region.Engine.insert_checked
derive_teuc_wf Kernel.nbe.region.Engine.insert_type
derive_teuc_wf Kernel.nbe.region.Engine.insert_infer
derive_teuc_wf Kernel.nbe.region.Engine.record_expensive_whnf

derive_teuc_wf Kernel.nbe.Engine.absent_arguments_loop0
derive_teuc_wf Kernel.nbe.Engine.absent_arguments_loop1
derive_teuc_wf Kernel.nbe.Engine.absent_arguments
derive_teuc_wf Kernel.nbe.Engine.apply_many_loop0_loop0
derive_teuc_wf Kernel.nbe.Engine.binds_unused
derive_teuc_wf Kernel.nbe.Engine.fail
derive_teuc_wf Kernel.nbe.Engine.unknown_decl
derive_teuc_wf Kernel.nbe.Engine.decl
derive_teuc_wf Kernel.nbe.Engine.check_constant
derive_teuc_wf Kernel.nbe.Engine.import_level
derive_teuc_wf Kernel.nbe.Engine.const_levels_loop
derive_teuc_wf Kernel.nbe.Engine.list
derive_teuc_wf Kernel.nbe.Engine.const_levels
derive_teuc_wf Kernel.nbe.Engine.push
derive_teuc_wf Kernel.nbe.Engine.constant
derive_teuc_wf Kernel.nbe.Engine.subst_level
derive_teuc_wf Kernel.nbe.Engine.subst_list_loop
derive_teuc_wf Kernel.nbe.Engine.subst_list
derive_teuc_wf Kernel.nbe.Engine.eval_const_head
derive_teuc_wf Kernel.nbe.Engine.fail_str
derive_teuc_wf Kernel.nbe.Engine.collect_values_slice_loop0_loop0
derive_teuc_wf Kernel.nbe.Engine.collect_values_slice_loop0_loop1
derive_teuc_wf Kernel.nbe.Engine.collect_values_slice_loop0
derive_teuc_wf Kernel.nbe.Engine.collect_values_slice
derive_teuc_wf Kernel.nbe.Engine.fail_lookup
derive_teuc_wf Kernel.nbe.Engine.intern_frame_one_inner
derive_teuc_wf Kernel.nbe.Engine.intern_frame_one_scratch
derive_teuc_wf Kernel.nbe.Engine.intern_frame_one
derive_teuc_wf Kernel.nbe.Engine.intern_frame_inner
derive_teuc_wf Kernel.nbe.Engine.intern_frame_scratch
derive_teuc_wf Kernel.nbe.Engine.intern_frame
derive_teuc_wf Kernel.nbe.Engine.lookup
derive_teuc_wf Kernel.nbe.Engine.prune
derive_teuc_wf Kernel.nbe.Engine.masked_key
derive_teuc_wf Kernel.nbe.Engine.complete_env_loop0
derive_teuc_wf Kernel.nbe.Engine.complete_env_loop1
derive_teuc_wf Kernel.nbe.Engine.complete_env
derive_teuc_wf Kernel.nbe.Engine.exact_vars_loop0_loop0
derive_teuc_wf Kernel.nbe.Engine.exact_vars_loop0
derive_teuc_wf Kernel.nbe.Engine.exact_vars
derive_teuc_wf Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_teuc_wf Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_teuc_wf Kernel.nbe.Engine.sparse_frame
derive_teuc_wf Kernel.nbe.Engine.prune_sparse_loop0
derive_teuc_wf Kernel.nbe.Engine.prune_sparse
derive_teuc_wf Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_teuc_wf Kernel.nbe.Engine.sparse_key_loop1_loop1
derive_teuc_wf Kernel.nbe.Engine.sparse_key_loop1
derive_teuc_wf Kernel.nbe.Engine.sparse_key
derive_teuc_wf Kernel.nbe.Engine.fast_key_env_slow
derive_teuc_wf Kernel.nbe.Engine.fast_key_env_inline
derive_teuc_wf Kernel.nbe.Engine.impl.known
derive_teuc_wf Kernel.nbe.Engine.impl.string_expansion_supported
derive_teuc_wf Kernel.nbe.Engine.infer_compound_loop1_loop0
derive_teuc_wf Kernel.nbe.Engine.level_eq
derive_teuc_wf Kernel.nbe.Engine.levels_eq_loop
derive_teuc_wf Kernel.nbe.Engine.levels_eq
derive_teuc_wf Kernel.nbe.Engine.nat
derive_teuc_wf Kernel.nbe.Engine.literal
derive_teuc_wf Kernel.nbe.Engine.neutral_apply_head_inner
derive_teuc_wf Kernel.nbe.Engine.neutral_apply_head_scratch
derive_teuc_wf Kernel.nbe.Engine.neutral_apply_head
derive_teuc_wf Kernel.nbe.Engine.neutral_apply_slice_inner
derive_teuc_wf Kernel.nbe.Engine.neutral_apply_slice_scratch
derive_teuc_wf Kernel.nbe.Engine.neutral_apply_slice
derive_teuc_wf Kernel.nbe.diagnostic.Engine.diagnostic_state
derive_teuc_wf Kernel.nbe.diagnostic.Engine.diagnostic'
derive_teuc_wf Kernel.nbe.Engine.major_function_expected
derive_teuc_wf Kernel.nbe.Engine.named
derive_teuc_wf Kernel.nbe.Engine.neutral_apply
derive_teuc_wf Kernel.nbe.Engine.nat_constructor
derive_teuc_wf Kernel.nbe.Engine.never_zero
derive_teuc_wf Kernel.nbe.Engine.pi_uses_binder
derive_teuc_wf Kernel.nbe.Engine.same_closure
derive_teuc_wf Kernel.nbe.Engine.same_head
derive_teuc_wf Kernel.nbe.Engine.absent_pair_loop
derive_teuc_wf Kernel.nbe.Engine.absent_pair
derive_teuc_wf Kernel.nbe.Engine.congruent_chain_loop0_loop0
derive_teuc_wf Kernel.nbe.Engine.congruent_chain_loop0
derive_teuc_wf Kernel.nbe.Engine.congruent_chain
derive_teuc_wf Kernel.nbe.Engine.apply_stuck
derive_teuc_wf Kernel.nbe.Engine.check_proj_opaque
private noncomputable def sameOpaqueWFBody (en0 : nbe.Engine) (x y : nbe.V)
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

private theorem same_opaque_wf_body_holds
    (t₀ : term.Terms) (env₀ : env.Environment) (ctx₀ : synthetic.Context)
    (en0 : nbe.Engine) (x y : nbe.V)
    (recCall : nbe.V → nbe.V → Result (Bool × nbe.Engine)) (v6 v8 : nbe.Val) (r : Bool × nbe.Engine)
    (hen0 : TEUCFrame.holds t₀ env₀ ctx₀ en0)
    (hrec : ∀ sx sy, recCall sx sy = Result.ok r → TEUCFrame.holds t₀ env₀ ctx₀ r)
    (h : sameOpaqueWFBody en0 x y recCall v6 v8 = Result.ok r) :
    TEUCFrame.holds t₀ env₀ ctx₀ r := by
  unfold sameOpaqueWFBody at h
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
                | Opaque => exact nbe.Engine.same_head.teuc_wf t₀ env₀ ctx₀ en0 x y r hen0 h
                | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩
              | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩
            · cases Result.ok_injective h; exact ⟨trivial, hen0⟩
          | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩
        · cases Result.ok_injective h; exact ⟨trivial, hen0⟩
      | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩
    | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩
  | _ => cases Result.ok_injective h; exact ⟨trivial, hen0⟩

theorem nbe.Engine.same_opaque_atom_loop.teuc_wf
    (t₀ : term.Terms) (env₀ : env.Environment) (ctx₀ : synthetic.Context)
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
      TEUCFrame.holds t₀ env₀ ctx₀ self →
      TEUCFrame.holds t₀ env₀ ctx₀ t →
      TEUCFrame.holds t₀ env₀ ctx₀ e →
      TEUCFrame.holds t₀ env₀ ctx₀ c →
      TEUCFrame.holds t₀ env₀ ctx₀ s →
      nbe.Engine.same_opaque_atom_loop self t e c s v v1 v2 t1 t2 v3 i b k c1 o b1 n o1 i1 i2 i3
        b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 x y = Result.ok r →
      TEUCFrame.holds t₀ env₀ ctx₀ r := by
  partial_induct nbe.Engine.same_opaque_atom_loop
  intro fn ih x y r hself ht he hc hs h
  have hen0 : TEUCFrame.holds t₀ env₀ ctx₀
      { self with
        t := t, env := e, context := c, s := s, params := v, locals := v1,
        local_binders := v2, local_infer := t1, local_eval := t2, local_values := v3, scope := i,
        unsafe_ := b, known := k, config := c1, string_expansion_supported := o, eager := b1,
        native := n, wanted := o1, d := i1, depth := i2, depth_limit := i3, budget := b2,
        admission := a, in_whnf := b3, first_trial_env := i4, trial_evals := v4, region_at := i5,
        region := o2, dropped_whnf_fps := hm, region_subst_keys := hm1, closures := hm2,
        probe := o3, aborted := b4, failure := o4 } := ⟨ht, he, hc, hs.1, hs.2⟩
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
    exact same_opaque_wf_body_holds t₀ env₀ ctx₀ _ x y fn v6 v8 r hen0
      (fun sx sy hr => ih sx sy r hself ht he hc hs hr) h4

derive_teuc_wf Kernel.nbe.Engine.same_opaque_atom
derive_teuc_wf Kernel.nbe.Engine.string_parts
derive_teuc_wf Kernel.nbe.Engine.string_type
derive_teuc_wf Kernel.nbe.Engine.subst_root
derive_teuc_wf Kernel.limits.Budget.spent
derive_teuc_wf Kernel.nbe.Engine.can_reclaim
derive_teuc_wf Kernel.nbe.Engine.closed_loop_loop
derive_teuc_wf Kernel.nbe.Engine.closed_loop
derive_teuc_wf Kernel.nbe.Engine.closed
derive_teuc_wf Kernel.nbe.Engine.conv_loop
derive_teuc_wf Kernel.nbe.Engine.extend_inner_loop
derive_teuc_wf Kernel.nbe.Engine.extend_inner
derive_teuc_wf Kernel.nbe.Engine.extend_scratch
derive_teuc_wf Kernel.nbe.Engine.extend
derive_teuc_wf Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_teuc_wf Kernel.nbe.Engine.eval_under_args_mut_loop
derive_teuc_wf Kernel.nbe.Engine.fail_depth_limit
derive_teuc_wf Kernel.nbe.Engine.finish_increment_pending_loop
derive_teuc_wf Kernel.nbe.Engine.finish_increment_pending
derive_teuc_wf Kernel.nbe.Engine.fresh
derive_teuc_wf Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_teuc_wf Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_teuc_wf Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_teuc_wf Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_teuc_wf Kernel.nbe.Engine.nat_predecessor
derive_teuc_wf Kernel.nbe.Engine.native_count
derive_teuc_wf Kernel.nbe.Engine.oversized_nat
derive_teuc_wf Kernel.nbe.Engine.neutral_proj
derive_teuc_wf Kernel.nbe.Engine.projection_error
derive_teuc_wf Kernel.nbe.Engine.collect_values_pushed
derive_teuc_wf Kernel.nbe.Engine.prune_pushed
derive_teuc_wf Kernel.nbe.Engine.sort
derive_teuc_wf Kernel.nbe.Engine.take_error_if_msg
derive_teuc_wf Kernel.nbe.Engine.value_type_expected
derive_teuc_wf Kernel.nbe.Engine.whnf_walk_loop0
derive_teuc_wf Kernel.nbe.Engine.whnf_walk_loop1
derive_teuc_wf Kernel.nbe.Engine.nat_from_whnf_loop1
derive_teuc_wf Kernel.nbe.diagnostic.Engine.binder_failure
derive_teuc_wf Kernel.nbe.diagnostic.Engine.replace_invalid_proj
derive_teuc_wf Kernel.nbe.diagnostic.Engine.source_binder
derive_teuc_wf Kernel.nbe.reduction.ReductionCheckpoint.new
derive_teuc_wf Kernel.nbe.reduction.ReductionCheckpoint.restore

derive_teuc_wf Kernel.nbe.region.Engine.truncate_to_frame
derive_teuc_wf Kernel.nbe.region.Engine.exit_conv_region_loop
derive_teuc_wf Kernel.nbe.region.Engine.exit_conv_region
derive_teuc_wf Kernel.nbe.region.Engine.stamp_region_whnf_on_exit
derive_teuc_wf Kernel.nbe.region.Engine.set_domain
derive_teuc_wf Kernel.nbe.region.Engine.reinstall_plan_loop0_loop0
derive_teuc_wf Kernel.nbe.region.Engine.reinstall_plan_loop0
derive_teuc_wf Kernel.nbe.region.Engine.reinstall_plan_loop1
derive_teuc_wf Kernel.nbe.region.Engine.reinstall_plan
derive_teuc_wf Kernel.nbe.region.Engine.transfer_region_loop2
derive_teuc_wf Kernel.nbe.region.Engine.transfer_region_loop3
derive_teuc_wf Kernel.nbe.region.Engine.transfer_region_loop4
derive_teuc_wf Kernel.nbe.region.Engine.transfer_region
derive_teuc_wf Kernel.nbe.region.Engine.exit_whnf_region_loop0
derive_teuc_wf Kernel.nbe.region.Engine.exit_whnf_region_loop1
derive_teuc_wf Kernel.nbe.region.Engine.exit_whnf_region
derive_teuc_wf Kernel.nbe.region.Engine.checkpoint_region
derive_teuc_wf Kernel.nbe.region.Engine.open_region
derive_teuc_wf Kernel.nbe.region.Engine.maybe_open_region
derive_teuc_wf Kernel.nbe.Engine.whnf_walk_inner_loop0_loop0
derive_teuc_wf Kernel.nbe.Engine.conv_inner_loop0_loop0


end Layered.Stateful.EvalPollSim.WF
