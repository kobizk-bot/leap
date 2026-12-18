import Layered.Check.InductiveBridge

/-!
# Reading Π Telescopes Under Rigid Binders

The inference of a Π type checks each domain in an environment that holds rigid variables for the earlier
binders. Reading such a domain into `Metalean` needs a frame in which those rigid variables stand for
variables of a context. This module extends such a frame by one binder whose domain inference, sort and
evaluation are certified, the step `sound_inferPi` takes for its body.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement (LocalContext ExprDenotes arenaCell liftFree)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv SubstEquiv ctxEquiv_toLeft substEquiv_lift)

namespace Layered.Check

/-- One rigid binder: a domain whose inference, sort and evaluation are certified denotes a type in the
frame, and the frame extends by it, with the binder's rigid variable standing for the new last variable. -/
theorem rigidBinder_step {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv} {dom : U32} {dt d : CVal}
    {u₁ : Lvl} {k : Nat}
    (hkm : GenKnownMatch W g)
    (hInf : Derives W Δ (.infer .full σ dom dt)) (hWh : Derives W Δ (.whnf dt (.sort u₁)))
    (hEv : Derives W Δ (.eval σ dom d)) (hdBk : d.Below k)
    (hu : Δ.unsafe_ = false) (L : LogicalWorld)
    (hLI : WorldAgreesC W g (Form.inputNames W Δ (.infer .full σ dom dt)) L)
    (hLW : WorldAgreesC W g (Form.inputNames W Δ (.whnf dt (.sort u₁))) L)
    (hLE : WorldAgreesC W g (Form.inputNames W Δ (.eval σ dom d)) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    {n len : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len))
    (sub : Subst L.ζ L.ps.length len n)
    (hΓ : L.E[Γ] ⊢ ok) (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hρ : RigidDomBelow ρ.rigid k) (hloc : LocalsOK W L Γ ρ Δ.locals) (hσB : σ.Below k)
    (hσid : σ.noSubst = true) (hfm : FreeMapAgrees ρ.loc φ sub)
    (hσ : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W dom i)) :
    ∃ (d' : Expr L.ζ L.ps.length len) (D' : Expr L.ζ L.ps.length n) (lv₁ : Level L.ps.length),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ dom d' ∧
      ExprProjTeleOK L.E L.B L.nodes dom d' ∧ LvlDenotes L.ps u₁ lv₁ ∧
      (L.E[Γ] ⊢ d'.subst sub : .sort lv₁) ∧ (L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort lv₁) ∧
      RepC W L Γ ρ d D' ∧
      (∀ d₂ : Expr L.ζ L.ps.length len, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ dom d₂ →
        L.E[Γ] ⊢ d'.subst sub ≡ d₂.subst sub : .sort lv₁) ∧
      (L.E[Γ.snoc D'] ⊢ ok) ∧ CtxEquiv L.E (Ξ.snocVar d').toCtx (Γ.snoc D') ∧
      SubstEquiv L.E (Γ.snoc D') sub.lift (Ξ.snocVar d').letSubst ∧
      RigidDomBelow ((ρ.restrictRigid k).extendRigid k).rigid (k + 1) ∧
      LocalsOK W L (Γ.snoc D') ((ρ.restrictRigid k).extendRigid k) Δ.locals ∧
      FreeMapAgrees ((ρ.restrictRigid k).extendRigid k).loc (liftFree φ) sub.lift ∧
      ∀ (sup : Nat → Prop),
        CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => sup (i + 1)) →
        CEnvRepOn W L (Γ.snoc D') ((ρ.restrictRigid k).extendRigid k) (σ.push (.rigidVar k d)) L.ps L.hnodup
          (len + 1) Level.param sub.lift sup := by
  have ihDom : MotiveInferFull W g Δ σ dom dt := derives_sound hkm hInf
  have ihDtW : MotiveWhnf W g Δ dt (.sort u₁) := derives_sound hkm hWh
  have ihEvD : MotiveEval W g Δ σ dom d := derives_sound hkm hEv
  obtain ⟨hdtB, d', dt', hdDen, hdpt, hdtRep, hdTy, hdAlt⟩ :=
    ihDom.2 hu L hLI hLps hLu k Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ
  obtain ⟨uDt, hdtSort⟩ := hdTy.regular
  obtain ⟨_, su₁', hsu₁Rep, hdtW⟩ := ihDtW.2 L hLW k Γ ρ dt' hΓ hρ hloc.2 hdtB hdtRep ⟨.sort uDt, hdtSort⟩
  cases hsu₁Rep with
  | @sort _ lv₁ hlv₁ =>
    have hdLv₁ : L.E[Γ] ⊢ d'.subst sub : .sort lv₁ := Defeq.defeqDF (hdtW (.sort uDt) hdtSort) hdTy
    have hdLv₁_instL : L.E[Γ] ⊢ (d'{Level.param (ℓ := L.ps.length)}).subst sub : .sort lv₁ := by simpa using hdLv₁
    obtain ⟨_, D', hDRep, hDEq⟩ :=
      ihEvD.2 L hLE k Γ ρ L.ps L.hnodup len Ξ φ Level.param sub d' hΓ hρ hloc.2 hσB hfm.1 hσ hdDen hdpt
        ⟨.sort lv₁, hdLv₁_instL⟩
    have hDEq' : L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort lv₁ := by simpa using hDEq (.sort lv₁) hdLv₁_instL
    have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨lv₁, hDEq'.right⟩
    have hDsubXi : L.E[Γ] ⊢ d'.subst sub ≡ d'.subst Ξ.letSubst : .sort lv₁ :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hdLv₁
    have hctx' : CtxEquiv L.E (Ξ.snocVar d').toCtx (Γ.snoc D') :=
      .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx (hDsubXi.symm.trans hDEq')))
    have hsubEq' : SubstEquiv L.E (Γ.snoc D') sub.lift (Ξ.snocVar d').letSubst := substEquiv_lift hsubEq
    let ρr := ρ.restrictRigid k
    let ρ' := ρr.extendRigid k
    have hloc' : LocalsOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
    have hDRep_r := repC_frame L k Γ ρ ρr d D' hdBk rfl (restrictRigid_agree ρ.rigid k) hDRep
    have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k d) (.var (Fin.last n)) :=
      RepC.rigidVar hdBk hDRep_r
    refine ⟨d', D', lv₁, hdDen, hdpt, hlv₁, hdLv₁, hDEq', hDRep,
      fun d₂ hd₂ => Defeq.defeqDF (hdtW (.sort uDt) hdtSort) (hdAlt d₂ hd₂), hΓD', hctx', hsubEq',
      RigidDomBelow.restrict.extend, hloc', hfm.lift, fun sup hσsup => ?_⟩
    have hσB_w := cEnvRepOn_wk_extendRigid hσB (D := D')
      (cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) hσB rfl (restrictRigid_agree ρ.rigid k) hσsup)
    have h1 := hσB_w.push (sup := sup) hRigidRep
      ⟨D'.wk, by simpa [Metalean.Ctx.get_last] using hΓD'.var (Fin.last n)⟩
    rwa [subst_wk_extend_last] at h1


/-- A binder whose rigid variable the rest of the telescope never reads: the frame takes it as a let-bound
variable with a placeholder value, leaving the context unchanged. -/
theorem rigidBinder_skip {W : World} {L : LogicalWorld} {σ : CEnv} {n len : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len))
    (sub : Subst L.ζ L.ps.length len n) (A : Expr L.ζ L.ps.length len) (a : CVal)
    (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hfm : FreeMapAgrees ρ.loc φ sub) :
    CtxEquiv L.E (Ξ.snocLet A (.sort .zero)).toCtx Γ ∧
      SubstEquiv L.E Γ (sub.extend (.sort .zero)) (Ξ.snocLet A (.sort .zero)).letSubst ∧
      FreeMapAgrees ρ.loc (liftFree φ) (sub.extend (.sort .zero)) ∧
      ∀ (sup : Nat → Prop), ¬ sup 0 →
        CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => sup (i + 1)) →
        CEnvRepOn W L Γ ρ (σ.push a) L.ps L.hnodup (len + 1) Level.param (sub.extend (.sort .zero)) sup := by
  refine ⟨hctx, fun i => ?_, hfm.extend _, fun sup h0 hσ =>
    hσ.push_unused h0 ⟨.sort (.succ .zero), .sortDF⟩⟩
  cases i using Fin.lastCases with
  | last =>
    exact .inl ((Subst.extend_last sub (.sort .zero)).trans
      (Subst.extend_last Ξ.letSubst (.sort .zero)).symm)
  | cast w =>
    simp only [LocalContext.letSubst, Subst.extend_castSucc]
    exact hsubEq w


/-- The names of a masked environment avoid the mask. -/
theorem cEnvNames_maskEnv_clean {W : World} {S : U32 → Bool} {F : Nat → Prop} {c : U32} :
    ∀ {σ : CEnv}, CEnvNames W.node (maskEnv W S F σ) c → S c = false
  | .mk s cs, h => by
    have key : ∀ (cs : List (Option CVal)) a, some a ∈ maskCells W S F cs →
        ∃ b, CleanVal W S F b ∧ a = maskVal W S F b := by
      intro cs
      induction cs with
      | nil => intro a h; simp [maskCells] at h
      | cons o cs ih =>
        intro a h
        cases o with
        | none =>
          simp only [maskCells, List.mem_cons] at h
          rcases h with h | h
          · cases h
          · exact ih a h
        | some b =>
          simp only [maskCells, List.mem_cons] at h
          rcases h with h | h
          · split at h
            · rename_i hb
              cases h
              exact ⟨b, @of_decide_eq_true _ (Classical.propDecidable _) hb, rfl⟩
            · cases h
          · exact ih a h
    cases h with
    | cell hmem hnm =>
      obtain ⟨b, hb, rfl⟩ := key cs _ hmem
      exact cValNames_maskVal_clean hb hnm

/-- One kept Π binder of an inference in the world `W`: its domain's certificates strengthen into the world
`W₀` with `S` masked, the domain reads in the frame, and the frame extends by it for the body, whose inference
the peel exposes. -/
theorem rigidPi_keep {W₀ W : World} {S : U32 → Bool} {F : Nat → Prop} {g : GenContextC} {Δ Δ₀ : Ctx}
    (hSub : WorldSubClosed W₀ W S) (hKnown : KnownClean W₀ S) (hLocSub : LocalsSubClosed W₀ S F Δ₀ Δ)
    (hkm : GenKnownMatch W₀ g) (hu : Δ₀.unsafe_ = false) (L : LogicalWorld)
    (hL : WorldAgreesC W₀ g (fun c => S c = false) L) (hLps : L.ps = Δ₀.params) (hLu : L.unsafe_ = false)
    (hCtx : ∀ c, CCtxNames W₀.node Δ₀ c → S c = false)
    {σ : CEnv} {e dom body : U32} {τ : CVal}
    (hInf : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Pi dom body))
    (hdomC : CleanTerm W₀ S F dom) (hσC : CleanEnvFor W₀ S F dom σ)
    {n len : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len))
    (sub : Subst L.ζ L.ps.length len n)
    (hΓ : L.E[Γ] ⊢ ok) (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hloc : LocalsOK W₀ L Γ ρ Δ₀.locals) (hσid : σ.noSubst = true) (hfm : FreeMapAgrees ρ.loc φ sub)
    (hσRep : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ) L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ e i)) :
    ∃ (σ' : CEnv) (k : Nat) (d bt : CVal) (u₁ u₂ : Lvl) (d' : Expr L.ζ L.ps.length len)
      (D' : Expr L.ζ L.ps.length n) (lv₁ : Level L.ps.length) (ρ' : VarMap L.ζ L.ps.length (n + 1)),
      Agree W e σ' σ ∧ σ'.Restricts σ ∧ CleanVal W₀ S F d ∧
      Derives W Δ (.infer .full (σ'.push (.rigidVar k d)) body bt) ∧ Derives W Δ (.whnf bt (.sort u₂)) ∧
      τ = .sort (u₁.imax u₂) ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ dom d' ∧
      ExprProjTeleOK L.E L.B L.nodes dom d' ∧ LvlDenotes L.ps u₁ lv₁ ∧
      (L.E[Γ] ⊢ d'.subst sub : .sort lv₁) ∧ (L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort lv₁) ∧
      (∀ d₂ : Expr L.ζ L.ps.length len, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ dom d₂ →
        L.E[Γ] ⊢ d'.subst sub ≡ d₂.subst sub : .sort lv₁) ∧
      (L.E[Γ.snoc D'] ⊢ ok) ∧ CtxEquiv L.E (Ξ.snocVar d').toCtx (Γ.snoc D') ∧
      SubstEquiv L.E (Γ.snoc D') sub.lift (Ξ.snocVar d').letSubst ∧
      LocalsOK W₀ L (Γ.snoc D') ρ' Δ₀.locals ∧ FreeMapAgrees ρ'.loc (liftFree φ) sub.lift ∧
      CEnvRepOn W₀ L (Γ.snoc D') ρ' (maskEnv W₀ S F (σ'.push (.rigidVar k d))) L.ps L.hnodup (len + 1)
        Level.param sub.lift (fun i => ¬ Avoids W₀ body i) ∧
      (σ'.push (.rigidVar k d)).Below (k + 1) := by
  obtain ⟨σ', dt, u₁, d, k, bt, u₂, hag, hres, hDomInf, hDtWh, hEvD, hσ'B, hdB, hBodyInf, hBtWh, hτ⟩ :=
    derives_inferFull_pi_inv hInf hnd
  have hσ'C : CleanEnvFor W₀ S F dom σ' := cleanEnvFor_restricts hres hσC
  obtain ⟨cdt, hDomInf₀⟩ := derives_strengthen_stage1 hSub hKnown hDomInf hLocSub ⟨hσ'C, hdomC⟩
  obtain ⟨_, hDtWh₀⟩ := derives_strengthen_stage1 hSub hKnown hDtWh hLocSub cdt
  obtain ⟨cd, hEvD₀⟩ := derives_strengthen_stage1 hSub hKnown hEvD hLocSub ⟨hσ'C, hdomC⟩
  have hnd₀ : W₀.node e = some (.Pi dom body) := by rw [hSub.node_eq]; exact hnd
  have hσ'Rep : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ') L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ e i) :=
    cEnvRepOn_of_agree_restricts (maskEnv_agree hSub.node_eq hag) (maskEnv_restricts hres) hσRep
  have hσ'D : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ') L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ dom i) := hσ'Rep.mono (fun _ hi hav => hi (avoids_pi_dom' hnd₀ hav))
  let ρr := ρ.restrictRigid k
  have hσ'Dr : CEnvRepOn W₀ L Γ ρr (maskEnv W₀ S F σ') L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ dom i) :=
    cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) ((mask_below).2.2 hσ'B) rfl (restrictRigid_agree ρ.rigid k) hσ'D
  have hNames : ∀ c, CEnvNames W₀.node (maskEnv W₀ S F σ') c ∨ CTermNames W₀.node dom c → S c = false :=
    fun c hc => hc.elim cEnvNames_maskEnv_clean (hdomC.1 c)
  have hLI : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀
      (.infer .full (maskEnv W₀ S F σ') dom (maskVal W₀ S F dt))) L :=
    hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => hNames c h)
  have hLW : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.whnf (maskVal W₀ S F dt) (.sort u₁))) L :=
    hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => cValNames_maskVal_clean cdt h)
  have hLE : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.eval (maskEnv W₀ S F σ') dom (maskVal W₀ S F d))) L :=
    hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => hNames c h)
  obtain ⟨d', D', lv₁, hdDen, hdpt, hlv₁, hdTy, hDEq, _, hdAlt, hΓD', hctx', hsubEq', _, hloc', hfm', hpush⟩ :=
    rigidBinder_step hkm hDomInf₀ hDtWh₀ hEvD₀ ((mask_below).1 hdB) hu L hLI hLW hLE hLps hLu Γ ρr Ξ φ sub
      hΓ hctx hsubEq RigidDomBelow.restrict (hloc.restrictRigid (k := k)) ((mask_below).2.2 hσ'B)
      (by rw [maskEnv_noSubst]; simp only [CEnv.noSubst, hres.1]; exact hσid) hfm hσ'Dr
  refine ⟨σ', k, d, bt, u₁, u₂, d', D', lv₁, _, hag, hres, cd, hBodyInf, hBtWh, hτ, hdDen, hdpt, hlv₁, hdTy, hDEq,
    hdAlt, hΓD', hctx', hsubEq', hloc', hfm', ?_, (hσ'B.mono (Nat.le_succ k)).push (Nbe.CVal.Below.rigidVar hdB)⟩
  rw [maskEnv_push_clean (a := .rigidVar _ _) ⟨cd, trivial⟩]
  exact hpush _ (cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) ((mask_below).2.2 hσ'B) rfl (restrictRigid_agree ρ.rigid k)
    (hσ'Rep.mono (fun _ hi hav => hi (avoids_pi_body' hnd₀ hav))))


/-- A frame represents an environment extended at the front by a cell that its support never reads. -/
theorem cEnvRepOn_cons_unused {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {σ : CEnv} {k : Nat} {sub : Subst L.ζ L.ps.length k n} {sup : Nat → Prop} (o : Option CVal)
    {a' : Expr L.ζ L.ps.length n} (h0 : ¬ sup 0)
    (hσ : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => sup (i + 1)))
    (hty : ∃ T, L.E[Γ] ⊢ a' : T) :
    CEnvRepOn W L Γ ρ (.mk σ.substOpt (o :: σ.cells)) L.ps L.hnodup (k + 1) Level.param (sub.extend a') sup := by
  refine ⟨hσ.1, ?_, ?_, ?_⟩
  · intro v
    cases v using Fin.lastCases with
    | last => simpa [Subst.extend] using hty
    | cast w => simpa [Subst.extend] using hσ.2.1 w
  · intro j v hc
    cases j with
    | zero => exact Nat.zero_lt_succ k
    | succ j' => exact Nat.succ_lt_succ (hσ.2.2.1 j' v hc)
  · intro i hi hs
    cases i with
    | zero => exact (h0 hs).elim
    | succ j =>
      obtain ⟨v, hcell, hrep⟩ := hσ.2.2.2 j (Nat.lt_of_succ_lt_succ hi) hs
      refine ⟨v, hcell, ?_⟩
      have hidx : (⟨k + 1 - 1 - (j + 1), by omega⟩ : Fin (k + 1)) =
          Fin.castSucc ⟨k - 1 - j, by omega⟩ := by ext; simp; omega
      rw [hidx, Subst.extend_castSucc]
      exact hrep

theorem maskEnv_push (W₀ : World) (S : U32 → Bool) (F : Nat → Prop) (σ : CEnv) (a : CVal) :
    ∃ o, maskEnv W₀ S F (σ.push a) = .mk (maskEnv W₀ S F σ).substOpt (o :: (maskEnv W₀ S F σ).cells) := by
  cases σ with
  | mk s cs => exact ⟨_, by simp only [CEnv.push, maskEnv, maskCells]; rfl⟩

/-- One skipped Π binder of an inference: the body never reads the binder, so the frame takes it as a
placeholder let without reading its domain. -/
theorem rigidPi_skip {W₀ W : World} {S : U32 → Bool} {F : Nat → Prop} {Δ : Ctx}
    (hSub : WorldSubClosed W₀ W S) (L : LogicalWorld)
    {σ : CEnv} {e dom body : U32} {τ : CVal}
    (hInf : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Pi dom body))
    (hav0 : Avoids W body 0)
    {n len : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len))
    (sub : Subst L.ζ L.ps.length len n)
    (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hfm : FreeMapAgrees ρ.loc φ sub)
    (hσRep : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ) L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ e i)) :
    ∃ (σ' : CEnv) (k : Nat) (d bt : CVal) (u₁ u₂ : Lvl),
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      Derives W Δ (.infer .full (σ'.push (.rigidVar k d)) body bt) ∧ Derives W Δ (.whnf bt (.sort u₂)) ∧
      τ = .sort (u₁.imax u₂) ∧
      CtxEquiv L.E (Ξ.snocLet (.sort .zero) (.sort .zero)).toCtx Γ ∧
      SubstEquiv L.E Γ (sub.extend (.sort .zero)) (Ξ.snocLet (.sort .zero) (.sort .zero)).letSubst ∧
      FreeMapAgrees ρ.loc (liftFree φ) (sub.extend (.sort .zero)) ∧
      CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F (σ'.push (.rigidVar k d))) L.ps L.hnodup (len + 1)
        Level.param (sub.extend (.sort .zero)) (fun i => ¬ Avoids W₀ body i) ∧
      (σ'.push (.rigidVar k d)).Below (k + 1) := by
  obtain ⟨σ', _, u₁, d, k, bt, u₂, hag, hres, _, _, _, hσ'B, hdB, hBodyInf, hBtWh, hτ⟩ :=
    derives_inferFull_pi_inv hInf hnd
  have hnd₀ : W₀.node e = some (.Pi dom body) := by rw [hSub.node_eq]; exact hnd
  have hav0₀ : Avoids W₀ body 0 := (avoids_world_eq hSub.node_eq).mpr hav0
  have hσ'Rep : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ') L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ e i) :=
    cEnvRepOn_of_agree_restricts (maskEnv_agree hSub.node_eq hag) (maskEnv_restricts hres) hσRep
  obtain ⟨hctx', hsubEq', hfm', _⟩ :=
    rigidBinder_skip (W := W₀) (σ := maskEnv W₀ S F σ') Γ ρ Ξ φ sub (.sort .zero) .unused hctx hsubEq hfm
  refine ⟨σ', k, d, bt, u₁, u₂, hag, hres, hBodyInf, hBtWh, hτ, hctx', hsubEq', hfm', ?_,
    (hσ'B.mono (Nat.le_succ k)).push (Nbe.CVal.Below.rigidVar hdB)⟩
  obtain ⟨o, ho⟩ := maskEnv_push W₀ S F σ' (.rigidVar k d)
  rw [ho]
  exact cEnvRepOn_cons_unused o (fun h => h hav0₀)
    (hσ'Rep.mono (fun _ hi hav => hi (avoids_pi_body' hnd₀ hav))) ⟨.sort (.succ .zero), .sortDF⟩


/-- The application spine of a node: the head `h` applied to `args`, outermost argument last. -/
inductive NodeSpine (node : U32 → Option expr_ast.Node) (h : U32) : U32 → List U32 → Prop
  | head : (∀ f a, node h ≠ some (.App f a)) → NodeSpine node h h List.nil
  | app {e f a : U32} {args : List U32} : node e = some (.App f a) → NodeSpine node h f args →
      NodeSpine node h e (args ++ [a])

theorem NodeSpine.not_lam {node : U32 → Option expr_ast.Node} {e h : U32} {args : List U32}
    (hs : NodeSpine node h e args) (hh : ∀ d b, node h ≠ some (.Lam d b)) :
    ∀ d b, node e ≠ some (.Lam d b) := by
  cases hs with
  | head _ => exact hh
  | app hnd _ => intro d b hl; rw [hnd] at hl; cases hl

private theorem forall₂_snoc_rigid' {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} {a : α} {b : β}
    (h : List.Forall₂ R l₁ l₂) (hab : R a b) : List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons hxy _ ih => exact .cons hxy ih

/-- A node's application spine follows the spine of the raw term it denotes. -/
theorem nodeSpine_of_raw {nodes : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) :
    ∃ (h : U32) (args : List U32), NodeSpine (fun u : U32 => nodes u.val) h e args ∧
      RawTermDenotes nodes h (RawTerm.spine r).1 ∧ List.Forall₂ (RawTermDenotes nodes) args (RawTerm.spine r).2 := by
  induction hr with
  | app hc _ ha ihf _ =>
    obtain ⟨h, args, hs, hh, hargs⟩ := ihf
    exact ⟨h, args ++ [_], .app hc hs, by simpa [RawTerm.spine] using hh,
      by simpa [RawTerm.spine] using forall₂_snoc_rigid' hargs ha⟩
  | bound hc => exact ⟨_, [], .head (fun f a h => by rw [hc] at h; cases h), .bound hc, .nil⟩
  | free hc => exact ⟨_, [], .head (fun f a h => by rw [hc] at h; cases h), .free hc, .nil⟩
  | sort hc => exact ⟨_, [], .head (fun f a h => by rw [hc] at h; cases h), .sort hc, .nil⟩
  | const hc => exact ⟨_, [], .head (fun f a h => by rw [hc] at h; cases h), .const hc, .nil⟩
  | lam hc ht hb => exact ⟨_, [], .head (fun f a h => by rw [hc] at h; cases h), .lam hc ht hb, .nil⟩
  | pi hc ht hb => exact ⟨_, [], .head (fun f a h => by rw [hc] at h; cases h), .pi hc ht hb, .nil⟩
  | letE hc ht hv hb =>
    exact ⟨_, [], .head (fun f a h => by rw [hc] at h; cases h), .letE hc ht hv hb, .nil⟩
  | proj hc hs' => exact ⟨_, [], .head (fun f a h => by rw [hc] at h; cases h), .proj hc hs', .nil⟩
  | natLit hc => exact ⟨_, [], .head (fun f a h => by rw [hc] at h; cases h), .natLit hc, .nil⟩
  | strLit hc => exact ⟨_, [], .head (fun f a h => by rw [hc] at h; cases h), .strLit hc, .nil⟩

/-- A type `H` applied step by step through Π types to the arguments `xs`, with result type `R`. -/
inductive PiApps {ζ : Sigs} {ℓ n : Nat} (E : Env ζ) (Γ : Metalean.Ctx ζ ℓ 0 n) (H : Expr ζ ℓ n) :
    List (Expr ζ ℓ n) → Expr ζ ℓ n → Prop
  | nil : PiApps E Γ H List.nil H
  | snoc {xs : List (Expr ζ ℓ n)} {R D R' a : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} :
      PiApps E Γ H xs R → (E[Γ] ⊢ R ≡ .forallE D B typ) → (E[Γ] ⊢ a : D) →
      (E[Γ] ⊢ B.inst a ≡ R' typ) → PiApps E Γ H (xs ++ [a]) R'

private theorem forall₂_snoc_rigid {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} {a : α} {b : β}
    (h : List.Forall₂ R l₁ l₂) (hab : R a b) : List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons hxy _ ih => exact .cons hxy ih

private theorem avoids_app_left' {W : World} {e f a : U32} {i : Nat}
    (hnd : W.node e = some (.App f a)) (h : Avoids W e i) : Avoids W f i := by
  cases h with
  | app h1 hf _ => rw [hnd] at h1; cases h1; exact hf
  | _ => simp_all

private theorem avoids_app_right' {W : World} {e f a : U32} {i : Nat}
    (hnd : W.node e = some (.App f a)) (h : Avoids W e i) : Avoids W a i := by
  cases h with
  | app h1 _ ha => rw [hnd] at h1; cases h1; exact ha
  | _ => simp_all

/-- An application spine of an inference in the world `W` whose arguments are clean: every certificate past
the head strengthens into the world `W₀` with `S` masked, and given the head's type `H`, each argument reads
in the frame and the spine's type is `H` applied to the arguments through its Π types. -/
theorem rigidSpine_read {W₀ W : World} {S : U32 → Bool} {F : Nat → Prop} {g : GenContextC} {Δ Δ₀ : Ctx}
    (hSub : WorldSubClosed W₀ W S) (hKnown : KnownClean W₀ S) (hLocSub : LocalsSubClosed W₀ S F Δ₀ Δ)
    (hkm : GenKnownMatch W₀ g) (hu : Δ₀.unsafe_ = false) (L : LogicalWorld)
    (hL : WorldAgreesC W₀ g (fun c => S c = false) L) (hLps : L.ps = Δ₀.params) (hLu : L.unsafe_ = false)
    (hCtx : ∀ c, CCtxNames W₀.node Δ₀ c → S c = false)
    {n len kd : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len))
    (sub : Subst L.ζ L.ps.length len n)
    (hΓ : L.E[Γ] ⊢ ok) (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hρ : RigidDomBelow ρ.rigid kd) (hloc : LocalsOK W₀ L Γ ρ Δ₀.locals) (hfm : FreeMapAgrees ρ.loc φ sub)
    {h : U32} (hhL : ∀ d b, W.node h ≠ some (.Lam d b)) (Ph : Expr L.ζ L.ps.length n → Prop)
    (hHead : ∀ σ' τ₀, Derives W Δ (.infer .full σ' h τ₀) → σ'.Below kd → σ'.noSubst = true →
      CleanVal W₀ S F τ₀ ∧ (maskVal W₀ S F τ₀).Below kd ∧ ∃ H, RepC W₀ L Γ ρ (maskVal W₀ S F τ₀) H ∧
        (∃ u, L.E[Γ] ⊢ H : .sort u) ∧ Ph H) :
    ∀ {e : U32} {args : List U32}, NodeSpine W.node h e args →
    ∀ {σ : CEnv} {τ : CVal}, Derives W Δ (.infer .full σ e τ) → σ.Below kd → σ.noSubst = true →
      CleanEnvFor W₀ S F e σ → (∀ a ∈ args, CleanTerm W₀ S F a) →
      CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ) L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W₀ e i) →
      ∃ (H : Expr L.ζ L.ps.length n) (xs' : List (Expr L.ζ L.ps.length len)) (R : Expr L.ζ L.ps.length n), Ph H ∧
        List.Forall₂ (fun a a' => ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ a a' ∧
          ∀ a₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ a a₂ →
            ∃ T, L.E[Γ] ⊢ a'.subst sub ≡ a₂.subst sub : T) args xs' ∧
        PiApps L.E Γ H (xs'.map (·.subst sub)) R ∧
        CleanVal W₀ S F τ ∧ (maskVal W₀ S F τ).Below kd ∧ RepC W₀ L Γ ρ (maskVal W₀ S F τ) R ∧
        ∃ u, L.E[Γ] ⊢ R : .sort u := by
  intro e args hs
  induction hs with
  | head _ =>
    intro σ τ hInf hσB hσid _ _ _
    obtain ⟨cτ, hτB, H, hτRep, hH, hPh⟩ := hHead σ τ hInf hσB hσid
    exact ⟨H, [], H, hPh, .nil, .nil, cτ, hτB, hτRep, hH⟩
  | @app e f a fargs hnd hsf ih =>
    intro σ τ hInf hσB hσid hσC hargs hσRep
    have hnd₀ : W₀.node e = some (.App f a) := by rw [hSub.node_eq]; exact hnd
    obtain ⟨σ', T, P, D, ta, hag, hres, hFInf, hWh, hpi, hDom, hAInf, hconv, hinst⟩ :=
      derives_inferFull_app_inv hInf hnd (hsf.not_lam hhL)
    have hσ'B : σ'.Below kd := cEnvBelow_of_restricts hres hσB
    have hσ'id : σ'.noSubst = true := by change σ'.substOpt.isNone = true; rw [hres.1]; exact hσid
    have hσ'id₀ : (maskEnv W₀ S F σ').noSubst = true := by rw [maskEnv_noSubst]; exact hσ'id
    have hσ'C : CleanEnvFor W₀ S F e σ' := cleanEnvFor_restricts hres hσC
    have hσ'Rep : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ') L.ps L.hnodup len Level.param sub
        (fun i => ¬ Avoids W₀ e i) :=
      cEnvRepOn_of_agree_restricts (maskEnv_agree hSub.node_eq hag) (maskEnv_restricts hres) hσRep
    have haC : CleanTerm W₀ S F a := hargs a (List.mem_append_right _ (List.mem_singleton_self a))
    have haσC : CleanEnvFor W₀ S F a σ' := cleanEnvFor_appR hnd₀ hσ'C
    obtain ⟨H, xs₀, R₀, hPh, hden₀, hPA, cT, hTB, hTRep, uR, hRsort⟩ :=
      ih hFInf hσ'B hσ'id (cleanEnvFor_appL hnd₀ hσ'C)
        (fun x hx => hargs x (List.mem_append_left _ hx))
        (hσ'Rep.mono (fun _ hi hav => hi (avoids_app_left' hnd₀ hav)))
    -- whnf of the head type to a Π
    obtain ⟨cP, hWh₀⟩ := derives_strengthen_stage1 hSub hKnown hWh hLocSub cT
    have ihW : MotiveWhnf W₀ g Δ₀ (maskVal W₀ S F T) (maskVal W₀ S F P) := derives_sound hkm hWh₀
    have hLW : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.whnf (maskVal W₀ S F T) (maskVal W₀ S F P))) L :=
      hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => cValNames_maskVal_clean cT h)
    obtain ⟨hPB, P', hPRep, hRP⟩ := ihW.2 L hLW kd Γ ρ R₀ hΓ hρ hloc.2 hTB hTRep ⟨_, hRsort⟩
    have hRP' := hRP _ hRsort
    obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
      cases P <;> simp [IsPi] at hpi <;> simp only [maskVal] at hPRep <;> cases hPRep <;> exact ⟨_, _, rfl⟩
    have ⟨⟨uD₀, hD₀Ty⟩, ⟨uB₀, hB₀Ty⟩⟩ := Defeq.forallE_inv hRP'.right
    -- the domain
    obtain ⟨cD, hDom₀⟩ := derives_strengthen_stage1 hSub hKnown hDom hLocSub cP
    have ihD : MotiveDom W₀ g Δ₀ (maskVal W₀ S F P) (maskVal W₀ S F D) := derives_sound hkm hDom₀
    have hLD : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.dom (maskVal W₀ S F P) (maskVal W₀ S F D))) L :=
      hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => cValNames_maskVal_clean cP h)
    obtain ⟨hDB, D', hDRep, hDEq⟩ := ihD.2.1 L hLD kd Γ ρ D₀ B₀ hΓ hρ hloc.2 hPB (.inl hPRep) ⟨uD₀, hD₀Ty⟩
    have hDEq' := hDEq uD₀ hD₀Ty
    -- the argument
    have hσA : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ') L.ps L.hnodup len Level.param sub
        (fun i => ¬ Avoids W₀ a i) :=
      hσ'Rep.mono (fun _ hi hav => hi (avoids_app_right' hnd₀ hav))
    have hNamesA : ∀ c, CEnvNames W₀.node (maskEnv W₀ S F σ') c ∨ CTermNames W₀.node a c → S c = false :=
      fun c hc => hc.elim cEnvNames_maskEnv_clean (haC.1 c)
    obtain ⟨cta, hAInf₀⟩ := derives_strengthen_stage1 hSub hKnown hAInf hLocSub ⟨haσC, haC⟩
    have ihA : MotiveInferFull W₀ g Δ₀ (maskEnv W₀ S F σ') a (maskVal W₀ S F ta) := derives_sound hkm hAInf₀
    have hLA : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀
        (.infer .full (maskEnv W₀ S F σ') a (maskVal W₀ S F ta))) L :=
      hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => hNamesA c h)
    obtain ⟨htaB, a', ta', haDen, hapt, htaRep, haTy, haAlt⟩ :=
      ihA.2 hu L hLA hLps hLu kd Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc ((mask_below).2.2 hσ'B) hσ'id₀ hfm hσA
    obtain ⟨uTa, htaSort⟩ := haTy.regular
    have hDtaEq : L.E[Γ] ⊢ D' ≡ ta' : .sort uD₀ := by
      rcases hconv with hc | hc
      · obtain ⟨_, hc₀⟩ := derives_strengthen_stage1 hSub hKnown hc hLocSub ⟨cD, cta⟩
        have ihC : MotiveConv W₀ g Δ₀ (maskVal W₀ S F D) (maskVal W₀ S F ta) := derives_sound hkm hc₀
        have hLC : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.conv (maskVal W₀ S F D) (maskVal W₀ S F ta))) L :=
          hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => h.elim (cValNames_maskVal_clean cD)
            (cValNames_maskVal_clean cta))
        exact ihC L hLC kd Γ ρ D' ta' (.sort uD₀) (.sort uTa) hΓ hρ hloc.2 hDB htaB hDRep htaRep hDEq'.right htaSort
      · obtain ⟨_, hc₀⟩ := derives_strengthen_stage1 hSub hKnown hc hLocSub ⟨cta, cD⟩
        have ihC : MotiveConv W₀ g Δ₀ (maskVal W₀ S F ta) (maskVal W₀ S F D) := derives_sound hkm hc₀
        have hLC : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.conv (maskVal W₀ S F ta) (maskVal W₀ S F D))) L :=
          hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => h.elim (cValNames_maskVal_clean cta)
            (cValNames_maskVal_clean cD))
        have hsym := ihC L hLC kd Γ ρ ta' D' (.sort uTa) (.sort uD₀) hΓ hρ hloc.2 htaB hDB htaRep hDRep htaSort
          hDEq'.right
        exact Defeq.retype L.hE hΓ hsym.symm hDEq'.right
    have haD₀ : L.E[Γ] ⊢ a'.subst sub : D₀ := Defeq.defeqDF (hDEq'.trans hDtaEq).symm haTy
    -- the codomain instantiated at the argument
    have hstep : ∃ R : Expr L.ζ L.ps.length n, CleanVal W₀ S F τ ∧ (maskVal W₀ S F τ).Below kd ∧
        RepC W₀ L Γ ρ (maskVal W₀ S F τ) R ∧ L.E[Γ] ⊢ B₀.inst (a'.subst sub) ≡ R : .sort uB₀ := by
      rcases hinst with ⟨A, hEv, hIn⟩ | ⟨hAv, hIn⟩
      · obtain ⟨cA, hEv₀⟩ := derives_strengthen_stage1 hSub hKnown hEv hLocSub ⟨haσC, haC⟩
        have ihE : MotiveEval W₀ g Δ₀ (maskEnv W₀ S F σ') a (maskVal W₀ S F A) := derives_sound hkm hEv₀
        have hLE : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀
            (.eval (maskEnv W₀ S F σ') a (maskVal W₀ S F A))) L :=
          hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => hNamesA c h)
        have haD₀' : L.E[Γ] ⊢ (a'{Level.param (ℓ := L.ps.length)}).subst sub : D₀ := by simpa using haD₀
        obtain ⟨hAB, A', hARep, haAEq⟩ :=
          ihE.2 L hLE kd Γ ρ L.ps L.hnodup len Ξ φ Level.param sub a' hΓ hρ hloc.2 ((mask_below).2.2 hσ'B)
            hfm.1 hσA haDen hapt ⟨D₀, haD₀'⟩
        have haAEq' : L.E[Γ] ⊢ a'.subst sub ≡ A' : D₀ := by simpa using haAEq D₀ haD₀'
        obtain ⟨cτ, hIn₀⟩ := derives_strengthen_stage1 hSub hKnown hIn hLocSub ⟨cP, cA⟩
        have ihI : MotiveInst W₀ g Δ₀ (maskVal W₀ S F P) (maskVal W₀ S F A) (maskVal W₀ S F τ) :=
          derives_sound hkm hIn₀
        have hLI : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀
            (.inst (maskVal W₀ S F P) (maskVal W₀ S F A) (maskVal W₀ S F τ))) L :=
          hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => h.elim (cValNames_maskVal_clean cP)
            (cValNames_maskVal_clean cA))
        obtain ⟨hτB, R, hRRep, hBR⟩ :=
          (ihI.2 L hLI kd Γ ρ D₀ B₀ uR hΓ hρ hloc.2 hPB hAB hPRep hRP'.right).1 A' haAEq'.right (.inl hARep)
        have hinstEq : L.E[Γ] ⊢ B₀.inst (a'.subst sub) ≡ B₀.inst A' : .sort uB₀ := hB₀Ty.inst_congr haAEq'
        exact ⟨R, cτ, hτB, hRRep, hinstEq.trans (hBR _ hinstEq.right)⟩
      · obtain ⟨cτ, hIn₀⟩ := derives_strengthen_stage1 hSub hKnown hIn hLocSub ⟨cP, trivial⟩
        have ihI : MotiveInst W₀ g Δ₀ (maskVal W₀ S F P) .unused (maskVal W₀ S F τ) := derives_sound hkm hIn₀
        have hLI : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀
            (.inst (maskVal W₀ S F P) .unused (maskVal W₀ S F τ))) L :=
          hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => h.elim (cValNames_maskVal_clean cP)
            (fun h' => by cases h'))
        obtain ⟨hτB, R, hRRep, hBR⟩ :=
          (ihI.2 L hLI kd Γ ρ D₀ B₀ uR hΓ hρ hloc.2 hPB .unused hPRep hRP'.right).1 (a'.subst sub) haD₀
            (.inr ⟨rfl, piAvoids_mask_world_eq hSub.node_eq hAv⟩)
        exact ⟨R, cτ, hτB, hRRep, hBR _ (hB₀Ty.inst_congr haD₀)⟩
    obtain ⟨R, cτ, hτB, hRRep, hBR⟩ := hstep
    refine ⟨H, xs₀ ++ [a'], R, hPh, forall₂_snoc_rigid hden₀ ⟨haDen, fun a₂ h₂ => ⟨_, haAlt a₂ h₂⟩⟩, ?_, cτ, hτB, hRRep,
      ⟨_, hBR.right⟩⟩
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact hPA.snoc (TypeEq.ofDefEq hRP') haD₀ (TypeEq.ofDefEq hBR)


theorem PiApps.nil_inv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {H R : Expr ζ ℓ n}
    (h : PiApps E Γ H List.nil R) : R = H := by
  generalize hl : ([] : List (Expr ζ ℓ n)) = l at h
  cases h with
  | nil => rfl
  | snoc => simp at hl

theorem PiApps.snoc_inv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {H R' x : Expr ζ ℓ n}
    {xs : List (Expr ζ ℓ n)} (h : PiApps E Γ H (xs ++ [x]) R') :
    ∃ (R D : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)), PiApps E Γ H xs R ∧ (E[Γ] ⊢ R ≡ .forallE D B typ) ∧
      (E[Γ] ⊢ x : D) ∧ (E[Γ] ⊢ B.inst x ≡ R' typ) := by
  generalize hl : xs ++ [x] = l at h
  cases h with
  | nil => simp at hl
  | snoc hpa hR hx hB =>
    obtain ⟨rfl, h2⟩ := List.append_inj' hl rfl
    injection h2 with h3
    subst h3
    exact ⟨_, _, _, hpa, hR, hx, hB⟩

private theorem ctx_le {ζ : Sigs} {ℓ : Nat} : ∀ {a b : Nat}, Metalean.Ctx ζ ℓ a b → a ≤ b
  | _, _, .nil => Nat.le_refl _
  | _, _, .snoc Δ _ => Nat.le_succ_of_le (ctx_le Δ)

/-- The arguments `xs` instantiate the telescope `Δ` from the substitution `ps`, each argument typed at its
domain under the earlier ones, with final substitution `σ`. -/
inductive TeleInst {ζ : Sigs} {ℓ n a : Nat} (E : Env ζ) (Γ : Metalean.Ctx ζ ℓ 0 n) (ps : Subst ζ ℓ a n) :
    {b : Nat} → Metalean.Ctx ζ ℓ a b → List (Expr ζ ℓ n) → Subst ζ ℓ b n → Prop
  | nil : TeleInst E Γ ps .nil List.nil ps
  | snoc {b : Nat} {Δ : Metalean.Ctx ζ ℓ a b} {xs : List (Expr ζ ℓ n)} {σ : Subst ζ ℓ b n} {t : Expr ζ ℓ b}
      {x : Expr ζ ℓ n} :
      TeleInst E Γ ps Δ xs σ → (E[Γ] ⊢ x : t.subst σ) → TeleInst E Γ ps (Δ.snoc t) (xs ++ [x]) (σ.extend x)

/-- Applying a type equal to the Π over a telescope `Δ` instantiated at `ps` to xs many arguments xs `Δ` has
binders: the arguments instantiate `Δ`, and the result type is the body under the arguments. -/
theorem PiApps.tele {ζ : Sigs} {E : Env ζ} {ℓ n a : Nat} (hE : EnvWF E) {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {H : Expr ζ ℓ n} (ps : Subst ζ ℓ a n) :
    ∀ {b : Nat} (Δ : Metalean.Ctx ζ ℓ a b) (T : Expr ζ ℓ b) {xs : List (Expr ζ ℓ n)} {R : Expr ζ ℓ n},
      PiApps E Γ H xs R → xs.length + a = b → (E[Γ] ⊢ H ≡ (Δ.pi T).subst ps typ) →
      ∃ σ, TeleInst E Γ ps Δ xs σ ∧ (E[Γ] ⊢ R ≡ T.subst σ typ)
  | _, .nil, T, xs, R, hpa, hlen, hH => by
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hpa.nil_inv]
    exact ⟨ps, .nil, hH⟩
  | _, .snoc Δ t, T, xs, R, hpa, hlen, hH => by
    have hab := ctx_le Δ
    rcases List.eq_nil_or_concat xs with rfl | ⟨xs₀, x, rfl⟩
    · simp at hlen; omega
    rw [List.concat_eq_append] at hpa
    obtain ⟨R₀, D, B, hpa₀, hR₀, hx, hBR⟩ := hpa.snoc_inv
    obtain ⟨σ, hti, hR₀σ⟩ := PiApps.tele hE hΓ ps Δ (.forallE t T) hpa₀
      (by simp [List.concat_eq_append] at hlen; omega) hH
    have hpi : E[Γ] ⊢ .forallE D B ≡ .forallE (t.subst σ) (T.subst σ.lift) typ := hR₀.symm.trans hR₀σ
    obtain ⟨hDt, hBT⟩ := TypeEq.forallE_inj hE hΓ hpi
    have hx' : E[Γ] ⊢ x : t.subst σ := hDt.conv hx
    refine ⟨σ.extend x, by rw [List.concat_eq_append]; exact .snoc hti hx', ?_⟩
    have h1 := TypeEq.instCongr hΓ hx hBT
    rw [Expr.inst_subst_lift] at h1
    exact hBR.symm.trans h1

/-- An instantiation of an appended telescope splits into the instantiations of its two parts. -/
theorem TeleInst.append {ζ : Sigs} {E : Env ζ} {ℓ n a b : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {ps : Subst ζ ℓ a n}
    (Δ₁ : Metalean.Ctx ζ ℓ a b) :
    ∀ {c : Nat} (Δ₂ : Metalean.Ctx ζ ℓ b c) {xs : List (Expr ζ ℓ n)} {σ : Subst ζ ℓ c n},
      TeleInst E Γ ps (Δ₁ ++ Δ₂) xs σ →
      ∃ (xs₁ xs₂ : List (Expr ζ ℓ n)) (σ₁ : Subst ζ ℓ b n), xs = xs₁ ++ xs₂ ∧
        TeleInst E Γ ps Δ₁ xs₁ σ₁ ∧ TeleInst E Γ σ₁ Δ₂ xs₂ σ
  | _, .nil, xs, σ, h => ⟨xs, [], σ, by simp, h, .nil⟩
  | _, .snoc Δ₂ t, xs, σ, h => by
    change TeleInst E Γ ps ((Δ₁ ++ Δ₂).snoc t) xs σ at h
    cases h with
    | snoc hti hx =>
      obtain ⟨xs₁, xs₂, σ₁, rfl, h₁, h₂⟩ := TeleInst.append Δ₁ Δ₂ hti
      exact ⟨xs₁, xs₂ ++ [_], σ₁, by simp, h₁, .snoc h₂ hx⟩

theorem TeleInst.length {ζ : Sigs} {E : Env ζ} {ℓ n a : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {ps : Subst ζ ℓ a n}
    {b : Nat} {Δ : Metalean.Ctx ζ ℓ a b} {xs : List (Expr ζ ℓ n)} {σ : Subst ζ ℓ b n}
    (h : TeleInst E Γ ps Δ xs σ) : xs.length + a = b := by
  induction h with
  | nil => simp
  | snoc _ _ ih => simp; omega

/-- A Π application splits at any point of its argument list. -/
theorem PiApps.split {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {H : Expr ζ ℓ n}
    (xs₁ : List (Expr ζ ℓ n)) :
    ∀ (xs₂ : List (Expr ζ ℓ n)) {R : Expr ζ ℓ n}, PiApps E Γ H (xs₁ ++ xs₂) R →
      ∃ R₁, PiApps E Γ H xs₁ R₁ ∧ PiApps E Γ R₁ xs₂ R := by
  intro xs₂
  induction xs₂ using List.reverseRecOn with
  | nil => intro R h; exact ⟨R, by simpa using h, .nil⟩
  | append_singleton ys y ih =>
    intro R h
    rw [← List.append_assoc] at h
    obtain ⟨R₀, D, B, h₀, hR, hy, hB⟩ := h.snoc_inv
    obtain ⟨R₁, h₁, h₂⟩ := ih h₀
    exact ⟨R₁, h₁, .snoc h₂ hR hy hB⟩

/-- `PiApps.tele` for a telescope over a prefix context, with the arguments as a function. -/
theorem PiApps.teleFin {ζ : Sigs} {E : Env ζ} {ℓ n a : Nat} (hE : EnvWF E) {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {H : Expr ζ ℓ n} (ps : Subst ζ ℓ a n) {k : Nat} (X : Metalean.Ctx ζ ℓ a (a + k)) :
    ∀ (T : Expr ζ ℓ (a + k)) {xs : List (Expr ζ ℓ n)} {R : Expr ζ ℓ n},
      PiApps E Γ H xs R → xs.length = k → (E[Γ] ⊢ H ≡ (X.pi T).subst ps typ) →
      ∃ xsF : Fin k → Expr ζ ℓ n, (∀ (i : Fin k) (hi : i.val < xs.length), xsF i = xs[i.val]) ∧
        (∀ p : Fin k, E[Γ] ⊢ xsF p : (X.entry (p := a + p.val) (by omega) (by omega)).subst
          (Fin.append ps fun previous : Fin p.val => xsF (previous.castLE p.isLt.le))) ∧
        (E[Γ] ⊢ R ≡ T.subst (Fin.append ps xsF) typ) := by
  induction X using Tele.addInduction with
  | nil =>
    intro T xs R hpa hlen hH
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hpa.nil_inv]
    exact ⟨Fin.elim0, fun i => i.elim0, fun p => p.elim0, by simpa using hH⟩
  | snoc k X t ih =>
    intro T xs R hpa hlen hH
    have hne : xs ≠ [] := fun h => by subst h; simp at hlen
    obtain ⟨xs₀, x, rfl⟩ : ∃ xs₀ x, xs = xs₀ ++ [x] :=
      ⟨xs.dropLast, xs.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨R₀, D, B, hpa₀, hR₀, hx, hBR⟩ := hpa.snoc_inv
    obtain ⟨xsF₀, hxs₀, hty₀, hR₀σ⟩ := ih (.forallE t T) hpa₀ (by simpa using hlen) hH
    have hpi : E[Γ] ⊢ .forallE D B ≡ .forallE (t.subst (Fin.append ps xsF₀))
        (T.subst (Subst.lift (Fin.append ps xsF₀))) typ := hR₀.symm.trans hR₀σ
    obtain ⟨hDt, hBT⟩ := TypeEq.forallE_inj hE hΓ hpi
    have hx' : E[Γ] ⊢ x : t.subst (Fin.append ps xsF₀) := hDt.conv hx
    have hext : Subst.extend (Fin.append ps xsF₀) x = Fin.append ps (Fin.snoc xsF₀ x) := by
      simp [Subst.extend, ← Fin.append_snoc]
    refine ⟨Fin.snoc xsF₀ x, fun i hi => ?_, fun p => ?_, ?_⟩
    · cases i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.val_last]
        have hl : xs₀.length = k := by simpa using hlen
        rw [List.getElem_append_right (by omega)]
        simp [hl]
      | cast i =>
        simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        have hl : xs₀.length = k := by simpa using hlen
        rw [List.getElem_append_left (by omega)]
        exact hxs₀ i (by omega)
    · cases p using Fin.lastCases with
      | last =>
        have hfun : (fun previous : Fin (Fin.last k).val =>
            (Fin.snoc xsF₀ x : Fin (k + 1) → Expr ζ ℓ n) (previous.castLE (Fin.last k).isLt.le)) = xsF₀ := by
          funext q
          have : q.castLE (Fin.last k).isLt.le = (q.castSucc : Fin (k + 1)) := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        rw [hfun, Fin.snoc_last]
        simpa using hx'
      | cast p =>
        have hfun : (fun previous : Fin p.castSucc.val =>
            (Fin.snoc xsF₀ x : Fin (k + 1) → Expr ζ ℓ n) (previous.castLE p.castSucc.isLt.le)) =
            fun previous : Fin p.val => xsF₀ (previous.castLE p.isLt.le) := by
          funext q
          have : q.castLE p.castSucc.isLt.le = ((q.castLE p.isLt.le).castSucc : Fin (k + 1)) := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        rw [hfun, Fin.snoc_castSucc]
        simpa using hty₀ p
    · have h1 := TypeEq.instCongr hΓ hx hBT
      rw [Expr.inst_subst_lift, hext] at h1
      exact hBR.symm.trans h1

/-- Arguments that each equal the corresponding variable instantiate a closed telescope by those variables. -/
theorem TeleInst.vars {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} (hE : EnvWF E) {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ps : Subst ζ ℓ 0 n} :
    ∀ {b : Nat} {Δ : Metalean.Ctx ζ ℓ 0 b} {xs : List (Expr ζ ℓ n)} {σ : Subst ζ ℓ b n} (hb : b ≤ n),
      TeleInst E Γ ps Δ xs σ →
      (∀ (j : Nat) (hj : j < xs.length) (hjn : j < n), ∃ T, E[Γ] ⊢ xs[j] ≡ .var ⟨j, hjn⟩ : T) →
      E[Γ] ⊢ σ ≡ (fun v : Var b => .var (v.castLE hb)) ⊣ Δ := by
  intro b Δ xs σ hb h hxy
  induction h with
  | nil => exact SubstEq.nil
  | @snoc b Δ xs₀ σ t x hti hx ih =>
    have hlen := hti.length
    have ih' := ih (by omega) fun j hj hjn => by
      obtain ⟨T, hT⟩ := hxy j (by simp; omega) hjn
      exact ⟨T, by rw [List.getElem_append_left hj] at hT; exact hT⟩
    obtain ⟨T, hT⟩ := hxy xs₀.length (by simp) (by omega)
    rw [List.getElem_append_right (Nat.le_refl _)] at hT
    simp only [Nat.sub_self, List.getElem_cons_zero] at hT
    have hlen' : xs₀.length = b := by omega
    subst hlen'
    have hxv : E[Γ] ⊢ x ≡ .var ⟨xs₀.length, by omega⟩ : t.subst σ := Defeq.retype hE hΓ hT hx
    have h2 := SubstEq.extend hxv ih'
    have hfun : (Subst.extend (fun v : Var xs₀.length => (Expr.var (v.castLE (by omega)) : Expr ζ ℓ n))
        (.var ⟨xs₀.length, by omega⟩)) = fun v : Var (xs₀.length + 1) => .var (v.castLE hb) := by
      funext v
      cases v using Fin.lastCases with
      | last => simp [Subst.extend_last]; rfl
      | cast v => simp [Subst.extend_castSucc]
    rw [hfun] at h2
    simpa using h2

/-- Arguments of a telescope `X` over `Γ₀`, typed under the substitution `σ₁`, stay typed after replacing each by
an equal argument and `σ₁` by an equal substitution `σ₂`. -/
theorem teleArgs_congr {ζ : Sigs} {E : Env ζ} {ℓ n a : Nat} (hE : EnvWF E) {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {Γ₀ : Metalean.Ctx ζ ℓ 0 a} (hΓ₀ : E[Γ₀] ⊢ ok) {P : Level ℓ → Prop}
    {σ₁ σ₂ : Subst ζ ℓ a n} (hσ : E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀) {k : Nat} (X : Metalean.Ctx ζ ℓ a (a + k)) :
    TeleWF E P Γ₀ X → ∀ (xs ys : Fin k → Expr ζ ℓ n),
      (∀ p : Fin k, E[Γ] ⊢ xs p : (X.entry (p := a + p.val) (by omega) (by omega)).subst
        (Fin.append σ₁ fun previous : Fin p.val => xs (previous.castLE p.isLt.le))) →
      (∀ p : Fin k, ∃ T, E[Γ] ⊢ xs p ≡ ys p : T) →
      ∀ p : Fin k, E[Γ] ⊢ ys p : (X.entry (p := a + p.val) (by omega) (by omega)).subst
        (Fin.append σ₂ fun previous : Fin p.val => ys (previous.castLE p.isLt.le)) := by
  induction X using Tele.addInduction with
  | nil => intro _ _ _ _ _ p; exact p.elim0
  | snoc k X t ih =>
    intro hX xs ys hxs hxy
    have .snoc hX' ⟨u, _, ht⟩ := hX
    have hX'' : TeleWF E P Γ₀ X := hX'
    have hxs' : ∀ p : Fin k, E[Γ] ⊢ xs p.castSucc : (Metalean.Ctx.entry X (p := a + p.val) (by omega) (by omega)).subst
        (Fin.append σ₁ fun previous : Fin p.val => xs (previous.castLE p.castSucc.isLt.le)) := fun p => by
      simpa using hxs p.castSucc
    have hpre := ih hX'' (fun p => xs p.castSucc) (fun p => ys p.castSucc)
      (fun p => by simpa using hxs' p) (fun p => hxy p.castSucc)
    have hfam := SubstEq.extendFamily (xs₁ := fun p => xs p.castSucc) (xs₂ := fun p => ys p.castSucc) hX'' hσ
      fun p => by
        obtain ⟨T, hT⟩ := hxy p.castSucc
        exact Defeq.retype hE hΓ hT (by simpa using hxs' p)
    have hΓ₀X : E[Γ₀ ++ X] ⊢ ok := TeleWF.appendCtxWF hX'' hΓ₀
    have htEq := Defeq.substitution_congr hΓ₀X hfam ht
    intro p
    cases p using Fin.lastCases with
    | last =>
      have hfx : (fun previous : Fin (Fin.last k).val => xs (previous.castLE (Fin.last k).isLt.le)) =
          fun p : Fin k => xs p.castSucc := by
        funext q; exact congrArg xs (Fin.ext rfl)
      have hxl := hxs (Fin.last k)
      rw [hfx] at hxl
      simp only [Fin.val_last] at hxl
      have hxl' : E[Γ] ⊢ xs (Fin.last k) : t.subst (Fin.append σ₁ fun p : Fin k => xs p.castSucc) := by
        simpa using hxl
      obtain ⟨T, hT⟩ := hxy (Fin.last k)
      have hyl := (TypeEq.ofDefEq htEq).conv (Defeq.retype hE hΓ hT hxl').right
      have hfy : (fun previous : Fin (Fin.last k).val => ys (previous.castLE (Fin.last k).isLt.le)) =
          fun p : Fin k => ys p.castSucc := by
        funext q; exact congrArg ys (Fin.ext rfl)
      rw [hfy]
      simpa using hyl
    | cast p =>
      have hfun : (fun previous : Fin p.castSucc.val => ys (previous.castLE p.castSucc.isLt.le)) =
          fun previous : Fin p.val => ys ((previous.castLE p.isLt.le).castSucc) := by
        funext q; exact congrArg ys (Fin.ext rfl)
      rw [hfun]
      simpa using hpre p

/-- A type equal to the Π over a parameter telescope `P` followed by an index telescope `X`, applied to
arguments equal to the parameter variables and then to the indices' arguments, types each index argument
`ys p` at the `p`-th index type instantiated at the parameter variables and the earlier `ys`. -/
theorem idxArgs_of_piApps {ζ : Sigs} {E : Env ζ} {ℓ n np k : Nat} (hE : EnvWF E) {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {H : Expr ζ ℓ n} {Q₁ Q₂ : Level ℓ → Prop} (P : Metalean.Ctx ζ ℓ 0 np)
    (X : Metalean.Ctx ζ ℓ np (np + k)) (T : Expr ζ ℓ (np + k))
    (hP : TeleWF E Q₁ .nil P) (hX : TeleWF E Q₂ P X)
    (hH : E[Γ] ⊢ H ≡ (Metalean.Ctx.pi T (P ++ X)).subst Fin.elim0 typ)
    {xs₁ xs₂ : List (Expr ζ ℓ n)} {R : Expr ζ ℓ n} (hpa : PiApps E Γ H (xs₁ ++ xs₂) R)
    (h₁ : xs₁.length = np) (h₂ : xs₂.length = k) (hnp : np ≤ n)
    (hvars : ∀ (j : Nat) (hj : j < xs₁.length) (hjn : j < n), ∃ T, E[Γ] ⊢ xs₁[j] ≡ .var ⟨j, hjn⟩ : T)
    (ys : Fin k → Expr ζ ℓ n) (hys : ∀ (i : Fin k) (hi : i.val < xs₂.length), ∃ T, E[Γ] ⊢ xs₂[i.val] ≡ ys i : T) :
    ∀ p : Fin k, E[Γ] ⊢ ys p : (X.entry (p := np + p.val) (by omega) (by omega)).subst
      (Fin.append (fun v : Var np => .var (v.castLE hnp)) fun previous : Fin p.val => ys (previous.castLE p.isLt.le)) := by
  obtain ⟨R₁, hpa₁, hpa₂⟩ := hpa.split xs₁ xs₂
  have hpi : Metalean.Ctx.pi T (P ++ X) = Metalean.Ctx.pi (Metalean.Ctx.pi T X) P := Tele.foldr_append _ _ _ _
  rw [hpi] at hH
  obtain ⟨σP, hti, hR₁⟩ := PiApps.tele hE hΓ Fin.elim0 P (Metalean.Ctx.pi T X) hpa₁ (by omega) hH
  have hσP := TeleInst.vars hE hΓ hnp hti hvars
  obtain ⟨xsF, hxsF, htyF, -⟩ := PiApps.teleFin hE hΓ σP X T hpa₂ h₂ hR₁
  have hPok : E[P] ⊢ ok := by
    have h := TeleWF.appendCtxWF hP Tele.Forall.nil
    rwa [Tele.nil_append] at h
  exact teleArgs_congr hE hΓ hPok hσP X hX xsF ys htyF fun p => by
    obtain ⟨T', hT'⟩ := hys p (by omega)
    exact ⟨T', by rw [hxsF p (by omega)]; exact hT'⟩

/-- The body of a raw term after peeling `k` Π binders. -/
def rawPiPeel : RawTerm → Nat → Option RawTerm
  | r, 0 => some r
  | .pi _ b, k + 1 => rawPiPeel b k
  | _, _ + 1 => none

theorem rawPiPeel_succ {a b : RawTerm} : ∀ {k : Nat} {r : RawTerm},
    rawPiPeel r k = some (.pi a b) → rawPiPeel r (k + 1) = some b := by
  intro k
  induction k with
  | zero =>
    intro r h
    simp only [rawPiPeel, Option.some.injEq] at h
    subst h
    simp [rawPiPeel]
  | succ k ih =>
    intro r h
    cases r <;> simp [rawPiPeel] at h ⊢
    exact ih h

/-- A Π telescope of an inference, every binder kept: along `k` peels of the raw reading of `e`, each domain
strengthens into the world `W₀` with `S` masked (its cleanliness from `hClean`), reads in the frame and extends
it (`hKeep` advances the motive `Q`, also told the binder's sort split). The walk reaches the telescope's body
with its inference in the final frame. -/
theorem rigidPis_walk {W₀ W : World} {S : U32 → Bool} {F : Nat → Prop} {g : GenContextC} {Δ Δ₀ : Ctx}
    (hSub : WorldSubClosed W₀ W S) (hKnown : KnownClean W₀ S) (hLocSub : LocalsSubClosed W₀ S F Δ₀ Δ)
    (hkm : GenKnownMatch W₀ g) (hu : Δ₀.unsafe_ = false) (L : LogicalWorld)
    (hL : WorldAgreesC W₀ g (fun c => S c = false) L) (hLps : L.ps = Δ₀.params) (hLu : L.unsafe_ = false)
    (hCtx : ∀ c, CCtxNames W₀.node Δ₀ c → S c = false)
    {nodes : Nat → Option expr_ast.Node} (hnd : ∀ u : U32, W.node u = nodes u.val)
    (Q : Nat → U32 → CVal → (n len : Nat) → Metalean.Ctx L.ζ L.ps.length 0 n →
      Leap.EndStatement.LocalContext L.ζ L.ps.length len n → (U32 → Option (Var len)) → Subst L.ζ L.ps.length len n → Prop)
    (hClean : ∀ (j : Nat) (e a b : U32) (τ : CVal) {n len : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len)) (sub : Subst L.ζ L.ps.length len n),
      nodes e.val = some (.Pi a b) → Q j e τ n len Γ Ξ φ sub → CtxEquiv L.E Ξ.toCtx Γ →
      SubstEquiv L.E Γ sub Ξ.letSubst → CleanTerm W₀ S F a)
    (hKeep : ∀ (j : Nat) (e a b : U32) (τ bt : CVal) (u₁ u₂ : Lvl) {n len : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n)
      (φ : U32 → Option (Var len)) (sub : Subst L.ζ L.ps.length len n)
      (d' : Expr L.ζ L.ps.length len) (D' : Expr L.ζ L.ps.length n) (lv : Level L.ps.length),
      nodes e.val = some (.Pi a b) → Q j e τ n len Γ Ξ φ sub → CtxEquiv L.E Ξ.toCtx Γ →
      SubstEquiv L.E Γ sub Ξ.letSubst → τ = .sort (u₁.imax u₂) →
      Derives W Δ (.whnf bt (.sort u₂)) → (L.E[Γ] ⊢ ok) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ a d' → LvlDenotes L.ps u₁ lv →
      (L.E[Γ] ⊢ d'.subst sub : .sort lv) → (L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort lv) →
      (∀ d₂ : Expr L.ζ L.ps.length len, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ a d₂ →
        L.E[Γ] ⊢ d'.subst sub ≡ d₂.subst sub : .sort lv) →
      Q (j + 1) b bt (n + 1) (len + 1) (Γ.snoc D') (Ξ.snocVar d') (liftFree φ) sub.lift) :
    ∀ (k : Nat) (e : U32) (r rb : RawTerm), RawTermDenotes nodes e r → rawPiPeel r k = some rb →
    ∀ (j : Nat) (σ : CEnv) (τ : CVal) {n len : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
      (ρ : VarMap L.ζ L.ps.length n) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length len n) (φ : U32 → Option (Var len))
      (sub : Subst L.ζ L.ps.length len n),
      Q j e τ n len Γ Ξ φ sub → Derives W Δ (.infer .full σ e τ) → (∃ kd, σ.Below kd) → CleanEnvFor W₀ S F e σ →
      (L.E[Γ] ⊢ ok) → CtxEquiv L.E Ξ.toCtx Γ → SubstEquiv L.E Γ sub Ξ.letSubst →
      LocalsOK W₀ L Γ ρ Δ₀.locals → σ.noSubst = true → FreeMapAgrees ρ.loc φ sub →
      CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ) L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W₀ e i) →
      ∃ (eF : U32) (σF : CEnv) (τF : CVal) (nF lenF : Nat) (ΓF : Metalean.Ctx L.ζ L.ps.length 0 nF)
        (ρF : VarMap L.ζ L.ps.length nF) (ΞF : Leap.EndStatement.LocalContext L.ζ L.ps.length lenF nF)
        (φF : U32 → Option (Var lenF)) (subF : Subst L.ζ L.ps.length lenF nF),
        RawTermDenotes nodes eF rb ∧ Q (j + k) eF τF nF lenF ΓF ΞF φF subF ∧
        Derives W Δ (.infer .full σF eF τF) ∧ (∃ kd, σF.Below kd) ∧ CleanEnvFor W₀ S F eF σF ∧
        (L.E[ΓF] ⊢ ok) ∧ CtxEquiv L.E ΞF.toCtx ΓF ∧ SubstEquiv L.E ΓF subF ΞF.letSubst ∧
        LocalsOK W₀ L ΓF ρF Δ₀.locals ∧ σF.noSubst = true ∧ FreeMapAgrees ρF.loc φF subF ∧
        CEnvRepOn W₀ L ΓF ρF (maskEnv W₀ S F σF) L.ps L.hnodup lenF Level.param subF
          (fun i => ¬ Avoids W₀ eF i) := by
  intro k
  induction k with
  | zero =>
    intro e r rb hr hpeel j σ τ n len Γ ρ Ξ φ sub hQ hInf hσB hσC hΓ hctx hsubEq hloc hσid hfm hσRep
    simp only [rawPiPeel, Option.some.injEq] at hpeel
    subst hpeel
    exact ⟨e, σ, τ, n, len, Γ, ρ, Ξ, φ, sub, hr, by simpa using hQ, hInf, hσB, hσC, hΓ, hctx, hsubEq, hloc, hσid,
      hfm, hσRep⟩
  | succ k ih =>
    intro e r rb hr hpeel j σ τ n len Γ ρ Ξ φ sub hQ hInf _ hσC hΓ hctx hsubEq hloc hσid hfm hσRep
    obtain ⟨ra, rb', rfl, hpeel'⟩ : ∃ ra rb', r = .pi ra rb' ∧ rawPiPeel rb' k = some rb := by
      cases r <;> simp [rawPiPeel] at hpeel
      exact ⟨_, _, rfl, hpeel⟩
    obtain ⟨a, b, hc, _, hrb⟩ : ∃ a b, nodes e.val = some (.Pi a b) ∧ RawTermDenotes nodes a ra ∧
        RawTermDenotes nodes b rb' := by
      cases hr with
      | pi hc ha hb => exact ⟨_, _, hc, ha, hb⟩
    have hndW : W.node e = some (.Pi a b) := by rw [hnd]; exact hc
    have hndW₀ : W₀.node e = some (.Pi a b) := by rw [hSub.node_eq]; exact hndW
    have hac := hClean j e a b τ Γ Ξ φ sub hc hQ hctx hsubEq
    obtain ⟨σ', kk, d, bt, u₁, u₂, d', D', lv, ρ', _, hres, cd, hBodyInf, hBtWh, hτ, hdDen, _, hlv, hdTy, hDEq,
        hdAlt, hΓD', hctx', hsubEq', hloc', hfm', hpush, hBnext⟩ :=
      rigidPi_keep hSub hKnown hLocSub hkm hu L hL hLps hLu hCtx hInf hndW hac (cleanEnvFor_piDom hndW₀ hσC)
        Γ ρ Ξ φ sub hΓ hctx hsubEq hloc hσid hfm hσRep
    have hQ' := hKeep j e a b τ bt u₁ u₂ Γ Ξ φ sub d' D' lv hc hQ hctx hsubEq hτ hBtWh hΓ hdDen hlv hdTy hDEq hdAlt
    obtain ⟨eF, σF, τF, nF, lenF, ΓF, ρF, ΞF, φF, subF, hrF, hQF, hrest⟩ :=
      ih b rb' rb hrb hpeel' (j + 1) (σ'.push (.rigidVar kk d)) bt (Γ.snoc D') ρ' (Ξ.snocVar d') (liftFree φ)
        sub.lift hQ' hBodyInf ⟨_, hBnext⟩
        (cleanEnvFor_push (cleanEnvForBody_restricts hres (cleanEnvFor_piBody hndW₀ hσC)) ⟨cd, trivial⟩)
        hΓD' hctx' hsubEq' hloc' (by change σ'.substOpt.isNone = true; rw [hres.1]; exact hσid) hfm' hpush
    exact ⟨eF, σF, τF, nF, lenF, ΓF, ρF, ΞF, φF, subF, hrF, by rw [show j + (k + 1) = j + 1 + k by omega]; exact hQF,
      hrest⟩


end Layered.Check
