import Layered.Nbe.Sound.MetaleanHelpers
import Layered.Nbe.Sound.BuiltinAndConvRules

/-!
# Group A: Binders (`lam`, `pi`, `lamFull`), Full `inferSort`/`inferConst`

Proves per-rule `SoundnessMotive` preservation theorems against `Judgments.lean`
and `Motives.lean`:
- `sound_lam` (`Derives.lam` → `MotiveEval`, pruned env under actual `Ξ`)
- `sound_pi` (`Derives.pi` → `MotiveEval`, pruned env under actual `Ξ`)
- `sound_lamFull` (`Derives.lamFull` → `MotiveInferFull`, both `.io` and `.full`, preserving
  `CtxEquiv` + `SubstEquiv` under `Ξ.snocVar d'`)
- `sound_inferSort_full` (`Derives.inferSort` `.full` → `MotiveInferFull`, both `.io` and `.full`,
  exercising D1's `σ.noSubst = true → W.LevelUsesOnly j Δ.params`)
- `sound_inferConst_full` (`Derives.inferConst` `.full` → `MotiveInferFull`, both `.io` and `.full`,
  exercising D1 + safety gate)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)
open Leap.SessionTheory (CtxEquiv SubstEquiv ctxEquiv_toLeft substEquiv_lift)

namespace Layered.Nbe.Sound

/-! ### Shared helpers for `CEnv.Restricts`, `Agree`, and `Avoids` on binders -/

theorem cEnvBelow_of_restricts {σ' σ : CEnv} {d : Nat}
    (hres : σ'.Restricts σ) (hσ : σ.Below d) : σ'.Below d := by
  cases σ' with
  | mk s' cs' =>
    refine .mk fun a ha => ?_
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ha
    have hcell : (CEnv.mk s' cs').cell i = some a := by
      simp [CEnv.cell, CEnv.cells, hi, hget]
    have hcellσ := hres.2 i a hcell
    cases hσ with
    | @mk s cs hc =>
      simp only [CEnv.cell, CEnv.cells] at hcellσ
      cases hg : cs[i]? with
      | none => simp [hg] at hcellσ
      | some opt =>
        simp [hg] at hcellσ; subst hcellσ
        exact hc a (List.mem_of_getElem? hg)

theorem cEnvNames_of_restricts {W : World} {σ' σ : CEnv} {c : Std.U32}
    (hres : σ'.Restricts σ) (h : CEnvNames W.node σ' c) : CEnvNames W.node σ c := by
  cases σ' with
  | mk s' cs' =>
    cases h with
    | @cell _ _ a _ hmem hv =>
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      have hcell : (CEnv.mk s' cs').cell i = some a := by
        simp [CEnv.cell, CEnv.cells, hi, hget]
      have hcellσ := hres.2 i a hcell
      cases σ with
      | mk s cs =>
        simp only [CEnv.cell, CEnv.cells] at hcellσ
        cases hg : cs[i]? with
        | none => simp [hg] at hcellσ
        | some opt =>
          simp [hg] at hcellσ; subst hcellσ
          exact .cell (List.mem_of_getElem? hg) hv

private theorem avoids_lam_iff {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Lam d b)) :
    (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) → ¬ Avoids W e i := by
  intro hor hav
  cases hav with
  | lam h1 hd hb =>
    rw [hnd] at h1; cases h1
    exact hor.elim (· hd) (· hb)
  | _ => simp_all

private theorem avoids_pi_iff {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Pi d b)) :
    (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) → ¬ Avoids W e i := by
  intro hor hav
  cases hav with
  | pi h1 hd hb =>
    rw [hnd] at h1; cases h1
    exact hor.elim (· hd) (· hb)
  | _ => simp_all

private theorem avoids_lam_dom {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Lam d b)) (h : Avoids W e i) : Avoids W d i := by
  cases h with
  | lam h1 hd _ => rw [hnd] at h1; cases h1; exact hd
  | _ => simp_all

private theorem avoids_lam_body {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Lam d b)) (h : Avoids W e i) : Avoids W b (i + 1) := by
  cases h with
  | lam h1 _ hb => rw [hnd] at h1; cases h1; exact hb
  | _ => simp_all

/-! ### 1. `lam` (`Derives.lam` → `MotiveEval`, pruned env under actual `Ξ`) -/

theorem sound_lam {W : World} {g : GenContextC} {Δ : Ctx} {σ σ' : CEnv} {e d b : Std.U32}
    (hnd : W.node e = some (.Lam d b))
    (hagree : Agree W e σ σ')
    (hres : σ'.Restricts σ) :
    SoundnessMotive W g Δ (.eval σ e (.lam d σ' b)) := by
  have hfoot : ∀ c, CValNames W.node (.lam d σ' b) c →
      CFootprint W g (Form.inputNames W Δ (.eval σ e (.lam d σ' b))) c := by
    intro c hc
    cases hc with
    | lamDom hd => exact .ofKey (.inr (.inr (.lamDom hnd hd)))
    | lamEnv hσ => exact .ofKey (.inr (.inl (cEnvNames_of_restricts hres hσ)))
    | lamBody hb => exact .ofKey (.inr (.inr (.lamBody hnd hb)))
  refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' _ _ _ hσB hfm hσ hden hpt _ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @lam _ _ _ _ _ _ _ d' b' hnd' hdDen hbDen =>
    rw [hLnd] at hnd'; cases hnd'
    cases hpt with
    | lam hnd'' hdpt hbpt =>
      rw [hLnd] at hnd''; cases hnd''
      let vals : Fin k → CVal := fun i => (σ'.cell i.val).getD .unused
      have hsubst' : SubstDenotesC ps₀ L.ps σ'.subst ls := by
        rw [← hagree.1]; exact hσ.1
      have hcb' : ∀ j v, σ'.cell j = some v → j < k :=
        fun j v hc => hσ.2.2.1 j v (hres.2 j v hc)
      have hcell : ∀ i (hi : i < k), (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) →
          σ'.cell i = some (vals ⟨i, hi⟩) := by
        intro i hi hor
        obtain ⟨v, hv, _⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd hor)
        have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd hor)).symm.trans hv
        simp [vals, hv']
      have hreps : ∀ i (hi : i < k), (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) →
          RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨k - 1 - i, by omega⟩) := by
        intro i hi hor
        obtain ⟨v, hv, hrep⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd hor)
        have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd hor)).symm.trans hv
        simpa [vals, hv'] using hrep
      refine ⟨.lam (cEnvBelow_of_restricts hres hσB), .lam ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift),
        .lam vals hsubst' hσ.2.1 hfm hcb' hcell hreps hdDen hdpt hbDen hbpt, fun T hT => ?_⟩
      exact hT
    | _ => simp_all
  | _ => simp_all

/-! ### 2. `pi` (`Derives.pi` → `MotiveEval`, pruned env under actual `Ξ`) -/

theorem sound_pi {W : World} {g : GenContextC} {Δ : Ctx} {σ σ' : CEnv} {e d b : Std.U32}
    (hnd : W.node e = some (.Pi d b))
    (hagree : Agree W e σ σ')
    (hres : σ'.Restricts σ) :
    SoundnessMotive W g Δ (.eval σ e (.pi d σ' b)) := by
  have hfoot : ∀ c, CValNames W.node (.pi d σ' b) c →
      CFootprint W g (Form.inputNames W Δ (.eval σ e (.pi d σ' b))) c := by
    intro c hc
    cases hc with
    | piDom hd => exact .ofKey (.inr (.inr (.piDom hnd hd)))
    | piEnv hσ => exact .ofKey (.inr (.inl (cEnvNames_of_restricts hres hσ)))
    | piBody hb => exact .ofKey (.inr (.inr (.piBody hnd hb)))
  refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' _ _ _ hσB hfm hσ hden hpt _ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @pi _ _ _ _ _ _ _ d' b' hnd' hdDen hbDen =>
    rw [hLnd] at hnd'; cases hnd'
    cases hpt with
    | pi hnd'' hdpt hbpt =>
      rw [hLnd] at hnd''; cases hnd''
      let vals : Fin k → CVal := fun i => (σ'.cell i.val).getD .unused
      have hsubst' : SubstDenotesC ps₀ L.ps σ'.subst ls := by
        rw [← hagree.1]; exact hσ.1
      have hcb' : ∀ j v, σ'.cell j = some v → j < k :=
        fun j v hc => hσ.2.2.1 j v (hres.2 j v hc)
      have hcell : ∀ i (hi : i < k), (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) →
          σ'.cell i = some (vals ⟨i, hi⟩) := by
        intro i hi hor
        obtain ⟨v, hv, _⟩ := hσ.2.2.2 i hi (avoids_pi_iff hnd hor)
        have hv' : σ'.cell i = some v := (hagree.2 i (avoids_pi_iff hnd hor)).symm.trans hv
        simp [vals, hv']
      have hreps : ∀ i (hi : i < k), (¬ Avoids W d i ∨ ¬ Avoids W b (i + 1)) →
          RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨k - 1 - i, by omega⟩) := by
        intro i hi hor
        obtain ⟨v, hv, hrep⟩ := hσ.2.2.2 i hi (avoids_pi_iff hnd hor)
        have hv' : σ'.cell i = some v := (hagree.2 i (avoids_pi_iff hnd hor)).symm.trans hv
        simpa [vals, hv'] using hrep
      refine ⟨.pi (cEnvBelow_of_restricts hres hσB), .forallE ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift),
        .pi vals hsubst' hσ.2.1 hfm hcb' hcell hreps hdDen hdpt hbDen hbpt, fun T hT => ?_⟩
      exact hT
    | _ => simp_all
  | _ => simp_all

/-! ### 3. `lamFull` (`Derives.lamFull` → `MotiveInferFull`, both `.io` and `.full`) -/

theorem sound_lamFull {W : World} {g : GenContextC} {Δ : Ctx} {σ σ' : CEnv}
    {e dom body : Std.U32} {dt : CVal} {u : Lvl} {d : CVal} {k : Nat} {bt : CVal}
    (hnd : W.node e = some (.Lam dom body))
    (ihDomInf : SoundnessMotive W g Δ (.infer .full σ dom dt))
    (ihDomW : SoundnessMotive W g Δ (.whnf dt (.sort u)))
    (ihDomEv : SoundnessMotive W g Δ (.eval σ dom d))
    (hσk : σ.Below k) (hdk : d.Below k)
    (ihBodyInf : SoundnessMotive W g Δ (.infer .full (σ.push (.rigidVar k d)) body bt))
    (hagree : Agree W e σ σ')
    (hres : σ'.Restricts σ) :
    SoundnessMotive W g Δ (.infer .full σ e (.lamType d σ' body)) := by
  have hfootD : ∀ c, CValNames W.node d c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.lamType d σ' body))) c := by
    intro c hc
    exact (ihDomEv.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.lamDom hnd hy)))
  have hfoot : ∀ c, CValNames W.node (.lamType d σ' body) c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.lamType d σ' body))) c := by
    intro c hc
    cases hc with
    | lamTypeDom hd => exact hfootD c hd
    | lamTypeEnv hσ => exact .ofKey (.inr (.inl (cEnvNames_of_restricts hres hσ)))
    | lamTypeBody hb => exact .ofKey (.inr (.inr (.lamBody hnd hb)))
  have hIO : MotiveInferIO W g Δ σ e (.lamType d σ' body) := by
    refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ len m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    cases hden with
    | @lam _ _ _ _ _ _ _ d' b' hnd' hdDen hbDen =>
      rw [hLnd] at hnd'; cases hnd'
      cases hpt with
      | lam hnd'' hdpt hbpt =>
        rw [hLnd] at hnd''; cases hnd''
        obtain ⟨T₀, hT₀⟩ := hty
        simp only [InstLevel.inst] at hT₀
        obtain ⟨B₀, hbTy, hT₀Eq⟩ := Defeq.lam_inv hT₀ hΓ
        have ⟨_, hPiTy⟩ := hT₀Eq.right
        have ⟨⟨uD, hDSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hPiTy
        have hLEv : WorldAgreesC W g (Form.inputNames W Δ (.eval σ dom d)) L :=
          hL.of_sub (fun y hy => by
            rcases hy with hy | hy | hy
            · exact .inl hy
            · exact .inr (.inl hy)
            · exact .inr (.inr (.lamDom hnd hy)))
        have hσD : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ len ls sub (fun i => ¬ Avoids W dom i) :=
          hσ.mono (fun _ hi hav => hi (avoids_lam_dom hnd hav))
        obtain ⟨hdB, D', hDRep, hDEq⟩ :=
          ihDomEv.2 L hLEv dep Γ ρ ps₀ hnd₀ len Ξ φ ls sub d' hΓ hρ hloc hσB hfm hσD hdDen hdpt ⟨.sort uD, hDSort⟩
        have hDEq' := hDEq (.sort uD) hDSort
        have hbTy' : L.E[Γ.snoc D'] ⊢ (b'{ls}).subst sub.lift : B₀ :=
          Defeq.snocConv hDEq' hbTy
        have hBSort' : L.E[Γ.snoc D'] ⊢ B₀ : .sort uB :=
          Defeq.snocConv hDEq' hBSort
        let vals : Fin len → CVal := fun i => (σ'.cell i.val).getD .unused
        have hsubst' : SubstDenotesC ps₀ L.ps σ'.subst ls := by
          rw [← hagree.1]; exact hσ.1
        have hcb' : ∀ j v, σ'.cell j = some v → j < len :=
          fun j v hc => hσ.2.2.1 j v (hres.2 j v hc)
        have hcell : ∀ i (hi : i < len), ¬ Avoids W body (i + 1) →
            σ'.cell i = some (vals ⟨i, hi⟩) := by
          intro i hi hb
          obtain ⟨v, hv, _⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd (.inr hb))
          have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd (.inr hb))).symm.trans hv
          simp [vals, hv']
        have hreps : ∀ i (hi : i < len), ¬ Avoids W body (i + 1) →
            RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨len - 1 - i, by omega⟩) := by
          intro i hi hb
          obtain ⟨v, hv, hrep⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd (.inr hb))
          have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd (.inr hb))).symm.trans hv
          simpa [vals, hv'] using hrep
        have hlamTyRep : RepC W L Γ ρ (.lamType d σ' body) (.forallE D' B₀) :=
          .lamType vals hDRep hsubst' hσ.2.1 hfm hcb' hcell hreps hbDen hbpt hbTy'
        have hPiEq : L.E[Γ] ⊢ .forallE ((d'{ls}).subst sub) B₀ ≡ .forallE D' B₀ : .sort (uD.imax uB) :=
          Defeq.forallEDF hDEq' hBSort hBSort'
        have hlamTy : L.E[Γ] ⊢ .lam ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift) : .forallE D' B₀ :=
          Defeq.defeqDF hPiEq (hT₀Eq.conv hT₀)
        refine ⟨.lamType hdB (cEnvBelow_of_restricts hres hσB), .forallE D' B₀, hlamTyRep, ?_⟩
        exact hlamTy
      | _ => simp only [hLnd, Option.some.injEq, reduceCtorEq] at *
    | _ => simp only [hLnd, Option.some.injEq, reduceCtorEq] at *
  refine ⟨hIO, fun hu L hL hps hLu dep n len Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ => ?_⟩
  have hLDomInf : WorldAgreesC W g (Form.inputNames W Δ (.infer .full σ dom dt)) L :=
    hL.of_sub (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.lamDom hnd hy)))
  have hfootDt : ∀ c, CValNames W.node dt c →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e (.lamType d σ' body))) c :=
    fun c hc => (ihDomInf.1.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.lamDom hnd hy)))
  have hLDomW : WorldAgreesC W g (Form.inputNames W Δ (.whnf dt (.sort u))) L :=
    hL.mono (fun c hc => by rcases hc with hc | hc; exact .ofKey (.inl hc); exact hfootDt c hc)
  have hLDomEv : WorldAgreesC W g (Form.inputNames W Δ (.eval σ dom d)) L :=
    hL.of_sub (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.lamDom hnd hy)))
  have hLBody : WorldAgreesC W g (Form.inputNames W Δ (.infer .full (σ.push (.rigidVar k d)) body bt)) L := by
    refine hL.mono ?_
    rintro c (hc | hc | hc)
    · exact .ofKey (.inl hc)
    · rcases CEnvNames.of_push hc with hv | hs
      · cases hv with
        | neuHead hh => cases hh with | rigid hr => exact hfootD c hr
        | neuSpine hm _ => cases hm
      · exact .ofKey (.inr (.inl hs))
    · exact .ofKey (.inr (.inr (.lamBody hnd hc)))
  have hσD : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W dom i) :=
    hσ.mono (fun _ hi hav => hi (avoids_lam_dom hnd hav))
  -- 1. Infer domain `dom` under `Ξ`
  obtain ⟨hdtB, d', dt', hdDen, hdpt, hdtRep, hdTy, hdAlt⟩ :=
    ihDomInf.2 hu L hLDomInf hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσD
  have ⟨uDt, hdtSort⟩ := hdTy.regular
  obtain ⟨_, S', hSRep, hdtSEq⟩ :=
    ihDomW.2 L hLDomW dep Γ ρ dt' hΓ hρ hloc.2 hdtB hdtRep ⟨.sort uDt, hdtSort⟩
  cases hSRep with
  | @sort _ uD _ =>
    have hdSort : L.E[Γ] ⊢ d'.subst sub : .sort uD := Defeq.defeqDF (hdtSEq (.sort uDt) hdtSort) hdTy
    -- 2. Evaluate domain `dom` to `d`
    have hdSort_instL : L.E[Γ] ⊢ Expr.subst sub (d'{Level.param (ℓ := L.ps.length)}) : .sort uD := by
      simpa using hdSort
    obtain ⟨hdB, D', hDRep, hDEq_raw⟩ :=
      ihDomEv.2 L hLDomEv dep Γ ρ L.ps L.hnodup len Ξ φ Level.param sub d' hΓ hρ hloc.2 hσB hfm.1 hσD hdDen hdpt
        ⟨.sort uD, hdSort_instL⟩
    have hDEq : L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort uD := by
      simpa using hDEq_raw (.sort uD) hdSort_instL
    -- 3. Move to `Γ' := Γ.snoc D'`, `Ξ' := Ξ.snocVar d'`, `ρ' := (ρ.restrictRigid k).extendRigid k`
    let ρ₀ : VarMap L.ζ L.ps.length n := ρ.restrictRigid k
    have hρ₀ : RigidDomBelow ρ₀.rigid k := RigidDomBelow.restrict
    have hρ₀Eq : ∀ lvl < k, ρ.rigid lvl = ρ₀.rigid lvl := restrictRigid_agree ρ.rigid k
    have hDRep₀ : RepC W L Γ ρ₀ d D' := repC_frame L k Γ ρ ρ₀ d D' hdk rfl hρ₀Eq hDRep
    have hσRep₀ : CEnvRepOn W L Γ ρ₀ σ L.ps L.hnodup len Level.param sub
        (fun i => ¬ Avoids W body (i + 1)) := by
      refine ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun i hi hs => ?_⟩
      obtain ⟨v, hcell, hvRep⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd (.inr hs))
      have hvB : v.Below k := by
        cases hσk with
        | @mk s cs hc =>
          simp only [CEnv.cell, CEnv.cells] at hcell
          cases hg : cs[i]? with
          | none => simp [hg] at hcell
          | some opt => simp [hg] at hcell; subst hcell; exact hc v (List.mem_of_getElem? hg)
      exact ⟨v, hcell, repC_frame L k Γ ρ ρ₀ v _ hvB rfl hρ₀Eq hvRep⟩
    let Γ' := Γ.snoc D'
    let ρ' := ρ₀.extendRigid k
    have hΓ' : L.E[Γ'] ⊢ ok := hΓ.snoc ⟨uD, hDEq.right⟩
    have hρ' : RigidDomBelow ρ'.rigid (k + 1) := hρ₀.extend
    have hloc' : LocalsOK W L Γ' ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
    have hrvB : (CVal.rigidVar k d).Below (k + 1) := CVal.Below.rigidVar hdk
    have hσ'B : (σ.push (.rigidVar k d)).Below (k + 1) := (hσk.mono (Nat.le_succ k)).push hrvB
    have hσ'Rep : CEnvRepOn W L Γ' ρ' (σ.push (.rigidVar k d)) L.ps L.hnodup (len + 1)
        Level.param sub.lift (fun i => ¬ Avoids W body i) :=
      CEnvRepOn.wk_snoc_rigid hΓ' hσk hdk hDRep₀ hσRep₀
    -- Preserve `CtxEquiv` and `SubstEquiv` on `(Ξ.snocVar d', Γ.snoc D', sub.lift)`!
    have hdSubLet : L.E[Γ] ⊢ d'.subst sub ≡ d'.subst Ξ.letSubst : .sort uD :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hdSort
    have hdLetD' : L.E[Γ] ⊢ d'.subst Ξ.letSubst ≡ D' : .sort uD := hdSubLet.symm.trans hDEq
    have hctx' : CtxEquiv L.E (Ξ.snocVar d').toCtx Γ' :=
      .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx hdLetD'))
    have hsubEq' : SubstEquiv L.E Γ' sub.lift (Ξ.snocVar d').letSubst :=
      substEquiv_lift hsubEq
    -- 4. Infer body under `(Ξ.snocVar d', Γ', sub.lift)`
    obtain ⟨_, b', B₀, hbDen, hbpt, _, hbTy, hbAlt⟩ :=
      ihBodyInf.2 hu L hLBody hps hLu (k + 1) Γ' ρ' (Ξ.snocVar d') (Leap.EndStatement.liftFree φ) sub.lift
        hΓ' hctx' hsubEq' hρ' hloc' hσ'B hσid hfm.lift hσ'Rep
    -- 5. Assemble `RepC (.lamType d σ' body) (.forallE D' B₀)` and typing
    have hbTy_instL : L.E[Γ'] ⊢ Expr.subst sub.lift (b'{Level.param (ℓ := L.ps.length)}) : B₀ := by
      simpa using hbTy
    let vals : Fin len → CVal := fun i => (σ'.cell i.val).getD .unused
    have hsubst' : SubstDenotesC L.ps L.ps σ'.subst Level.param := by
      rw [← hagree.1]; exact hσ.1
    have hcb' : ∀ j v, σ'.cell j = some v → j < len :=
      fun j v hc => hσ.2.2.1 j v (hres.2 j v hc)
    have hcell : ∀ i (hi : i < len), ¬ Avoids W body (i + 1) →
        σ'.cell i = some (vals ⟨i, hi⟩) := by
      intro i hi hb
      obtain ⟨v, hv, _⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd (.inr hb))
      have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd (.inr hb))).symm.trans hv
      simp [vals, hv']
    have hreps : ∀ i (hi : i < len), ¬ Avoids W body (i + 1) →
        RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨len - 1 - i, by omega⟩) := by
      intro i hi hb
      obtain ⟨v, hv, hrep⟩ := hσ.2.2.2 i hi (avoids_lam_iff hnd (.inr hb))
      have hv' : σ'.cell i = some v := (hagree.2 i (avoids_lam_iff hnd (.inr hb))).symm.trans hv
      simpa [vals, hv'] using hrep
    have hlamTyRep : RepC W L Γ ρ (.lamType d σ' body) (.forallE D' B₀) :=
      .lamType vals hDRep hsubst' hσ.2.1 hfm.1 hcb' hcell hreps hbDen hbpt hbTy_instL
    have ⟨uB, hB₀Sort⟩ := hbTy.regular
    have hbTy_d' : L.E[Γ.snoc (d'.subst sub)] ⊢ b'.subst sub.lift : B₀ :=
      Defeq.snocConv hDEq.symm hbTy
    have hB₀Sort_d' : L.E[Γ.snoc (d'.subst sub)] ⊢ B₀ : .sort uB :=
      Defeq.snocConv hDEq.symm hB₀Sort
    have hlamTyped_d' : L.E[Γ] ⊢ (Expr.lam d' b').subst sub : .forallE (d'.subst sub) B₀ :=
      Defeq.lamDF hdSort hB₀Sort_d' hB₀Sort_d' hbTy_d' hbTy_d'
    have hPiEq : L.E[Γ] ⊢ .forallE (d'.subst sub) B₀ ≡ .forallE D' B₀ : .sort (uD.imax uB) :=
      Defeq.forallEDF hDEq hB₀Sort_d' hB₀Sort
    have hlamTyped : L.E[Γ] ⊢ (Expr.lam d' b').subst sub : .forallE D' B₀ :=
      Defeq.defeqDF hPiEq hlamTyped_d'
    refine ⟨.lamType hdB (cEnvBelow_of_restricts hres hσB), .lam d' b', .forallE D' B₀,
      .lam (hL.nodesAgree e _ hnd) hdDen hbDen,
      .lam (hL.nodesAgree e _ hnd) hdpt hbpt, hlamTyRep, hlamTyped, ?_⟩
    -- 6. Alternate-reading agreement for `ExprDenotes`
    intro e₂ he₂
    have hLnd := hL.nodesAgree e _ hnd
    cases he₂ with
    | @lam _ _ _ _ _ _ _ d₂ b₂ hnd' hd₂ hb₂ =>
      rw [hLnd] at hnd'; cases hnd'
      have hd₁₂ : L.E[Γ] ⊢ d'.subst sub ≡ d₂.subst sub : .sort uD :=
        Defeq.defeqDF (hdtSEq (.sort uDt) hdtSort) (hdAlt d₂ hd₂)
      have hd₂SubLet : L.E[Γ] ⊢ d₂.subst sub ≡ d₂.subst Ξ.letSubst : .sort uD :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hd₁₂.right
      have hd₂LetD' : L.E[Γ] ⊢ d₂.subst Ξ.letSubst ≡ D' : .sort uD :=
        hd₂SubLet.symm.trans (hd₁₂.symm.trans hDEq)
      have hctx₂_eq : L.E[Ξ.toCtx] ⊢ d₂.subst Ξ.letSubst ≡ d'.subst Ξ.letSubst : .sort uD :=
        ctxEquiv_toLeft hctx (hd₂LetD'.trans hdLetD'.symm)
      have hb₂' : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
          (Ξ.snocVar d') (Leap.EndStatement.liftFree φ) body b₂ :=
        exprDenotes_snocVar_conv hctx₂_eq hb₂
      have hb₁₂_Γ' : L.E[Γ'] ⊢ b'.subst sub.lift ≡ b₂.subst sub.lift : B₀ := hbAlt b₂ hb₂'
      have hb₁₂_d' : L.E[Γ.snoc (d'.subst sub)] ⊢ b'.subst sub.lift ≡ b₂.subst sub.lift : B₀ :=
        Defeq.snocConv hDEq.symm hb₁₂_Γ'
      have hlamEq_d' : L.E[Γ] ⊢ (Expr.lam d' b').subst sub ≡ (Expr.lam d₂ b₂).subst sub :
          .forallE (d'.subst sub) B₀ :=
        Defeq.lamDF hd₁₂ hB₀Sort_d' (Defeq.snocConv hd₁₂ hB₀Sort_d') hb₁₂_d' (Defeq.snocConv hd₁₂ hb₁₂_d')
      exact Defeq.defeqDF hPiEq hlamEq_d'
    | _ => simp only [hLnd, Option.some.injEq, reduceCtorEq] at *

/-! ### 4. `inferSort .full` (`Derives.inferSort` `.full` → `MotiveInferFull`, D1) -/

theorem sound_inferSort_full {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv}
    {e j : Std.U32} {u : Lvl}
    (hnd : W.node e = some (.«Sort» j))
    (hlvl : W.level j = some u)
    (hgate : Δ.Allows (u.under σ) ∧ (σ.noSubst = true → W.LevelUsesOnly j Δ.params)) :
    SoundnessMotive W g Δ (.infer .full σ e (.sort (u.under σ).succ)) := by
  have hfoot : ∀ c, CValNames W.node (.sort (u.under σ).succ) c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.sort (u.under σ).succ))) c :=
    fun _ hc => by cases hc
  have hIO : MotiveInferIO W g Δ σ e (.sort (u.under σ).succ) := by
    refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ _ _ _ _ hσ hden _ _ => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    cases hden with
    | @sort _ _ _ _ _ _ lv hnd' huden =>
      rw [hLnd] at hnd'; cases hnd'
      have hlv : LvlDenotes L.ps (u.under σ) (lv{ls}) :=
        LvlDenotes.inst (s := σ.subst) hσ.1 (UnivDenotes_lvlDenotes huden (hL.levelsAgree j u hlvl))
      have hlvSucc : LvlDenotes L.ps (u.under σ).succ (lv{ls}).succ := fun ν φ hm => by
        have h1 := hlv ν φ hm
        have h2 : ((lv{ls}).succ).eval ν = (lv{ls}).eval ν + 1 := by
          cases lv{ls} using Quotient.ind; rfl
        simp only [Lvl.succ, h1, h2]
      refine ⟨.sort, .sort (lv{ls}).succ, .sort hlvSucc, ?_⟩
      exact Defeq.sortDF
    | _ => simp_all
  refine ⟨hIO, fun _ L hL hps _ dep n k Γ ρ Ξ φ sub _ _ _ _ _ _ hσns _ _ => ?_⟩
  have huses : W.LevelUsesOnly j L.ps := hps ▸ hgate.2 hσns
  obtain ⟨r, hr⟩ := levelUsesOnly_toRawUnivDenotes hL L.hnodup huses
  have hlv : LvlDenotes L.ps u (⟦r⟧ : Level L.ps.length) :=
    rawUnivDenotes_lvlDenotes hr (hL.levelsAgree j u hlvl)
  have hlvSucc : LvlDenotes L.ps (u.under σ).succ (Level.succ (⟦r⟧ : Level L.ps.length)) := by
    intro ν φ hm
    have hu : u.under σ = u := by funext ψ; simp [Lvl.under, CEnv.subst_of_noSubst hσns]
    rw [hu]
    have h1 := hlv ν φ hm
    have h2 : Level.eval ν (Level.succ (⟦r⟧ : Level L.ps.length)) =
        Level.eval ν (⟦r⟧ : Level L.ps.length) + 1 := rfl
    simp only [Lvl.succ, h1, h2]
  refine ⟨.sort, .sort ⟦r⟧, .sort (Level.succ (⟦r⟧ : Level L.ps.length)),
    .sort (hL.nodesAgree e _ hnd) ⟨r, hr, rfl⟩, .sort (hL.nodesAgree e _ hnd), .sort hlvSucc, Defeq.sortDF, ?_⟩
  intro e₂ he₂
  have hLnd := hL.nodesAgree e _ hnd
  cases he₂ with
  | @sort _ _ _ _ _ _ lv₂ hnd' huden₂ =>
    rw [hLnd] at hnd'; cases hnd'
    have heq : (⟦r⟧ : Level L.ps.length) = lv₂ := univDenotes_unique ⟨r, hr, rfl⟩ huden₂
    subst heq
    exact Defeq.sortDF
  | _ => simp_all

/-! ### 5. `inferConst .full` (`Derives.inferConst` `.full` → `MotiveInferFull`, D1) -/

theorem sound_inferConst_full {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv}
    {e n : Std.U32} {us : expr_ast.universe_args.UniverseArgs} {ls : List Lvl}
    {d : DeclInfo} {T : CVal}
    (hnd : W.node e = some (.Const n us))
    (hargs : W.args us = some ls)
    (hdecl : W.decl n = some d)
    (hlen : d.params.length = ls.length)
    (hgate : (Δ.unsafe_ = false → d.Safe) ∧
      (∀ u ∈ ls.map (·.under σ), Δ.Allows u) ∧
      (σ.noSubst = true → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j Δ.params))
    (ihCT : SoundnessMotive W g Δ (.constType n (ls.map (·.under σ)) T)) :
    SoundnessMotive W g Δ (.infer .full σ e T) := by
  have hfoot : ∀ c, CValNames W.node T c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e T)) c :=
    fun c hc => (ihCT.1 c hc).of_sub (fun x hx => by
      rcases hx with hx | rfl; exact .inl hx; exact .inr (.inr (.const hnd)))
  have hIO : MotiveInferIO W g Δ σ e T := by
    refine ⟨hfoot, fun L hL dep m Γ ρ ps₀ hnd₀ k m' Ξ φ lsFun sub e' hΓ _ hloc _ _ hσ hden _ _ => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    cases hden with
    | @const _ _ _ _ _ _ _ ls₀ occ rc t hnd' hres hcoord huden hdenCoord =>
      rw [hLnd] at hnd'; cases hnd'
      have hLCT : WorldAgreesC W g (Form.inputNames W Δ (.constType n (ls.map (·.under σ)) T)) L :=
        hL.of_sub (fun x hx => by rcases hx with hx | rfl; exact .inl hx; exact .inr (.inr (.const hnd)))
      have hmapDen : List.Forall₂ (LvlDenotes L.ps) (ls.map (·.under σ)) (ls₀.map (fun lv => lv{lsFun})) := by
        unfold World.args at hargs
        have aux : ∀ (xs : List Std.U32) (ys : List Lvl) (zs : List (Level ps₀.length)),
            xs.mapM W.level = some ys →
            List.Forall₂ (UnivDenotes L.srcLevels ps₀ hnd₀) xs zs →
            List.Forall₂ (LvlDenotes L.ps) (ys.map (·.under σ)) (zs.map (fun lv => lv{lsFun})) := by
          intro xs
          induction xs with
          | nil => intro ys zs h1 h2; simp at h1; subst h1; cases h2; exact .nil
          | cons a rest ih =>
            intro ys zs h1 h2
            simp only [List.mapM_cons] at h1
            cases ha : W.level a with
            | none => simp [ha] at h1
            | some ua =>
              simp only [ha, Bind.bind, Option.bind] at h1
              cases hrest : rest.mapM W.level with
              | none => simp [hrest] at h1
              | some urest =>
                simp only [hrest, Pure.pure] at h1
                cases h1
                cases h2 with
                | cons hb h2' =>
                  have hinst : LvlDenotes L.ps (ua.under σ) _ :=
                    LvlDenotes.inst (s := σ.subst) hσ.1 (UnivDenotes_lvlDenotes hb (hL.levelsAgree a ua ha))
                  exact .cons hinst (ih urest _ hrest h2')
        exact aux _ ls ls₀ hargs huden
      have hdenInst := denoteCoord_instL lsFun hdenCoord
      obtain ⟨hT0, T', hTRep, hty⟩ :=
        ihCT.2 L hLCT Γ ρ occ rc _ (t{lsFun}) hΓ hloc hres hcoord hmapDen hdenInst
      refine ⟨hT0.mono (Nat.zero_le dep), T', hTRep, ?_⟩
      rw [Expr.wkClosed_instL_subst]
      exact hty
    | _ => simp_all
  refine ⟨hIO, fun hu L hL hps _ dep m k Γ ρ Ξ φ sub hΓ _ _ _ hloc _ hσid _ _ => ?_⟩
  have hsafe : d.Safe := hgate.1 hu
  have huses : ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j L.ps :=
    hps ▸ hgate.2.2 hσid
  have hfootN : CFootprint W g (Form.inputNames W Δ (.infer .full σ e T)) n :=
    .ofKey (.inr (.inr (.const hnd)))
  obtain ⟨occ, hres⟩ := hL.resolvesSafeFoot n d hfootN hdecl hsafe
  obtain ⟨rc, _, _, _, hcoord, _, _, _, hdenAll, _, _, _, _, _⟩ := hL.declSound n d occ hdecl hres
  -- Build `lvList : List (Level L.ps.length)` from `huses` + `hargs`
  have hbuild : ∀ (xs : List Std.U32) (ys : List Lvl),
      xs.mapM W.level = some ys →
      (∀ j ∈ xs, W.LevelUsesOnly j L.ps) →
      ∃ lvList : List (Level L.ps.length),
        List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) xs lvList ∧
        List.Forall₂ (LvlDenotes L.ps) (ys.map (·.under σ)) lvList := by
    intro xs
    induction xs with
    | nil =>
      intro ys h1 _
      simp at h1; subst h1
      exact ⟨List.nil, .nil, .nil⟩
    | cons a rest ih =>
      intro ys h1 h2
      simp only [List.mapM_cons] at h1
      cases ha : W.level a with
      | none => simp [ha] at h1
      | some ua =>
        simp only [ha, Bind.bind, Option.bind] at h1
        cases hrest : rest.mapM W.level with
        | none => simp [hrest] at h1
        | some urest =>
          simp only [hrest, Pure.pure] at h1
          cases h1
          obtain ⟨ra, hra⟩ := levelUsesOnly_toRawUnivDenotes hL L.hnodup (h2 a (by simp))
          have huaDen : LvlDenotes L.ps (ua.under σ) ⟦ra⟧ := by
            have heq : ua.under σ = ua := by funext ψ; simp [Lvl.under, CEnv.subst_of_noSubst hσid]
            rw [heq]
            exact rawUnivDenotes_lvlDenotes hra (hL.levelsAgree a ua ha)
          obtain ⟨lvRest, hURest, hLRest⟩ := ih urest hrest (fun j hj => h2 j (by simp [hj]))
          exact ⟨⟦ra⟧ :: lvRest, .cons ⟨ra, hra, rfl⟩ hURest, .cons huaDen hLRest⟩
  obtain ⟨lvList, hUList, hLList⟩ := hbuild (Leap.EndStatement.UniverseArgs.toList us) ls hargs huses
  have hlvLen : lvList.length = d.params.length := by
    have h1 := hLList.length_eq
    simp only [List.length_map] at h1
    omega
  obtain ⟨t, hdenCoord, _⟩ := hdenAll lvList hlvLen
  have hLCT : WorldAgreesC W g (Form.inputNames W Δ (.constType n (ls.map (·.under σ)) T)) L :=
    hL.of_sub (fun x hx => by rcases hx with hx | rfl; exact .inl hx; exact .inr (.inr (.const hnd)))
  obtain ⟨hT0, T', hTRep, hty⟩ :=
    ihCT.2 L hLCT Γ ρ occ rc lvList t hΓ hloc.2 hres hcoord hLList hdenCoord
  have htySub : L.E[Γ] ⊢ (t.wkClosed (n := k)).subst sub : T' := by
    rw [Expr.wkClosed_subst]
    exact hty
  refine ⟨hT0.mono (Nat.zero_le dep), t.wkClosed, T',
    .const (hL.nodesAgree e _ hnd) hres hcoord hUList hdenCoord, .const (hL.nodesAgree e _ hnd), hTRep, htySub, ?_⟩
  intro e₂ he₂
  have hLnd := hL.nodesAgree e _ hnd
  cases he₂ with
  | @const _ _ _ _ _ _ _ lvList₂ occ₂ rc₂ t₂ hnd' hres₂ hcoord₂ hUList₂ hden₂ =>
    rw [hLnd] at hnd'; cases hnd'
    rw [hres] at hres₂; cases hres₂
    rw [hcoord] at hcoord₂; cases hcoord₂
    have hlvEq : lvList = lvList₂ := by
      have aux : ∀ {xs : List Std.U32} {l1 l2 : List (Level L.ps.length)},
          List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) xs l1 →
          List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) xs l2 →
          l1 = l2 := by
        intro xs l1 l2 h1 h2
        induction h1 generalizing l2 with
        | nil => cases h2; rfl
        | cons ha _ ih =>
          cases h2 with
          | cons hb h2' => exact congrArg₂ List.cons (univDenotes_unique ha hb) (ih h2')
      exact aux hUList hUList₂
    subst hlvEq
    rw [hdenCoord] at hden₂; cases hden₂
    exact htySub
  | bound _ hnd₂ | free hnd₂ _ | sort hnd₂ _ | app hnd₂ _ _ | lam hnd₂ _ _
  | pi hnd₂ _ _ | letE hnd₂ _ _ _ | natLit hnd₂ _ | strLit hnd₂ _
  | proj hnd₂ _ _ _ _ _ _ _ _ _ _ => rw [hLnd] at hnd₂; cases hnd₂

end Layered.Nbe.Sound
