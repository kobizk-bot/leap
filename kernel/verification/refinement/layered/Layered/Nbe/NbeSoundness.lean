import Layered.Nbe.Physical.InitEngine
import Layered.Nbe.Physical.CoreSoundness
import Layered.Nbe.Physical.OuterNbe
import Layered.Nbe.Sound.DerivesSound

/-!
# Route L End-to-End Metalean Soundness for `Kernel.nbe.Engine`

Composes the physical half (`Layered.Nbe.Physical.CoreSoundness`, `InitEngine`, `OuterNbe`) with
the 177-rule logical half (`Layered.Nbe.Sound.derives_sound`) to establish end-to-end Metalean
soundness for the extracted Rust NBE evaluator (`Kernel.nbe.Engine`):

- `nbe_eval_sound` — `Engine::eval`
- `nbe_whnf_sound` — `Engine::whnf`
- `nbe_infer_full_sound` — `Engine::infer` (`check = true`, unconditional typing in Metalean)
- `nbe_infer_io_sound` — `Engine::infer` (`check = false`, type preservation on typed terms)
- `nbe_conv_sound` — `Engine::conv` (`Ok true` → `L.E[Γ] ⊢ e₁ ≡ e₂ : T₁`)
- `nbe_conv_types_sound` — `Engine::conv_types` (`Ok true` → `L.E[Γ] ⊢ e₁ ≡ e₂ : T₁` and `TypeEq`)
- `nbe_check_telescope_sound` — `Engine::check_telescope` (`Ok l` → `L.E[Γ] ⊢ e' : .sort lv`)
- `nbe_check_value_sound` — `Engine::check_value` (`Ok true` → `MotiveCheckValue`, open locals)
- Open-local entry-point theorems (`nbe_eval_locals_sound`, `nbe_whnf_locals_sound`,
  `nbe_infer_full_locals_sound`, `nbe_infer_io_locals_sound`, `nbe_conv_locals_sound`,
  `nbe_conv_types_locals_sound`) covering arbitrary ambient checker locals (`LocalsOK` /
  `LocalsPartialOK`) and free-variable terms (`FreeMapAgrees` / `FreeMapSound`).
- Fresh-engine corollaries (`engine_new_infer_full_sound`, `engine_new_check_telescope_sound`,
  `engine_new_for_context_infer_full_sound`, `engine_new_for_context_check_telescope_sound`)
  discharging `Inv`, `Ghost`, and `Ctx` directly from `Store::default` / `Store::for_context`
  + `Engine::new`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement (LocalContext ExprDenotes)
open Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv SubstEquiv)

namespace Layered.Nbe

/-! ### 1. Bridge Lemmas: `Inv` + Physical Evidence → `NoLocals` Derivations -/

private theorem foldl_max_ge {xs : List Nat} {acc x : Nat} (hx : x ∈ xs) :
    x ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hbase : ∀ (ys : List Nat) (init : Nat), init ≤ ys.foldl max init := by
        intro ys
        induction ys with
        | nil => intro init; exact Nat.le_refl init
        | cons y ys' ihy =>
          intro init
          simp only [List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_left init y) (ihy (max init y))
      exact Nat.le_trans (Nat.le_max_right acc x) (hbase rest (max acc x))
    · exact ih hmem

/-- Every valid engine state `Inv W G Δ en` has a fresh context ID `c0` at which `G.locals c0` is
completely empty, because `LocalsBackedOK` injects live entries of `G.locals` into the finite list
`en.s.locals.val`. -/
theorem inv_exists_empty_locals_context {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) :
    ∃ c0 : Nat, ∀ lid : Nat, G.locals c0 lid = none := by
  let ctxs : List Nat :=
    en.s.locals.val.map fun info =>
      match G.handles.val info.head with
      | .dependent c => c
      | .independent => 0
  let c0 : Nat := 1 + ctxs.foldl max 0
  refine ⟨c0, fun lid => ?_⟩
  cases hgl : G.locals c0 lid with
  | none => rfl
  | some l =>
    obtain ⟨_, info, _, hget, _, _, _, _, hhd⟩ := hinv.extra.localsBacked c0 lid l hgl
    have hmem : info ∈ en.s.locals.val := List.mem_of_getElem? hget
    have hcMem : c0 ∈ ctxs := by
      refine List.mem_map.mpr ⟨info, hmem, ?_⟩
      simp [hhd]
    have hle : c0 ≤ ctxs.foldl max 0 := foldl_max_ge hcMem
    omega

/-- Any context-independent `Evidence` under `Inv` replays in a `NoLocals` frame preserving
`params`, `scope`, `unsafe_`, and `partial_`. -/
theorem evidence_independent_derives {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {f : Form} (hinv : Inv W G Δ en) (hev : Evidence W G.locals .independent f) :
    ∃ Δ' : Ctx,
      NoLocals Δ' ∧
      Δ'.params = Δ.params ∧
      Δ'.scope = Δ.scope ∧
      Δ'.unsafe_ = Δ.unsafe_ ∧
      Δ'.partial_ = Δ.partial_ ∧
      Derives W Δ' f := by
  obtain ⟨c0, hc0⟩ := inv_exists_empty_locals_context hinv
  let Δ' : Ctx := { Δ with context := c0, locals := fun _ => none }
  have hcur : FrameCurrent Δ' G.locals := fun lid => (hc0 lid).symm
  exact ⟨Δ', fun _ => rfl, rfl, rfl, rfl, rfl, hev Δ' hcur trivial⟩

/-- Any context-independent `ScopedEvidence` at `Δ.scope` under `Inv` replays in a `NoLocals`
frame preserving `params`, `scope`, `unsafe_`, and `partial_`. -/
theorem scopedEvidence_independent_derives {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {f : Form} (hinv : Inv W G Δ en) (hev : ScopedEvidence W G .independent Δ.scope f) :
    ∃ Δ' : Ctx,
      NoLocals Δ' ∧
      Δ'.params = Δ.params ∧
      Δ'.scope = Δ.scope ∧
      Δ'.unsafe_ = Δ.unsafe_ ∧
      Δ'.partial_ = Δ.partial_ ∧
      Derives W Δ' f := by
  obtain ⟨c0, hc0⟩ := inv_exists_empty_locals_context hinv
  obtain ⟨info, hinfo, hder⟩ := hev
  rw [hinv.frame.scopeEntry] at hinfo
  cases hinfo
  let Δ' : Ctx := { Δ with context := c0, locals := fun _ => none }
  have hcur : FrameCurrent Δ' G.locals := fun lid => (hc0 lid).symm
  exact ⟨Δ', fun _ => rfl, rfl, rfl, rfl, rfl, hder Δ' hcur rfl rfl rfl rfl trivial⟩

/-- Any context-independent `ConversionEvidence` under `Inv` yields a `Derives W Δ' (.conv ...)`
derivation (in either orientation) in a `NoLocals` frame. -/
theorem conversionEvidence_independent_derives {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {a b : CVal} (hinv : Inv W G Δ en) (hev : ConversionEvidence W G.locals .independent a b) :
    ∃ Δ' : Ctx, NoLocals Δ' ∧ (Derives W Δ' (.conv a b) ∨ Derives W Δ' (.conv b a)) := by
  obtain ⟨c0, hc0⟩ := inv_exists_empty_locals_context hinv
  let Δ' : Ctx := { Δ with context := c0, locals := fun _ => none }
  have hcur : FrameCurrent Δ' G.locals := fun lid => (hc0 lid).symm
  exact ⟨Δ', fun _ => rfl, hev Δ' hcur trivial⟩

private theorem noLocals_cctxNames_false {W : World} {Δ : Ctx} (hnl : NoLocals Δ) {c : Std.U32}
    (hc : CCtxNames W.node Δ c) : False := by
  rcases hc with ⟨i, l, hl, _⟩
  rw [hnl i] at hl
  cases hl

private theorem cenvRepOn_empty {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    (P : Nat → Prop) :
    CEnvRepOn W L Γ ρ CEnv.empty L.ps L.hnodup 0 Level.param Fin.elim0 P := by
  refine ⟨fun _ _ h => h, fun v => v.elim0, ?_, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  intro j v h
  simp [CEnv.empty, CEnv.cell] at h
  cases h

private theorem cenvBelow_empty {k : Nat} : CEnv.empty.Below k :=
  .mk fun _ h => nomatch h

private theorem cenvNames_empty_false {W : World} {c : Std.U32}
    (h : CEnvNames W.node CEnv.empty c) : False := by
  cases h with
  | cell hm _ => cases hm

private theorem subst_elim0_zero {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) :
    e.subst (Fin.elim0 : Subst ζ ℓ 0 0) = e := by
  have hfun : (Fin.elim0 : Subst ζ ℓ 0 0) = Subst.id := funext fun x => Fin.elim0 x
  rw [hfun, Expr.subst_id]

private theorem wkClosed_zero {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) :
    e.wkClosed (n := 0) = e := rfl

/-! ### 2. End-to-End Metalean Soundness for `Kernel.nbe.Engine` Entry Points -/

/-- **End-to-end Metalean soundness for `Kernel.nbe.Engine.eval`:**
evaluating a free-variable-free term `e` in a context-independent environment `env1` preserves
`Inv` and produces a value `v` whose logical meaning `r'` is definitionally equal in `Metalean`
to the denoted source expression `(e'{ls}).subst sub`. -/
theorem nbe_eval_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (henv : EnvRep (EngineRd en) env1 σ)
    (hσB : σ.Below en.d.val)
    (henvInd : G.handles.env env1 = .independent)
    (hnf : ¬ HasFree W e)
    (heval : nbe.Engine.eval en env1 e = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok v =>
        ∃ a, ReadsVal (EngineRd en') v a ∧ a.Below en.d.val ∧
          G'.handles.val v = .independent ∧
          (∀ (L : LogicalWorld),
            WorldAgreesC W g (fun c => CEnvNames W.node σ c ∨ CTermNames W.node e c) L →
            ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
              (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat) {m : Nat}
              (Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m)
              (ls : Param ps₀.length → Level L.ps.length) (sub : Subst L.ζ L.ps.length k n)
              (e' : Expr L.ζ ps₀.length k),
              (L.E[Γ] ⊢ ok) →
              RigidDomBelow ρ.rigid en.d.val →
              CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W e i) →
              ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ (fun _ => none) e e' →
              ExprProjTeleOK L.E L.B L.nodes e e' →
              (∃ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T) →
              ∃ r' : Expr L.ζ L.ps.length n,
                RepC W L Γ ρ a r' ∧
                ∀ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T → L.E[Γ] ⊢ (e'{ls}).subst sub ≡ r' : T) := by
  have henvA : (G.handles.env env1).Allows Δ := by rw [henvInd]; trivial
  obtain ⟨G', hp, hout⟩ := engine_eval_sound W hinv henv hσB henvA heval
  refine ⟨G', hp, ?_⟩
  cases r with
  | Err _ => exact hout
  | Ok v =>
    obtain ⟨a, haR, haSc, huV, hev⟩ := hout
    have hoG' : evalOrigin W Δ G'.handles env1 e = .independent := by
      rw [evalOrigin_no_free hnf, hp.ghost.envOrigin henv, henvInd]
    rw [hoG'] at huV hev
    have hvInd : G'.handles.val v = .independent := by
      cases hGv : G'.handles.val v with
      | independent => rfl
      | dependent c =>
        exfalso
        have hfalse := huV { Δ with context := c + 1 } trivial
        rw [hGv] at hfalse
        exact Nat.ne_of_lt (Nat.lt_succ_self c) hfalse.symm
    obtain ⟨Δ', hnl, _, _, _, _, hd⟩ := evidence_independent_derives hp.inv hev
    have hM := derives_sound hkm hd
    refine ⟨a, haR, haSc en.d.val hσB, hvInd, ?_⟩
    intro L hL n Γ ρ ps₀ hnd₀ k m Ξ ls sub e' hΓ hρ hσRep hden hpt hty
    have hL' : WorldAgreesC W g (Form.inputNames W Δ' (.eval σ e a)) L :=
      hL.of_sub (fun c hc => by
        rcases hc with hctx | hcore
        · exact (noLocals_cctxNames_false hnl hctx).elim
        · exact hcore)
    obtain ⟨_, r', hrRep, hrEq⟩ :=
      hM.2 L hL' en.d.val Γ ρ ps₀ hnd₀ k Ξ (fun _ => none) ls sub e'
        hΓ hρ (LocalsPartialOK.of_noLocals hnl) hσB FreeMapSound.empty hσRep hden hpt hty
    exact ⟨r', hrRep, hrEq⟩

/-- **End-to-end Metalean soundness for `Kernel.nbe.Engine.whnf`:**
weak-head normalizing a context-independent value `v` preserves `Inv` and produces a value `out`
whose logical meaning `r'` is definitionally equal in `Metalean` to `v`'s meaning `e`. -/
theorem nbe_whnf_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hread : ReadsVal (EngineRd en) v a)
    (haB : a.Below en.d.val)
    (hvInd : G.handles.val v = .independent)
    (hwhnf : nbe.Engine.whnf en v = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok out =>
        ∃ b, ReadsVal (EngineRd en') out b ∧ b.Below en.d.val ∧
          G'.handles.val out = .independent ∧
          (∀ (L : LogicalWorld),
            WorldAgreesC W g (CValNames W.node a) L →
            ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
              (e : Expr L.ζ L.ps.length n),
              (L.E[Γ] ⊢ ok) →
              RigidDomBelow ρ.rigid en.d.val →
              RepC W L Γ ρ a e →
              (∃ T, L.E[Γ] ⊢ e : T) →
              ∃ r' : Expr L.ζ L.ps.length n,
                RepC W L Γ ρ b r' ∧
                ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ r' : T) := by
  have hvA : (G.handles.val v).Allows Δ := by rw [hvInd]; trivial
  obtain ⟨G', hp, hout⟩ := engine_whnf_sound W hinv hread haB hvA hwhnf
  refine ⟨G', hp, ?_⟩
  cases r with
  | Err _ => exact hout
  | Ok out =>
    obtain ⟨b, hbR, hbSc, huOut, hev⟩ := hout
    rw [hvInd] at huOut hev
    have houtInd : G'.handles.val out = .independent := by
      cases hGo : G'.handles.val out with
      | independent => rfl
      | dependent c =>
        exfalso
        have hfalse := huOut { Δ with context := c + 1 } trivial
        rw [hGo] at hfalse
        exact Nat.ne_of_lt (Nat.lt_succ_self c) hfalse.symm
    obtain ⟨Δ', hnl, _, _, _, _, hd⟩ := evidence_independent_derives hp.inv hev
    have hM := derives_sound hkm hd
    refine ⟨b, hbR, hbSc en.d.val haB, houtInd, ?_⟩
    intro L hL n Γ ρ e hΓ hρ heRep hty
    have hL' : WorldAgreesC W g (Form.inputNames W Δ' (.whnf a b)) L :=
      hL.of_sub (fun c hc => by
        rcases hc with hctx | hcore
        · exact (noLocals_cctxNames_false hnl hctx).elim
        · exact hcore)
    obtain ⟨_, r', hrRep, hrEq⟩ :=
      hM.2 L hL' en.d.val Γ ρ e hΓ hρ (LocalsPartialOK.of_noLocals hnl) haB heRep hty
    exact ⟨r', hrRep, hrEq⟩

/-- **End-to-end Metalean soundness for `Kernel.nbe.Engine.infer` (`check = true`, unconditional):**
full type-checking inference on a free-variable-free term `e` in a safe scope (`Δ.unsafe_ = false`)
produces a denoted Metalean term `e'` and inferred type `T'` with `L.E[Γ] ⊢ e'.subst sub : T'`
and uniqueness across alternate readings `e₂`, with **no** prior typing assumption on `e`. -/
theorem nbe_infer_full_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hsafe : Δ.unsafe_ = false)
    (henv : EnvRep (EngineRd en) env1 σ)
    (hσB : σ.Below en.d.val)
    (hnoSub : σ.noSubst = true)
    (henvInd : G.handles.env env1 = .independent)
    (hnf : ¬ HasFree W e)
    (hinfer : nbe.Engine.infer en true env1 e = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ τ.Below en.d.val ∧
          G'.handles.val t = .independent ∧
          (∀ (L : LogicalWorld),
            WorldAgreesC W g (fun c => CEnvNames W.node σ c ∨ CTermNames W.node e c) L →
            L.ps = Δ.params → L.unsafe_ = false →
            ∀ {n k : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
              (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (sub : Subst L.ζ L.ps.length k n),
              (L.E[Γ] ⊢ ok) →
              CtxEquiv L.E Ξ.toCtx Γ →
              SubstEquiv L.E Γ sub Ξ.letSubst →
              RigidDomBelow ρ.rigid en.d.val →
              ρ.loc = (fun _ => none) →
              CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W e i) →
              ∃ (e' : Expr L.ζ L.ps.length k) (T' : Expr L.ζ L.ps.length n),
                ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) e e' ∧
                ExprProjTeleOK L.E L.B L.nodes e e' ∧
                RepC W L Γ ρ τ T' ∧
                (L.E[Γ] ⊢ e'.subst sub : T') ∧
                (∀ e₂ : Expr L.ζ L.ps.length k,
                  ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) e e₂ →
                  L.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : T')) := by
  have henvA : (G.handles.env env1).Allows Δ := by rw [henvInd]; trivial
  obtain ⟨G', hp, hout⟩ := engine_infer_sound W hinv henv hσB henvA hinfer
  refine ⟨G', hp, ?_⟩
  cases r with
  | Err _ => exact hout
  | Ok t =>
    obtain ⟨τ, hτR, hτSc, huT, hsev⟩ := hout
    simp only [↓reduceIte] at hsev
    have ho : evalOrigin W Δ G.handles env1 e = .independent := by
      rw [evalOrigin_no_free hnf, henvInd]
    rw [ho] at huT hsev
    have htInd : G'.handles.val t = .independent := by
      cases hGt : G'.handles.val t with
      | independent => rfl
      | dependent c =>
        exfalso
        have hfalse := huT { Δ with context := c + 1 } trivial
        rw [hGt] at hfalse
        exact Nat.ne_of_lt (Nat.lt_succ_self c) hfalse.symm
    obtain ⟨Δ', hnl, hps', _, huns', _, hd⟩ := scopedEvidence_independent_derives hp.inv hsev
    have hM := derives_sound hkm hd
    refine ⟨τ, hτR, hτSc en.d.val hσB, htInd, ?_⟩
    intro L hL hLps hLu n k Γ ρ Ξ sub hΓ hctx hsub hρ hρloc hσRep
    have hL' : WorldAgreesC W g (Form.inputNames W Δ' (.infer .full σ e τ)) L :=
      hL.of_sub (fun c hc => by
        rcases hc with hctx' | hcore
        · exact (noLocals_cctxNames_false hnl hctx').elim
        · exact hcore)
    obtain ⟨_, e', T', hden, hpt, hTRep, hty, huniq⟩ :=
      hM.2 (huns'.trans hsafe) L hL' (hLps.trans hps'.symm) hLu
        en.d.val Γ ρ Ξ (fun _ => none) sub hΓ hctx hsub hρ (LocalsOK.of_noLocals hnl) hσB hnoSub
        (hρloc ▸ FreeMapAgrees.empty) hσRep
    exact ⟨e', T', hden, hpt, hTRep, hty, huniq⟩

/-- **End-to-end Metalean soundness for `Kernel.nbe.Engine.infer` (`check = false`, `.io`):**
inference-only mode on a typed term `(e'{ls}).subst sub` returns a type `τ` whose logical meaning
`T'` types `(e'{ls}).subst sub` in `Metalean`. -/
theorem nbe_infer_io_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (henv : EnvRep (EngineRd en) env1 σ)
    (hσB : σ.Below en.d.val)
    (henvInd : G.handles.env env1 = .independent)
    (hnf : ¬ HasFree W e)
    (hinfer : nbe.Engine.infer en false env1 e = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ τ.Below en.d.val ∧
          G'.handles.val t = .independent ∧
          (∀ (L : LogicalWorld),
            WorldAgreesC W g (fun c => CEnvNames W.node σ c ∨ CTermNames W.node e c) L →
            ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
              (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat) {m : Nat}
              (Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m)
              (ls : Param ps₀.length → Level L.ps.length) (sub : Subst L.ζ L.ps.length k n)
              (e' : Expr L.ζ ps₀.length k),
              (L.E[Γ] ⊢ ok) →
              RigidDomBelow ρ.rigid en.d.val →
              CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W e i) →
              ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ (fun _ => none) e e' →
              ExprProjTeleOK L.E L.B L.nodes e e' →
              (∃ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T) →
              ∃ T' : Expr L.ζ L.ps.length n,
                RepC W L Γ ρ τ T' ∧ L.E[Γ] ⊢ (e'{ls}).subst sub : T') := by
  have henvA : (G.handles.env env1).Allows Δ := by rw [henvInd]; trivial
  obtain ⟨G', hp, hout⟩ := engine_infer_sound W hinv henv hσB henvA hinfer
  refine ⟨G', hp, ?_⟩
  cases r with
  | Err _ => exact hout
  | Ok t =>
    obtain ⟨τ, hτR, hτSc, huT, hev⟩ := hout
    simp only [Bool.false_eq_true, ↓reduceIte] at hev
    have ho : evalOrigin W Δ G.handles env1 e = .independent := by
      rw [evalOrigin_no_free hnf, henvInd]
    rw [ho] at huT hev
    have htInd : G'.handles.val t = .independent := by
      cases hGt : G'.handles.val t with
      | independent => rfl
      | dependent c =>
        exfalso
        have hfalse := huT { Δ with context := c + 1 } trivial
        rw [hGt] at hfalse
        exact Nat.ne_of_lt (Nat.lt_succ_self c) hfalse.symm
    obtain ⟨Δ', hnl, _, _, _, _, hd⟩ := evidence_independent_derives hp.inv hev
    have hM := derives_sound hkm hd
    refine ⟨τ, hτR, hτSc en.d.val hσB, htInd, ?_⟩
    intro L hL n Γ ρ ps₀ hnd₀ k m Ξ ls sub e' hΓ hρ hσRep hden hpt hty
    have hL' : WorldAgreesC W g (Form.inputNames W Δ' (.infer .io σ e τ)) L :=
      hL.of_sub (fun c hc => by
        rcases hc with hctx' | hcore
        · exact (noLocals_cctxNames_false hnl hctx').elim
        · exact hcore)
    obtain ⟨_, T', hTRep, hty'⟩ :=
      hM.2 L hL' en.d.val Γ ρ ps₀ hnd₀ k Ξ (fun _ => none) ls sub e'
        hΓ hρ (LocalsPartialOK.of_noLocals hnl) hσB FreeMapSound.empty hσRep hden hpt hty
    exact ⟨T', hTRep, hty'⟩

private theorem convSpec_metalean_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    {fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result Bool nbe.Fail) × nbe.Engine)}
    (hspec : ConvTypesSpec W fn)
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax)
    (hy : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val)
    (hayB : ay.Below en.d.val)
    (hxInd : G.handles.val x = .independent)
    (hyInd : G.handles.val y = .independent)
    (hcall : fn en x y = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      (r = .Ok true →
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (fun c => CValNames W.node ax c ∨ CValNames W.node ay c) L →
          ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
            (e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n),
            (L.E[Γ] ⊢ ok) →
            RigidDomBelow ρ.rigid en.d.val →
            RepC W L Γ ρ ax e₁ →
            RepC W L Γ ρ ay e₂ →
            (L.E[Γ] ⊢ e₁ : T₁) →
            (L.E[Γ] ⊢ e₂ : T₂) →
            L.E[Γ] ⊢ e₁ ≡ e₂ : T₁) := by
  have hxA : (G.handles.val x).Allows Δ := by rw [hxInd]; trivial
  have hyA : (G.handles.val y).Allows Δ := by rw [hyInd]; trivial
  obtain ⟨G', hp, hout⟩ := hspec hinv hx hy haxB hayB hxA hyA hcall
  refine ⟨G', hp, fun hOk => ?_⟩
  subst hOk
  have hcev := hout rfl
  rw [hxInd, hyInd] at hcev
  obtain ⟨Δ', hnl, hder⟩ := conversionEvidence_independent_derives hp.inv hcev
  intro L hL n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ he₁ he₂ hty₁ hty₂
  rcases hder with hd | hd
  · have hM := derives_sound hkm hd
    have hL' : WorldAgreesC W g (Form.inputNames W Δ' (.conv ax ay)) L :=
      hL.of_sub (fun c hc => by
        rcases hc with hctx | hcore
        · exact (noLocals_cctxNames_false hnl hctx).elim
        · exact hcore)
    exact hM L hL' en.d.val Γ ρ e₁ e₂ T₁ T₂ hΓ hρ (LocalsPartialOK.of_noLocals hnl) haxB hayB he₁ he₂ hty₁ hty₂
  · have hM := derives_sound hkm hd
    have hL' : WorldAgreesC W g (Form.inputNames W Δ' (.conv ay ax)) L :=
      hL.of_sub (fun c hc => by
        rcases hc with hctx | hcore
        · exact (noLocals_cctxNames_false hnl hctx).elim
        · exact hcore.symm)
    have h21 := hM L hL' en.d.val Γ ρ e₂ e₁ T₂ T₁ hΓ hρ (LocalsPartialOK.of_noLocals hnl) hayB haxB he₂ he₁ hty₂ hty₁
    exact Defeq.retype L.hE hΓ h21.symm hty₁

/-- **End-to-end Metalean soundness for `Kernel.nbe.Engine.conv`:**
when `Engine::conv` returns `Ok true` on two context-independent values `x, y`, any typed Metalean
expressions `e₁ : T₁`, `e₂ : T₂` they represent are definitionally equal (`L.E[Γ] ⊢ e₁ ≡ e₂ : T₁`). -/
theorem nbe_conv_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax)
    (hy : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val)
    (hayB : ay.Below en.d.val)
    (hxInd : G.handles.val x = .independent)
    (hyInd : G.handles.val y = .independent)
    (hconv : nbe.Engine.conv en x y = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      (r = .Ok true →
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (fun c => CValNames W.node ax c ∨ CValNames W.node ay c) L →
          ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
            (e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n),
            (L.E[Γ] ⊢ ok) →
            RigidDomBelow ρ.rigid en.d.val →
            RepC W L Γ ρ ax e₁ →
            RepC W L Γ ρ ay e₂ →
            (L.E[Γ] ⊢ e₁ : T₁) →
            (L.E[Γ] ⊢ e₂ : T₂) →
            L.E[Γ] ⊢ e₁ ≡ e₂ : T₁) :=
  convSpec_metalean_sound (engine_conv_sound W) hkm hinv hx hy haxB hayB hxInd hyInd hconv

/-- **End-to-end Metalean soundness for `Kernel.nbe.Engine.conv_types`:**
when `Engine::conv_types` returns `Ok true` on two context-independent values `x, y`, any typed
Metalean expressions `e₁ : T₁`, `e₂ : T₂` they represent are definitionally equal (`L.E[Γ] ⊢ e₁ ≡ e₂ : T₁`),
and in particular `L.E[Γ] ⊢ e₁ ≡ e₂ typ` whenever both are well-typed types. -/
theorem nbe_conv_types_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax)
    (hy : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val)
    (hayB : ay.Below en.d.val)
    (hxInd : G.handles.val x = .independent)
    (hyInd : G.handles.val y = .independent)
    (hconv : nbe.Engine.conv_types en x y = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      (r = .Ok true →
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (fun c => CValNames W.node ax c ∨ CValNames W.node ay c) L →
          ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
            (e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n),
            (L.E[Γ] ⊢ ok) →
            RigidDomBelow ρ.rigid en.d.val →
            RepC W L Γ ρ ax e₁ →
            RepC W L Γ ρ ay e₂ →
            (L.E[Γ] ⊢ e₁ : T₁) →
            (L.E[Γ] ⊢ e₂ : T₂) →
            L.E[Γ] ⊢ e₁ ≡ e₂ : T₁) :=
  convSpec_metalean_sound (engine_conv_types_sound W) hkm hinv hx hy haxB hayB hxInd hyInd hconv

/-- **End-to-end Metalean soundness for `Kernel.nbe.Engine.check_telescope`:**
when `Engine::check_telescope en ty = Result.ok (.Ok l, en')` on a free-variable-free telescope `ty`
in a safe scope (`Δ.unsafe_ = false`), `ty` denotes a closed Metalean type `e'` with
`L.E[Γ] ⊢ e'.wkClosed : .sort lv` at the exact universe level `lv` denoted by `l`. -/
theorem nbe_check_telescope_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {ty : U32}
    {r : core.result.Result U32 nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hsafe : Δ.unsafe_ = false)
    (hnf : ¬ HasFree W ty)
    (hct : nbe.Engine.check_telescope en ty = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ∀ l, r = .Ok l →
        ∃ u, (EngineRd en').LvlReads l u ∧
          ∀ (L : LogicalWorld),
            WorldAgreesC W g (CTermNames W.node ty) L →
            L.ps = Δ.params → L.unsafe_ = false →
            ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n),
              (L.E[Γ] ⊢ ok) →
              ∃ (lv : Level L.ps.length) (e' : Expr L.ζ L.ps.length 0),
                LvlDenotes L.ps u lv ∧
                ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty e' ∧
                ExprProjTeleOK L.E L.B L.nodes ty e' ∧
                (L.E[Γ] ⊢ e'.wkClosed : .sort lv) ∧
                (∀ e₂ : Expr L.ζ L.ps.length 0,
                  ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty e₂ →
                  L.E[Γ] ⊢ e'.wkClosed ≡ e₂.wkClosed : .sort lv) := by
  obtain ⟨G', hp, hout, -⟩ := check_telescope_sound W hinv hct
  refine ⟨G', hp, fun l hl => ?_⟩
  obtain ⟨τ, u, huR, hinfEv, hwhEv⟩ := hout l hl
  have ho : evalOrigin W Δ G.handles nbe.ROOT ty = .independent := by
    rw [evalOrigin_no_free hnf, hinv.cache.substRootsOrigin.1]
  rw [ho] at hinfEv hwhEv
  obtain ⟨Δ₁, hnl₁, hps₁, _, huns₁, _, hdInf⟩ := scopedEvidence_independent_derives hp.inv hinfEv
  obtain ⟨Δ₂, hnl₂, _, _, _, _, hdWh⟩ := evidence_independent_derives hp.inv hwhEv
  have hMInf := derives_sound hkm hdInf
  have hMWh := derives_sound hkm hdWh
  refine ⟨u, huR, fun L hL hLps hLu n Γ hΓ => ?_⟩
  have hL₁ : WorldAgreesC W g (Form.inputNames W Δ₁ (.infer .full CEnv.empty ty τ)) L :=
    hL.of_sub (fun c hc => by
      rcases hc with hctx | hce | hct'
      · exact (noLocals_cctxNames_false hnl₁ hctx).elim
      · exact (cenvNames_empty_false hce).elim
      · exact hct')
  let ρ₀ : VarMap L.ζ L.ps.length 0 := VarMap.empty
  have hβ₀ : RigidDomBelow ρ₀.rigid 0 := fun _ h => (h rfl).elim
  obtain ⟨hτB, e', T', hden, hpt, hTRep, hty, huniq⟩ :=
    hMInf.2 (huns₁.trans hsafe) L hL₁ (hLps.trans hps₁.symm) hLu
      0 .nil ρ₀ .nil (fun _ => none) Fin.elim0 .nil CtxEquiv.nil (fun v => v.elim0)
      hβ₀ (LocalsOK.of_noLocals hnl₁) cenvBelow_empty rfl FreeMapAgrees.empty (cenvRepOn_empty _)
  have hL₂ : WorldAgreesC W g (Form.inputNames W Δ₂ (.whnf τ (.sort u))) L :=
    hL₁.mono (fun c hc => by
      rcases hc with hctx | hcv
      · exact (noLocals_cctxNames_false hnl₂ hctx).elim
      · exact hMInf.1.1 c hcv)
  obtain ⟨uT, hTsort⟩ := hty.regular
  obtain ⟨_, s', hsRep, hsEq⟩ :=
    hMWh.2 L hL₂ 0 .nil ρ₀ T' .nil hβ₀ (LocalsPartialOK.of_noLocals hnl₂) hτB hTRep ⟨.sort uT, hTsort⟩
  cases hsRep with
  | @sort _ lv hlv =>
    have hTsEq := hsEq (.sort uT) hTsort
    have heSort0 : L.E[.nil] ⊢ e' : .sort lv := by
      rw [← subst_elim0_zero e']
      exact Defeq.defeqDF hTsEq hty
    have heSort : L.E[Γ] ⊢ e'.wkClosed : .sort lv := by
      simpa [Expr.wkClosed] using Defeq.wkClosed_defeq (Γ := Γ) hΓ heSort0
    refine ⟨lv, e', hlv, hden, hpt, heSort, fun e₂ hden₂ => ?_⟩
    have huniq0 : L.E[.nil] ⊢ e' ≡ e₂ : .sort lv := by
      have h := Defeq.defeqDF hTsEq (huniq e₂ hden₂)
      rwa [subst_elim0_zero, subst_elim0_zero] at h
    simpa [Expr.wkClosed] using Defeq.wkClosed_defeq (Γ := Γ) hΓ huniq0

/-- **End-to-end Metalean soundness for `Kernel.nbe.Engine.check_value`:**
composes `OuterNbe.check_value_sound` with `derives_sound`, yielding `MotiveCheckValue` for every
frame (including open checker locals) matching `G'.locals` at `Δ.context` and `Δ.scope`. -/
theorem nbe_check_value_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {value ty : U32}
    {r : core.result.Result Bool nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hcv : nbe.Engine.check_value en value ty = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      (r = .Ok true →
        ∀ Δ' : Ctx,
          FrameCurrent Δ' G'.locals →
          Δ'.context = Δ.context →
          Δ'.params = Δ.params →
          Δ'.scope = Δ.scope →
          Δ'.unsafe_ = Δ.unsafe_ →
          Δ'.partial_ = Δ.partial_ →
          MotiveCheckValue W g Δ' true CEnv.empty value ty) := by
  obtain ⟨G', hp, hout, -⟩ := check_value_sound W hinv hcv
  refine ⟨G', hp, fun hOk Δ' hcur hctx hps hsc hu hpa => ?_⟩
  obtain ⟨info, hinfo, hder⟩ := hout hOk
  rw [hp.inv.frame.scopeEntry] at hinfo
  cases hinfo
  exact derives_sound hkm (hder Δ' hcur hps hsc hu hpa hctx)

/-! ### 3. Fresh-Engine Corollaries (`Engine::new` → `Metalean`)

These corollaries eliminate `Inv`, `Ghost`, `Ctx`, and `Derives` completely from the statement,
connecting `Store::default` / `Store::for_context` + `Engine::new` + `Engine::infer` /
`Engine::check_telescope` directly to closed Metalean typing judgments `L.E[.nil] ⊢ e' : T'`. -/

/-- **Fresh-engine headline theorem (`Store::default` + `Engine::new` + `Engine::infer`):**
on a freshly initialized safe engine, `Engine::infer en true nbe.ROOT e = Result.ok (.Ok t, en')` on any
free-variable-free term `e` implies that `e` denotes a closed Metalean term `e'` well-typed at `T'`
in the empty context `L.E[.nil] ⊢ e' : T'`. -/
theorem engine_new_infer_full_sound {cfg : limits.Config} {W : World} {g : GenContextC}
    {t : term.Terms} {frozen : Option term.Frozen}
    {env : env.Environment} {context : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {partial_ : Bool}
    {en en' : nbe.Engine} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hdef : nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s)
    (hnew : nbe.Engine.new cfg t frozen env context s params false partial_ = Result.ok en)
    (hw : WorldMatches W en)
    (hnf : ¬ HasFree W e)
    (hinfer : nbe.Engine.infer en true nbe.ROOT e = Result.ok (r, en')) :
    ∀ v, r = .Ok v →
      ∃ τ, ReadsVal (EngineRd en') v τ ∧
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (CTermNames W.node e) L →
          L.ps = params.val → L.unsafe_ = false →
          ∃ (e' T' : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e' ∧
            ExprProjTeleOK L.E L.B L.nodes e e' ∧
            RepC W L .nil VarMap.empty τ T' ∧
            (L.E[.nil] ⊢ e' : T') ∧
            (∀ e₂ : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₂ →
              L.E[.nil] ⊢ e' ≡ e₂ : T') := by
  obtain ⟨G, Δ, hinv, _, _, _, _, hΔps, _, hΔuns, _, hd0⟩ := engine_new_default_inv hdef hnew hw
  have hroot : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootInd : G.handles.env nbe.ROOT = .independent := hinv.cache.substRootsOrigin.1
  obtain ⟨G', _, hout⟩ :=
    nbe_infer_full_sound hkm hinv hΔuns hroot cenvBelow_empty rfl hrootInd hnf hinfer
  intro v hv
  subst hv
  obtain ⟨τ, hτR, _, _, hM⟩ := hout
  refine ⟨τ, hτR, fun L hL hLps hLu => ?_⟩
  have hL' : WorldAgreesC W g (fun c => CEnvNames W.node CEnv.empty c ∨ CTermNames W.node e c) L :=
    hL.of_sub (fun c hc => by rcases hc with hce | hct; exact (cenvNames_empty_false hce).elim; exact hct)
  have hβ : RigidDomBelow (VarMap.empty (ζ := L.ζ) (ℓ := L.ps.length) (n := 0)).rigid en.d.val :=
    fun _ h => (h rfl).elim
  obtain ⟨e', T', hden, hpt, hTRep, hty, huniq⟩ :=
    hM L hL' (hLps.trans hΔps.symm) hLu .nil VarMap.empty .nil Fin.elim0
      .nil CtxEquiv.nil (fun v => v.elim0) hβ rfl (cenvRepOn_empty _)
  rw [subst_elim0_zero] at hty
  exact ⟨e', T', hden, hpt, hTRep, hty, fun e₂ hden₂ => by
    have h := huniq e₂ hden₂
    rwa [subst_elim0_zero, subst_elim0_zero] at h⟩

/-- **Fresh-engine headline theorem (`Store::default` + `Engine::new` + `Engine::check_telescope`):**
on a freshly initialized safe engine, `Engine::check_telescope en ty = Result.ok (.Ok l, en')` on any
free-variable-free telescope `ty` implies `L.E[.nil] ⊢ e' : .sort lv` at the universe level `lv`
denoted by `l`. -/
theorem engine_new_check_telescope_sound {cfg : limits.Config} {W : World} {g : GenContextC}
    {t : term.Terms} {frozen : Option term.Frozen}
    {env : env.Environment} {context : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {partial_ : Bool}
    {en en' : nbe.Engine} {ty : U32} {r : core.result.Result U32 nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hdef : nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s)
    (hnew : nbe.Engine.new cfg t frozen env context s params false partial_ = Result.ok en)
    (hw : WorldMatches W en)
    (hnf : ¬ HasFree W ty)
    (hct : nbe.Engine.check_telescope en ty = Result.ok (r, en')) :
    ∀ l, r = .Ok l →
      ∃ u, (EngineRd en').LvlReads l u ∧
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (CTermNames W.node ty) L →
          L.ps = params.val → L.unsafe_ = false →
          ∃ (lv : Level L.ps.length) (e' : Expr L.ζ L.ps.length 0),
            LvlDenotes L.ps u lv ∧
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty e' ∧
            ExprProjTeleOK L.E L.B L.nodes ty e' ∧
            (L.E[.nil] ⊢ e' : .sort lv) ∧
            (∀ e₂ : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty e₂ →
              L.E[.nil] ⊢ e' ≡ e₂ : .sort lv) := by
  obtain ⟨G, Δ, hinv, _, _, _, _, hΔps, _, hΔuns, _, _⟩ := engine_new_default_inv hdef hnew hw
  obtain ⟨G', _, hout⟩ := nbe_check_telescope_sound hkm hinv hΔuns hnf hct
  intro l hl
  obtain ⟨u, huR, hM⟩ := hout l hl
  refine ⟨u, huR, fun L hL hLps hLu => ?_⟩
  obtain ⟨lv, e', hlv, hden, hpt, hty, huniq⟩ :=
    hM L hL (hLps.trans hΔps.symm) hLu .nil .nil
  rw [wkClosed_zero] at hty
  exact ⟨lv, e', hlv, hden, hpt, hty, fun e₂ hden₂ => by
    have h := huniq e₂ hden₂
    rwa [wkClosed_zero, wkClosed_zero] at h⟩

/-- **Reused-store headline theorem (`Store::for_context` → `Store::new_local_context` → `Engine::new`
→ `Engine::infer`):** matches the real `Checker::with_safety` declaration-checking pipeline,
using the generation for value storage and the recorded head key for native verdicts. -/
theorem engine_new_for_context_infer_full_sound {cfg : limits.Config} {W : World} {g : GenContextC} {G0 : Ghost}
    {t : term.Terms} {frozen : Option term.Frozen}
    {env : env.Environment} {context : synthetic.Context}
    {s0 s1 s2 : nbe.Store}
    {params : alloc.vec.Vec U32} {partial_ : Bool}
    {en en' : nbe.Engine} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv0 : (s0.generation = none ∨ s0.generation = some context.generation) →
      ∃ vs, StoreInv W G0 { s0 with native := vs } env)
    (hnat : synthetic.Context.impl.known context = Result.ok s0.verdict_known → NativeOK W ⟨s0, env⟩)
    (hfc : nbe.Store.for_context s0 context = Result.ok s1)
    (hnlc : nbe.Store.new_local_context s1 = Result.ok s2)
    (hnew : nbe.Engine.new cfg t frozen env context s2 params false partial_ = Result.ok en)
    (hw : WorldMatches W en)
    (hnf : ¬ HasFree W e)
    (hinfer : nbe.Engine.infer en true nbe.ROOT e = Result.ok (r, en')) :
    ∀ v, r = .Ok v →
      ∃ τ, ReadsVal (EngineRd en') v τ ∧
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (CTermNames W.node e) L →
          L.ps = params.val → L.unsafe_ = false →
          ∃ (e' T' : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e' ∧
            ExprProjTeleOK L.E L.B L.nodes e e' ∧
            RepC W L .nil VarMap.empty τ T' ∧
            (L.E[.nil] ⊢ e' : T') ∧
            (∀ e₂ : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₂ →
              L.E[.nil] ⊢ e' ≡ e₂ : T') := by
  obtain ⟨G, Δ, hinv, _, _, _, _, hΔps, _, hΔuns, _, _, _⟩ :=
    engine_new_for_context_inv hinv0 hnat hfc hnlc hnew hw
  have hroot : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootInd : G.handles.env nbe.ROOT = .independent := hinv.cache.substRootsOrigin.1
  obtain ⟨G', _, hout⟩ :=
    nbe_infer_full_sound hkm hinv hΔuns hroot cenvBelow_empty rfl hrootInd hnf hinfer
  intro v hv
  subst hv
  obtain ⟨τ, hτR, _, _, hM⟩ := hout
  refine ⟨τ, hτR, fun L hL hLps hLu => ?_⟩
  have hL' : WorldAgreesC W g (fun c => CEnvNames W.node CEnv.empty c ∨ CTermNames W.node e c) L :=
    hL.of_sub (fun c hc => by rcases hc with hce | hct; exact (cenvNames_empty_false hce).elim; exact hct)
  have hβ : RigidDomBelow (VarMap.empty (ζ := L.ζ) (ℓ := L.ps.length) (n := 0)).rigid en.d.val :=
    fun _ h => (h rfl).elim
  obtain ⟨e', T', hden, hpt, hTRep, hty, huniq⟩ :=
    hM L hL' (hLps.trans hΔps.symm) hLu .nil VarMap.empty .nil Fin.elim0
      .nil CtxEquiv.nil (fun v => v.elim0) hβ rfl (cenvRepOn_empty _)
  rw [subst_elim0_zero] at hty
  exact ⟨e', T', hden, hpt, hTRep, hty, fun e₂ hden₂ => by
    have h := huniq e₂ hden₂
    rwa [subst_elim0_zero, subst_elim0_zero] at h⟩

/-- **Reused-store headline theorem (`Store::for_context` → `Store::new_local_context` → `Engine::new`
→ `Engine::check_telescope`):** matches `Checker::with_safety` on declaration types. -/
theorem engine_new_for_context_check_telescope_sound {cfg : limits.Config} {W : World} {g : GenContextC} {G0 : Ghost}
    {t : term.Terms} {frozen : Option term.Frozen}
    {env : env.Environment} {context : synthetic.Context}
    {s0 s1 s2 : nbe.Store}
    {params : alloc.vec.Vec U32} {partial_ : Bool}
    {en en' : nbe.Engine} {ty : U32} {r : core.result.Result U32 nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv0 : (s0.generation = none ∨ s0.generation = some context.generation) →
      ∃ vs, StoreInv W G0 { s0 with native := vs } env)
    (hnat : synthetic.Context.impl.known context = Result.ok s0.verdict_known → NativeOK W ⟨s0, env⟩)
    (hfc : nbe.Store.for_context s0 context = Result.ok s1)
    (hnlc : nbe.Store.new_local_context s1 = Result.ok s2)
    (hnew : nbe.Engine.new cfg t frozen env context s2 params false partial_ = Result.ok en)
    (hw : WorldMatches W en)
    (hnf : ¬ HasFree W ty)
    (hct : nbe.Engine.check_telescope en ty = Result.ok (r, en')) :
    ∀ l, r = .Ok l →
      ∃ u, (EngineRd en').LvlReads l u ∧
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (CTermNames W.node ty) L →
          L.ps = params.val → L.unsafe_ = false →
          ∃ (lv : Level L.ps.length) (e' : Expr L.ζ L.ps.length 0),
            LvlDenotes L.ps u lv ∧
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty e' ∧
            ExprProjTeleOK L.E L.B L.nodes ty e' ∧
            (L.E[.nil] ⊢ e' : .sort lv) ∧
            (∀ e₂ : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty e₂ →
              L.E[.nil] ⊢ e' ≡ e₂ : .sort lv) := by
  obtain ⟨G, Δ, hinv, _, _, _, _, hΔps, _, hΔuns, _, _, _⟩ :=
    engine_new_for_context_inv hinv0 hnat hfc hnlc hnew hw
  obtain ⟨G', _, hout⟩ := nbe_check_telescope_sound hkm hinv hΔuns hnf hct
  intro l hl
  obtain ⟨u, huR, hM⟩ := hout l hl
  refine ⟨u, huR, fun L hL hLps hLu => ?_⟩
  obtain ⟨lv, e', hlv, hden, hpt, hty, huniq⟩ :=
    hM L hL (hLps.trans hΔps.symm) hLu .nil .nil
  rw [wkClosed_zero] at hty
  exact ⟨lv, e', hlv, hden, hpt, hty, fun e₂ hden₂ => by
    have h := huniq e₂ hden₂
    rwa [wkClosed_zero, wkClosed_zero] at h⟩

/-! ### 4. Open-Local End-to-End Metalean Soundness (`Kernel.nbe.Engine`)

These theorems lift the `NoLocals` and `¬ HasFree` restrictions completely, giving direct
Metalean soundness for `Engine::eval`, `Engine::whnf`, `Engine::infer` (both `.full` and `.io`),
`Engine::conv`, and `Engine::conv_types` under arbitrary ambient checker locals (`LocalsOK` /
`LocalsPartialOK`) and free-variable assignments (`FreeMapAgrees` / `FreeMapSound`). -/

private theorem allows_with_locals {o : LocalOrigin} {Δ : Ctx} {T : LocalTable}
    (h : o.Allows Δ) : o.Allows { Δ with locals := T Δ.context } := by
  cases o with
  | independent => trivial
  | dependent _ => exact h

private theorem join_allows_with_locals {o₁ o₂ : LocalOrigin} {Δ : Ctx} {T : LocalTable}
    (h1 : o₁.Allows Δ) (h2 : o₂.Allows Δ) :
    (o₁.join o₂).Allows { Δ with locals := T Δ.context } := by
  cases o₁ <;> cases o₂ <;> simp [LocalOrigin.join, LocalOrigin.Allows] at h1 h2 ⊢ <;> assumption

private theorem evalOrigin_allows_with_locals {W : World} {Δ : Ctx} {H : Handles}
    {env : nbe.EnvId} {e : U32} {T : LocalTable}
    (h : (H.env env).Allows Δ) :
    (evalOrigin W Δ H env e).Allows { Δ with locals := T Δ.context } := by
  unfold evalOrigin
  split
  · rfl
  · exact allows_with_locals h

/-- **Open-local end-to-end Metalean soundness for `Kernel.nbe.Engine.eval`:**
evaluating an arbitrary term `e` (possibly containing `.Free` variables) in an ambient-local
environment `env1` preserves `Inv` and produces a value `a` whose Metalean reading `r'` is
definitionally equal to `(e'{ls}).subst sub` under any `LocalsPartialOK` / `FreeMapSound`. -/
theorem nbe_eval_locals_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (henv : EnvRep (EngineRd en) env1 σ)
    (hσB : σ.Below en.d.val)
    (henvA : (G.handles.env env1).Allows Δ)
    (heval : nbe.Engine.eval en env1 e = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok v =>
        ∃ a, ReadsVal (EngineRd en') v a ∧ a.Below en.d.val ∧
          (G'.handles.val v).Allows Δ' ∧
          (∀ (L : LogicalWorld),
            WorldAgreesC W g (Form.inputNames W Δ' (.eval σ e a)) L →
            ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
              (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat) {m : Nat}
              (Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m) (φ : U32 → Option (Var k))
              (ls : Param ps₀.length → Level L.ps.length) (sub : Subst L.ζ L.ps.length k n)
              (e' : Expr L.ζ ps₀.length k),
              (L.E[Γ] ⊢ ok) →
              RigidDomBelow ρ.rigid en.d.val →
              LocalsPartialOK W L Γ ρ Δ'.locals →
              FreeMapSound ρ.loc φ sub →
              CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W e i) →
              ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ e e' →
              ExprProjTeleOK L.E L.B L.nodes e e' →
              (∃ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T) →
              ∃ r' : Expr L.ζ L.ps.length n,
                RepC W L Γ ρ a r' ∧
                ∀ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T → L.E[Γ] ⊢ (e'{ls}).subst sub ≡ r' : T) := by
  obtain ⟨G', hp, hout⟩ := engine_eval_sound W hinv henv hσB henvA heval
  refine ⟨G', hp, ?_⟩
  cases r with
  | Err _ => exact hout
  | Ok v =>
    obtain ⟨a, haR, haSc, huV, hev⟩ := hout
    let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
    have henvA' : (G'.handles.env env1).Allows Δ := by
      rw [hp.ghost.envOrigin henv]; exact henvA
    have hoA : (evalOrigin W Δ G'.handles env1 e).Allows Δ' :=
      evalOrigin_allows_with_locals henvA'
    have hM := derives_sound hkm (hev Δ' (fun _ => rfl) hoA)
    refine ⟨a, haR, haSc en.d.val hσB, huV Δ' hoA, ?_⟩
    intro L hL n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hfm hσRep hden hpt hty
    obtain ⟨_, r', hrRep, hrEq⟩ :=
      hM.2 L hL en.d.val Γ ρ ps₀ hnd₀ k Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσRep hden hpt hty
    exact ⟨r', hrRep, hrEq⟩

/-- **Open-local end-to-end Metalean soundness for `Kernel.nbe.Engine.whnf`:**
weak-head normalizing any value `v` usable in the current local context preserves `Inv` and
produces a value `b` whose Metalean reading `r'` is definitionally equal to `v`'s reading `e`
under any `LocalsPartialOK`. -/
theorem nbe_whnf_locals_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hread : ReadsVal (EngineRd en) v a)
    (haB : a.Below en.d.val)
    (hvA : (G.handles.val v).Allows Δ)
    (hwhnf : nbe.Engine.whnf en v = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok out =>
        ∃ b, ReadsVal (EngineRd en') out b ∧ b.Below en.d.val ∧
          (G'.handles.val out).Allows Δ' ∧
          (∀ (L : LogicalWorld),
            WorldAgreesC W g (Form.inputNames W Δ' (.whnf a b)) L →
            ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
              (e : Expr L.ζ L.ps.length n),
              (L.E[Γ] ⊢ ok) →
              RigidDomBelow ρ.rigid en.d.val →
              LocalsPartialOK W L Γ ρ Δ'.locals →
              RepC W L Γ ρ a e →
              (∃ T, L.E[Γ] ⊢ e : T) →
              ∃ r' : Expr L.ζ L.ps.length n,
                RepC W L Γ ρ b r' ∧
                ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ r' : T) := by
  obtain ⟨G', hp, hout⟩ := engine_whnf_sound W hinv hread haB hvA hwhnf
  refine ⟨G', hp, ?_⟩
  cases r with
  | Err _ => exact hout
  | Ok out =>
    obtain ⟨b, hbR, hbSc, huOut, hev⟩ := hout
    let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
    have hvA' : (G.handles.val v).Allows Δ' := allows_with_locals hvA
    have hM := derives_sound hkm (hev Δ' (fun _ => rfl) hvA')
    refine ⟨b, hbR, hbSc en.d.val haB, huOut Δ' hvA', ?_⟩
    intro L hL n Γ ρ e hΓ hρ hloc heRep hty
    obtain ⟨_, r', hrRep, hrEq⟩ := hM.2 L hL en.d.val Γ ρ e hΓ hρ hloc haB heRep hty
    exact ⟨r', hrRep, hrEq⟩

/-- **Open-local end-to-end Metalean soundness for `Kernel.nbe.Engine.infer` (`check = true`, unconditional):**
full type-checking inference on an arbitrary term `e` (possibly containing `.Free` variables) in a
safe scope with open checker locals produces a denoted Metalean term `e'` and inferred type `T'`
with `L.E[Γ] ⊢ e'.subst sub : T'` and alternate-reading agreement under any `LocalsOK` and
`FreeMapAgrees`, with **no** prior typing assumption on `e`. -/
theorem nbe_infer_full_locals_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hsafe : Δ.unsafe_ = false)
    (henv : EnvRep (EngineRd en) env1 σ)
    (hσB : σ.Below en.d.val)
    (hnoSub : σ.noSubst = true)
    (henvA : (G.handles.env env1).Allows Δ)
    (hinfer : nbe.Engine.infer en true env1 e = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ τ.Below en.d.val ∧
          (G'.handles.val t).Allows Δ' ∧
          (∀ (L : LogicalWorld),
            WorldAgreesC W g (Form.inputNames W Δ' (.infer .full σ e τ)) L →
            L.ps = Δ.params → L.unsafe_ = false →
            ∀ {n k : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
              (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k))
              (sub : Subst L.ζ L.ps.length k n),
              (L.E[Γ] ⊢ ok) →
              CtxEquiv L.E Ξ.toCtx Γ →
              SubstEquiv L.E Γ sub Ξ.letSubst →
              RigidDomBelow ρ.rigid en.d.val →
              LocalsOK W L Γ ρ Δ'.locals →
              FreeMapAgrees ρ.loc φ sub →
              CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W e i) →
              ∃ (e' : Expr L.ζ L.ps.length k) (T' : Expr L.ζ L.ps.length n),
                ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' ∧
                ExprProjTeleOK L.E L.B L.nodes e e' ∧
                RepC W L Γ ρ τ T' ∧
                (L.E[Γ] ⊢ e'.subst sub : T') ∧
                (∀ e₂ : Expr L.ζ L.ps.length k,
                  ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e₂ →
                  L.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : T')) := by
  obtain ⟨G', hp, hout⟩ := engine_infer_sound W hinv henv hσB henvA hinfer
  refine ⟨G', hp, ?_⟩
  cases r with
  | Err _ => exact hout
  | Ok t =>
    obtain ⟨τ, hτR, hτSc, huT, hsev⟩ := hout
    simp only [↓reduceIte] at hsev
    let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
    have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ' :=
      evalOrigin_allows_with_locals henvA
    obtain ⟨info, hinfo, hder⟩ := hsev
    rw [hp.inv.frame.scopeEntry] at hinfo
    cases hinfo
    have hM := derives_sound hkm (hder Δ' (fun _ => rfl) rfl rfl rfl rfl hoA)
    refine ⟨τ, hτR, hτSc en.d.val hσB, huT Δ' hoA, ?_⟩
    intro L hL hLps hLu n k Γ ρ Ξ φ sub hΓ hctx hsub hρ hloc hfm hσRep
    obtain ⟨_, e', T', hden, hpt, hTRep, hty, huniq⟩ :=
      hM.2 hsafe L hL hLps hLu en.d.val Γ ρ Ξ φ sub hΓ hctx hsub hρ hloc hσB hnoSub hfm hσRep
    exact ⟨e', T', hden, hpt, hTRep, hty, huniq⟩

/-- **Open-local end-to-end Metalean soundness for `Kernel.nbe.Engine.infer` (`check = false`, `.io`):**
inference-only mode on a typed term `(e'{ls}).subst sub` with open locals returns a type `τ` whose
Metalean reading `T'` types `(e'{ls}).subst sub`. -/
theorem nbe_infer_io_locals_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (henv : EnvRep (EngineRd en) env1 σ)
    (hσB : σ.Below en.d.val)
    (henvA : (G.handles.env env1).Allows Δ)
    (hinfer : nbe.Engine.infer en false env1 e = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
      match r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ τ.Below en.d.val ∧
          (G'.handles.val t).Allows Δ' ∧
          (∀ (L : LogicalWorld),
            WorldAgreesC W g (Form.inputNames W Δ' (.infer .io σ e τ)) L →
            ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
              (ps₀ : List U32) (hnd₀ : ps₀.Nodup) (k : Nat) {m : Nat}
              (Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m) (φ : U32 → Option (Var k))
              (ls : Param ps₀.length → Level L.ps.length) (sub : Subst L.ζ L.ps.length k n)
              (e' : Expr L.ζ ps₀.length k),
              (L.E[Γ] ⊢ ok) →
              RigidDomBelow ρ.rigid en.d.val →
              LocalsPartialOK W L Γ ρ Δ'.locals →
              FreeMapSound ρ.loc φ sub →
              CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W e i) →
              ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ e e' →
              ExprProjTeleOK L.E L.B L.nodes e e' →
              (∃ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T) →
              ∃ T' : Expr L.ζ L.ps.length n,
                RepC W L Γ ρ τ T' ∧ L.E[Γ] ⊢ (e'{ls}).subst sub : T') := by
  obtain ⟨G', hp, hout⟩ := engine_infer_sound W hinv henv hσB henvA hinfer
  refine ⟨G', hp, ?_⟩
  cases r with
  | Err _ => exact hout
  | Ok t =>
    obtain ⟨τ, hτR, hτSc, huT, hev⟩ := hout
    simp only [Bool.false_eq_true, ↓reduceIte] at hev
    let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
    have hoA : (evalOrigin W Δ G.handles env1 e).Allows Δ' :=
      evalOrigin_allows_with_locals henvA
    have hM := derives_sound hkm (hev Δ' (fun _ => rfl) hoA)
    refine ⟨τ, hτR, hτSc en.d.val hσB, huT Δ' hoA, ?_⟩
    intro L hL n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hfm hσRep hden hpt hty
    obtain ⟨_, T', hTRep, hty'⟩ :=
      hM.2 L hL en.d.val Γ ρ ps₀ hnd₀ k Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσRep hden hpt hty
    exact ⟨T', hTRep, hty'⟩

private theorem convSpec_locals_metalean_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    {fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result Bool nbe.Fail) × nbe.Engine)}
    (hspec : ConvTypesSpec W fn)
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax)
    (hy : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val)
    (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ)
    (hyA : (G.handles.val y).Allows Δ)
    (hcall : fn en x y = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
      (r = .Ok true →
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (Form.inputNames W Δ' (.conv ax ay)) L →
          ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
            (e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n),
            (L.E[Γ] ⊢ ok) →
            RigidDomBelow ρ.rigid en.d.val →
            LocalsPartialOK W L Γ ρ Δ'.locals →
            RepC W L Γ ρ ax e₁ →
            RepC W L Γ ρ ay e₂ →
            (L.E[Γ] ⊢ e₁ : T₁) →
            (L.E[Γ] ⊢ e₂ : T₂) →
            L.E[Γ] ⊢ e₁ ≡ e₂ : T₁) := by
  obtain ⟨G', hp, hout⟩ := hspec hinv hx hy haxB hayB hxA hyA hcall
  refine ⟨G', hp, fun hOk => ?_⟩
  subst hOk
  let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
  have hcev := hout rfl Δ' (fun _ => rfl) (join_allows_with_locals hxA hyA)
  intro L hL n Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc he₁ he₂ hty₁ hty₂
  rcases hcev with hd | hd
  · exact derives_sound hkm hd L hL en.d.val Γ ρ e₁ e₂ T₁ T₂ hΓ hρ hloc haxB hayB he₁ he₂ hty₁ hty₂
  · have hL' : WorldAgreesC W g (Form.inputNames W Δ' (.conv ay ax)) L :=
      hL.of_sub (fun c hc => by
        rcases hc with hctx | hcore
        · exact .inl hctx
        · exact .inr hcore.symm)
    have h21 := derives_sound hkm hd L hL' en.d.val Γ ρ e₂ e₁ T₂ T₁ hΓ hρ hloc hayB haxB he₂ he₁ hty₂ hty₁
    exact Defeq.retype L.hE hΓ h21.symm hty₁

/-- **Open-local end-to-end Metalean soundness for `Kernel.nbe.Engine.conv`:**
when `Engine::conv` returns `Ok true` on two values usable in the current local context, any typed
Metalean expressions they represent are definitionally equal under any `LocalsPartialOK`. -/
theorem nbe_conv_locals_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax)
    (hy : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val)
    (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ)
    (hyA : (G.handles.val y).Allows Δ)
    (hconv : nbe.Engine.conv en x y = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
      (r = .Ok true →
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (Form.inputNames W Δ' (.conv ax ay)) L →
          ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
            (e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n),
            (L.E[Γ] ⊢ ok) →
            RigidDomBelow ρ.rigid en.d.val →
            LocalsPartialOK W L Γ ρ Δ'.locals →
            RepC W L Γ ρ ax e₁ →
            RepC W L Γ ρ ay e₂ →
            (L.E[Γ] ⊢ e₁ : T₁) →
            (L.E[Γ] ⊢ e₂ : T₂) →
            L.E[Γ] ⊢ e₁ ≡ e₂ : T₁) :=
  convSpec_locals_metalean_sound (engine_conv_sound W) hkm hinv hx hy haxB hayB hxA hyA hconv

/-- **Open-local end-to-end Metalean soundness for `Kernel.nbe.Engine.conv_types`:**
when `Engine::conv_types` returns `Ok true` on two values usable in the current local context, any
typed Metalean expressions they represent are definitionally equal under any `LocalsPartialOK`. -/
theorem nbe_conv_types_locals_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax)
    (hy : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val)
    (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ)
    (hyA : (G.handles.val y).Allows Δ)
    (hconv : nbe.Engine.conv_types en x y = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      let Δ' : Ctx := { Δ with locals := G'.locals Δ.context }
      (r = .Ok true →
        ∀ (L : LogicalWorld),
          WorldAgreesC W g (Form.inputNames W Δ' (.conv ax ay)) L →
          ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
            (e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n),
            (L.E[Γ] ⊢ ok) →
            RigidDomBelow ρ.rigid en.d.val →
            LocalsPartialOK W L Γ ρ Δ'.locals →
            RepC W L Γ ρ ax e₁ →
            RepC W L Γ ρ ay e₂ →
            (L.E[Γ] ⊢ e₁ : T₁) →
            (L.E[Γ] ⊢ e₂ : T₂) →
            L.E[Γ] ⊢ e₁ ≡ e₂ : T₁) :=
  convSpec_locals_metalean_sound (engine_conv_types_sound W) hkm hinv hx hy haxB hayB hxA hyA hconv



end Layered.Nbe
