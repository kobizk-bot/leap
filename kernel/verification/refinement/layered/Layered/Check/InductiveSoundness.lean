import SessionTheory.Inductive.FamAxBridge
import Layered.Check.QuoteInv
import Layered.Check.Stage1Bridge
import Layered.Nbe.Sound.DerivesSound
import Metalean.SetSemantics.Consistency.Extension

/-!
# Metalean Soundness Bridges for Inductive Declaration Admission

Connects the outer physical checker certificates (`Layered.Check.QuoteInv`), the Stage-1 re-kinding
and operational strengthening bridges (`Layered.Check.Stage1Bridge`), the 177-rule Route L soundness
theorem (`Layered.Nbe.Sound.derives_sound`), and the family-only axiom elimination theorem
(`Layered.Check.FamAxBridge`) to `Metalean` inductive block admission (`InductiveBlockWF`,
`EnvWF.snoc`, `Entry.SetSupported`, `Extend.setSupported`, head specifications, and ι-rules):

1. **Open-context `Replays` & `WhnfCert` soundness** (`replays_infer_sort_sound`,
   `whnfCert_sound`, `whnf_or_cert_sound`, `checker_defeq_sound`, plus Stage-1 B2-2 re-kinded
   wrappers `stage1_rekind_*` and B3-Opt1 strengthened `E₀` wrappers `stage1_strengthen_*`):
   turns `Checker::infer_sort`, `Checker::whnf`, and `Checker::defeq` certificates in arbitrary
   open checker-local frames `(Γ, ρ, Ξ, φ, sub)` directly into `Metalean` typing and `TypeEq` /
   `Defeq` derivations.
2. **Two-world family-axiom → `InductiveBlockWF` & `EnvWF` admission**
   (`inductiveBlockWF_of_famAx`, `inductiveBlockWF_ordinary`, `envWF_snoc_inductive_of_famAx`,
   `famAxTarget_whnfCert_to_typeEqNoRec`, `famAx_whnfCert_to_typeEqNoRec`,
   `stage1_rekind_whnfCert_to_typeEqNoRec`): converts World-2 (`k = nsorts`) container-parameter
   obligations (`AuxSortWF.params`) and World-1 (`k = nsorts + nnested`, `famTargetExtended`)
   constructor recursive-field and nested auxiliary-sort obligations (`ihTele`, `ihIndices`,
   `ihConv`) into `DefeqNoRec` / `TypeEqNoRec` / `TeleWFNoRec` (bridging β-saturation of
   `famIndTerm` / `famAuxTerm` and `CtxEquivNoRec` / `TeleEquivNoRec` transport for parametric and
   indexed nested inductives), producing `InductiveBlockWF E₀ I` and `EnvWF (E₀.snoc (.inductive I))`.
3. **Universe, elimination, structure, subsingleton, and set-model support bridges**
   (`levelOK_of_le`, `largeElim_of_one_le`, `largeElim_of_subsingleton`,
   `recAllowed_of_largeElim`, `subsingleton_of_zero_ctors`, `subsingleton_of_checks`,
   `isStructure_of_checks`, `setSmall_of_ordinary`, `setSupported_of_ordinary`,
   `setSupported_of_nested`, `model_extend_inductive`).
4. **Post-admission former, constructor (canonical and permuted), recursor, and ι-rule typing**
   (`admitted_ind_hasType`, `admitted_canonCtor_hasType`, `admitted_ctor_hasType`,
   `admitted_recr_hasType`, `admitted_iota_sound`, `admitted_auxIota_sound`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement (LocalContext ExprDenotes arenaCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check
open Leap.SessionTheory (CtxEquiv SubstEquiv)

/-! ### 1. Open-Context `Replays` & `WhnfCert` → `Metalean` Soundness -/

/-- When `e` has no loose bound variables below `k`, `CEnv.empty` satisfies `CEnvRepOn` at any
well-typed substitution `sub : Subst L.ζ L.ps.length k n`. -/
theorem cenvRepOn_empty_of_avoids {W : World} {L : LogicalWorld}
    {n k : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {sub : Subst L.ζ L.ps.length k n} {e : U32}
    (hsub : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hav : ∀ i, i < k → Avoids W e i) :
    CEnvRepOn W L Γ ρ CEnv.empty L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W e i) := by
  refine ⟨fun _ _ hm => ?_, hsub, fun _ _ h => ?_, fun i hi hna => (hna (hav i hi)).elim⟩
  · intro i; dsimp only [CEnv.empty, CEnv.subst]; rw [Level.eval_param]; exact hm i
  · simp [CEnv.empty, CEnv.cell, CEnv.cells] at h

/-- Constant names referenced by a single term `e` together with ambient locals in `Δ'`. -/
def OpenTermNames (W : World) (Δ' : Ctx) (e : U32) (c : U32) : Prop :=
  CCtxNames W.node Δ' c ∨ CTermNames W.node e c

/-- Constant names referenced by two terms `e, w` together with ambient locals in `Δ'`. -/
def OpenPairNames (W : World) (Δ' : Ctx) (e w : U32) (c : U32) : Prop :=
  CCtxNames W.node Δ' c ∨ CTermNames W.node e c ∨ CTermNames W.node w c

/-- **Open-context `infer_sort` soundness:** `Replays` certificates for `infer .full ∅ e τ` and
`whnf τ (.sort u)` in an arbitrary open local frame `(Γ, ρ, Ξ, φ, sub)` produce a `Metalean`
sort level `lv` denoted by `u`, a denotation `e'` of `e`, typing `L.E[Γ] ⊢ e'.subst sub : .sort lv`,
and alternate-reading definitional agreement. -/
theorem replays_infer_sort_sound {W : World} {g : GenContextC} {T : LocalTable}
    {Δ : Ctx} {e : U32} {τ : CVal} {u : Lvl}
    (hkm : GenKnownMatch W g)
    (hInf : Replays W T Δ (.infer .full CEnv.empty e τ))
    (hWh : Replays W T Δ (.whnf τ (.sort u)))
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hL : WorldAgreesC W g (OpenTermNames W { Δ with locals := T Δ.context } e) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L.ζ L.ps.length k n)
    (hΓ : L.E[Γ] ⊢ ok)
    (hCtxEq : CtxEquiv L.E Ξ.toCtx Γ)
    (hSubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hSubTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ sub)
    (hav : ∀ i, i < k → Avoids W e i) :
    ∃ (lv : Level L.ps.length) (e' : Expr L.ζ L.ps.length k),
      LvlDenotes L.ps u lv ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' ∧
      ExprProjTeleOK L.E L.B L.nodes e e' ∧
      (L.E[Γ] ⊢ e'.subst sub : .sort lv) ∧
      (∀ e₂ : Expr L.ζ L.ps.length k,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e₂ →
        L.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : .sort lv) := by
  let Δ' : Ctx := { Δ with locals := T Δ.context }
  have hMInf : MotiveInferFull W g Δ' CEnv.empty e τ := derives_sound hkm hInf.derives_current
  have hMWh : MotiveWhnf W g Δ' τ (.sort u) := derives_sound hkm hWh.derives_current
  have hL_inf : WorldAgreesC W g (Form.inputNames W Δ' (.infer .full CEnv.empty e τ)) L :=
    hL.of_sub (fun c hc => by
      rcases hc with hctx | hce | hct
      · exact .inl hctx
      · exact (CEnvNames.empty_cells hce).elim
      · exact .inr hct)
  obtain ⟨hτB, e', T', hden, hpt, hTRep, heT, huniq⟩ :=
    hMInf.2 huns L hL_inf hLps hLu d Γ ρ Ξ φ sub hΓ hCtxEq hSubEq hβ hLoc
      CEnv.Below.root rfl hFree (cenvRepOn_empty_of_avoids hSubTy hav)
  have hL_wh : WorldAgreesC W g (Form.inputNames W Δ' (.whnf τ (.sort u))) L :=
    hL_inf.mono (fun c hc => by
      rcases hc with hctx | hcv
      · exact .ofKey (.inl hctx)
      · exact hMInf.1.1 c hcv)
  obtain ⟨uT, huT⟩ := heT.regular
  obtain ⟨_, S', hSRep, hTconv⟩ :=
    hMWh.2 L hL_wh d Γ ρ T' hΓ hβ hLoc.2 hτB hTRep ⟨.sort uT, huT⟩
  cases hSRep with
  | @sort _ lv hlvDen =>
    have hTsort : L.E[Γ] ⊢ T' ≡ .sort lv : .sort uT := hTconv (.sort uT) huT
    have heSort : L.E[Γ] ⊢ e'.subst sub : .sort lv := Defeq.defeqDF hTsort heT
    refine ⟨lv, e', hlvDen, hden, hpt, heSort, fun e₂ hden₂ => Defeq.defeqDF hTsort (huniq e₂ hden₂)⟩

/-- **Open-context `Checker::defeq` soundness:** `Replays` certificates for evaluating `a` and `b`
plus `ConvReplays` on their values yield `L.E[Γ] ⊢ a'.subst sub ≡ b'.subst sub : T₁` for any typed
denotations `a', b'` in an open local frame. -/
theorem checker_defeq_sound {W : World} {g : GenContextC} {T : LocalTable}
    {Δ : Ctx} {a b : U32} {va vb : CVal}
    (hkm : GenKnownMatch W g)
    (hEvA : Replays W T Δ (.eval CEnv.empty a va))
    (hEvB : Replays W T Δ (.eval CEnv.empty b vb))
    (hConv : ConvReplays W T Δ va vb)
    (L : LogicalWorld)
    (hL : WorldAgreesC W g (OpenPairNames W { Δ with locals := T Δ.context } a b) L)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L.ζ L.ps.length k n)
    (a' b' : Expr L.ζ L.ps.length k) (Ta Tb : Expr L.ζ L.ps.length n)
    (hΓ : L.E[Γ] ⊢ ok)
    (hSubTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapSound ρ.loc φ sub)
    (havA : ∀ i, i < k → Avoids W a i)
    (havB : ∀ i, i < k → Avoids W b i)
    (hdenA : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ a a')
    (hptA : ExprProjTeleOK L.E L.B L.nodes a a')
    (hdenB : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ b b')
    (hptB : ExprProjTeleOK L.E L.B L.nodes b b')
    (htyA : L.E[Γ] ⊢ a'.subst sub : Ta)
    (htyB : L.E[Γ] ⊢ b'.subst sub : Tb) :
    (L.E[Γ] ⊢ a'.subst sub ≡ b'.subst sub : Ta) ∧
    (L.E[Γ] ⊢ a'.subst sub ≡ b'.subst sub : Tb) := by
  let Δ' : Ctx := { Δ with locals := T Δ.context }
  have hMA : MotiveEval W g Δ' CEnv.empty a va := derives_sound hkm hEvA.derives_current
  have hMB : MotiveEval W g Δ' CEnv.empty b vb := derives_sound hkm hEvB.derives_current
  have hLA : WorldAgreesC W g (Form.inputNames W Δ' (.eval CEnv.empty a va)) L :=
    hL.of_sub (fun c hc => by
      rcases hc with hctx | hce | hct
      · exact .inl hctx
      · exact (CEnvNames.empty_cells hce).elim
      · exact .inr (.inl hct))
  have hLB : WorldAgreesC W g (Form.inputNames W Δ' (.eval CEnv.empty b vb)) L :=
    hL.of_sub (fun c hc => by
      rcases hc with hctx | hce | hct
      · exact .inl hctx
      · exact (CEnvNames.empty_cells hce).elim
      · exact .inr (.inr hct))
  have ha'inst : a'{Level.param} = a' := Expr.instL_param a'
  have hb'inst : b'{Level.param} = b' := Expr.instL_param b'
  obtain ⟨hvaB, ra, hraRep, hraEq⟩ :=
    hMA.2 L hLA d Γ ρ L.ps L.hnodup k Ξ φ Level.param sub a' hΓ hβ hLoc CEnv.Below.root
      hFree (cenvRepOn_empty_of_avoids hSubTy havA) hdenA hptA ⟨Ta, by rwa [ha'inst]⟩
  obtain ⟨hvbB, rb, hrbRep, hrbEq⟩ :=
    hMB.2 L hLB d Γ ρ L.ps L.hnodup k Ξ φ Level.param sub b' hΓ hβ hLoc CEnv.Below.root
      hFree (cenvRepOn_empty_of_avoids hSubTy havB) hdenB hptB ⟨Tb, by rwa [hb'inst]⟩
  have hEqA : L.E[Γ] ⊢ a'.subst sub ≡ ra : Ta := by
    have h := hraEq Ta (by rwa [ha'inst]); rwa [ha'inst] at h
  have hEqB : L.E[Γ] ⊢ b'.subst sub ≡ rb : Tb := by
    have h := hrbEq Tb (by rwa [hb'inst]); rwa [hb'inst] at h
  have hL_ab : WorldAgreesC W g (Form.inputNames W Δ' (.conv va vb)) L :=
    hL.mono (fun c hc => by
      rcases hc with hctx | hca | hcb
      · exact .ofKey (.inl hctx)
      · exact CFootprint.mono (fun _ h => by
          rcases h with h1 | h2 | h3
          · exact .ofKey (.inl h1)
          · exact (CEnvNames.empty_cells h2).elim
          · exact .ofKey (.inr (.inl h3))) (hMA.1 c hca)
      · exact CFootprint.mono (fun _ h => by
          rcases h with h1 | h2 | h3
          · exact .ofKey (.inl h1)
          · exact (CEnvNames.empty_cells h2).elim
          · exact .ofKey (.inr (.inr h3))) (hMB.1 c hcb))
  have hL_ba : WorldAgreesC W g (Form.inputNames W Δ' (.conv vb va)) L :=
    hL_ab.of_sub (fun c hc => by
      rcases hc with hctx | hcb | hca
      · exact .inl hctx
      · exact .inr (.inr hcb)
      · exact .inr (.inl hca))
  rcases hConv.derives_current with hdAB | hdBA
  · have hMC : MotiveConv W g Δ' va vb := derives_sound hkm hdAB
    have hrab : L.E[Γ] ⊢ ra ≡ rb : Ta := hMC L hL_ab d Γ ρ ra rb Ta Tb hΓ hβ hLoc hvaB hvbB
      hraRep hrbRep hEqA.right hEqB.right
    have hEqB' : L.E[Γ] ⊢ b'.subst sub ≡ rb : Ta :=
      (Defeq.retype L.hE hΓ hEqB.symm hrab.right).symm
    have hAtTa : L.E[Γ] ⊢ a'.subst sub ≡ b'.subst sub : Ta := (hEqA.trans hrab).trans hEqB'.symm
    exact ⟨hAtTa, (Defeq.retype L.hE hΓ hAtTa.symm htyB).symm⟩
  · have hMC : MotiveConv W g Δ' vb va := derives_sound hkm hdBA
    have hrba : L.E[Γ] ⊢ rb ≡ ra : Tb := hMC L hL_ba d Γ ρ rb ra Tb Ta hΓ hβ hLoc hvbB hvaB
      hrbRep hraRep hEqB.right hEqA.right
    have hEqA' : L.E[Γ] ⊢ a'.subst sub ≡ ra : Tb :=
      (Defeq.retype L.hE hΓ hEqA.symm hrba.right).symm
    have hAtTb : L.E[Γ] ⊢ a'.subst sub ≡ b'.subst sub : Tb := (hEqA'.trans hrba.symm).trans hEqB.symm
    exact ⟨Defeq.retype L.hE hΓ hAtTb htyA, hAtTb⟩

/-- **Open-context `WhnfCert` soundness:** any `WhnfCert W T Δ e w` (produced by
`Checker::certify` / `Checker::whnf`) certifies that `e` and `w` denote well-formed `Metalean`
types that are `TypeEq` in `L.E[Γ]`. -/
theorem whnfCert_sound {W : World} {g : GenContextC} {T : LocalTable}
    {Δ : Ctx} {e w : U32}
    (hkm : GenKnownMatch W g)
    (hcert : WhnfCert W T Δ e w)
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hL : WorldAgreesC W g (OpenPairNames W { Δ with locals := T Δ.context } e w) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L.ζ L.ps.length k n)
    (hΓ : L.E[Γ] ⊢ ok)
    (hCtxEq : CtxEquiv L.E Ξ.toCtx Γ)
    (hSubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hSubTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ sub)
    (havE : ∀ i, i < k → Avoids W e i)
    (havW : ∀ i, i < k → Avoids W w i) :
    ∃ (lve lvw : Level L.ps.length) (e' w' : Expr L.ζ L.ps.length k),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' ∧
      ExprProjTeleOK L.E L.B L.nodes e e' ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ w w' ∧
      ExprProjTeleOK L.E L.B L.nodes w w' ∧
      (L.E[Γ] ⊢ e'.subst sub : .sort lve) ∧
      (L.E[Γ] ⊢ w'.subst sub : .sort lvw) ∧
      (L.E[Γ] ⊢ e'.subst sub ≡ w'.subst sub typ) := by
  obtain ⟨τe, ue, τw, uw, va, vb, hInfE, hWhE, hInfW, hWhW, hEvE, hEvW, hConv⟩ := hcert
  have hLE : WorldAgreesC W g (OpenTermNames W { Δ with locals := T Δ.context } e) L :=
    hL.of_sub (fun c hc => by rcases hc with h1 | h2; exact .inl h1; exact .inr (.inl h2))
  have hLW : WorldAgreesC W g (OpenTermNames W { Δ with locals := T Δ.context } w) L :=
    hL.of_sub (fun c hc => by rcases hc with h1 | h2; exact .inl h1; exact .inr (.inr h2))
  obtain ⟨lve, e', _, hdenE, hptE, htyE, _⟩ :=
    replays_infer_sort_sound hkm hInfE hWhE huns L hLE hLps hLu d Γ ρ Ξ φ sub
      hΓ hCtxEq hSubEq hSubTy hβ hLoc hFree havE
  obtain ⟨lvw, w', _, hdenW, hptW, htyW, _⟩ :=
    replays_infer_sort_sound hkm hInfW hWhW huns L hLW hLps hLu d Γ ρ Ξ φ sub
      hΓ hCtxEq hSubEq hSubTy hβ hLoc hFree havW
  have hEq := checker_defeq_sound hkm hEvE hEvW hConv L hL d Γ ρ Ξ φ sub e' w' (.sort lve) (.sort lvw)
    hΓ hSubTy hβ hLoc.2 hFree.1 havE havW hdenE hptE hdenW hptW htyE htyW
  exact ⟨lve, lvw, e', w', hdenE, hptE, hdenW, hptW, htyE, htyW, .single ⟨lve, hEq.1⟩⟩

/-- Direct bridge for `checker_whnf_ok`'s disjunction `w = e ∨ WhnfCert W T Δ e w`: given an
already-typed denotation `e'` of `e`, produces a typed denotation `w'` of `w` with `TypeEq`. -/
theorem whnf_or_cert_sound {W : World} {g : GenContextC} {T : LocalTable}
    {Δ : Ctx} {e w : U32}
    (hkm : GenKnownMatch W g)
    (hor : w = e ∨ WhnfCert W T Δ e w)
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hL : WorldAgreesC W g (OpenPairNames W { Δ with locals := T Δ.context } e w) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L.ζ L.ps.length k n)
    (lve : Level L.ps.length) (e' : Expr L.ζ L.ps.length k)
    (hΓ : L.E[Γ] ⊢ ok)
    (hCtxEq : CtxEquiv L.E Ξ.toCtx Γ)
    (hSubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hSubTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ sub)
    (havE : ∀ i, i < k → Avoids W e i)
    (havW : ∀ i, i < k → Avoids W w i)
    (hdenE : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e')
    (hptE : ExprProjTeleOK L.E L.B L.nodes e e')
    (htyE : L.E[Γ] ⊢ e'.subst sub : .sort lve) :
    ∃ (lvw : Level L.ps.length) (w' : Expr L.ζ L.ps.length k),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ w w' ∧
      ExprProjTeleOK L.E L.B L.nodes w w' ∧
      (L.E[Γ] ⊢ w'.subst sub : .sort lvw) ∧
      (L.E[Γ] ⊢ e'.subst sub ≡ w'.subst sub typ) := by
  rcases hor with rfl | hcert
  · exact ⟨lve, e', hdenE, hptE, htyE, .single ⟨lve, htyE⟩⟩
  · obtain ⟨lve₂, lvw, e'₂, w', hdenE₂, _, hdenW, hptW, htyE₂, htyW, hteq⟩ :=
      whnfCert_sound hkm hcert huns L hL hLps hLu d Γ ρ Ξ φ sub
        hΓ hCtxEq hSubEq hSubTy hβ hLoc hFree havE havW
    obtain ⟨τe, ue, _, _, _, _, hInfE, hWhE, _, _, _, _, _⟩ := hcert
    have hLE : WorldAgreesC W g (OpenTermNames W { Δ with locals := T Δ.context } e) L :=
      hL.of_sub (fun c hc => by rcases hc with h1 | h2; exact .inl h1; exact .inr (.inl h2))
    obtain ⟨lve₃, e'₃, _, hdenE₃, _, htyE₃, huniqE₃⟩ :=
      replays_infer_sort_sound hkm hInfE hWhE huns L hLE hLps hLu d Γ ρ Ξ φ sub
        hΓ hCtxEq hSubEq hSubTy hβ hLoc hFree havE
    have he13 : L.E[Γ] ⊢ e'₃.subst sub ≡ e'.subst sub : .sort lve₃ := huniqE₃ e' hdenE
    have he23 : L.E[Γ] ⊢ e'₃.subst sub ≡ e'₂.subst sub : .sort lve₃ := huniqE₃ e'₂ hdenE₂
    have he12 : L.E[Γ] ⊢ e'.subst sub ≡ e'₂.subst sub typ := .single ⟨lve₃, he13.symm.trans he23⟩
    exact ⟨lvw, w', hdenW, hptW, htyW, he12.trans hteq⟩

/-! #### Stage-1 B2-2 (Re-kinded) & B3-Opt1 (Strengthened) Open-Context Wrappers -/

/-- **Stage-1 B2-2 `infer_sort` soundness:** lifts a Stage-1 `Replays` pair (`infer .full` + `whnf`
to `.sort u`) from the physical world `W` (where `S_new` formers carry `.Inductive` with undeclared
constructors) through `rekindWorld S_new W` directly into `Metalean` typing in `L` (e.g. `famAxEnv`). -/
theorem stage1_rekind_infer_sort_sound {W : World} {S_new : U32 → Bool}
    (hS1 : Stage1World W S_new) {g : GenContextC} {T : LocalTable}
    {Δ : Ctx} {e : U32} {τ : CVal} {u : Lvl}
    (hkm : GenKnownMatch (rekindWorld S_new W) g)
    (hInf : Replays W T Δ (.infer .full CEnv.empty e τ))
    (hWh : Replays W T Δ (.whnf τ (.sort u)))
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hL : WorldAgreesC (rekindWorld S_new W) g
      (OpenTermNames (rekindWorld S_new W)
        { retagCtx S_new Δ with locals := retagLocalTable S_new T Δ.context } e) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L.ζ L.ps.length k n)
    (hΓ : L.E[Γ] ⊢ ok)
    (hCtxEq : CtxEquiv L.E Ξ.toCtx Γ)
    (hSubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hSubTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsOK (rekindWorld S_new W) L Γ ρ (retagLocalTable S_new T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ sub)
    (hav : ∀ i, i < k → Avoids W e i) :
    ∃ (lv : Level L.ps.length) (e' : Expr L.ζ L.ps.length k),
      LvlDenotes L.ps u lv ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' ∧
      ExprProjTeleOK L.E L.B L.nodes e e' ∧
      (L.E[Γ] ⊢ e'.subst sub : .sort lv) ∧
      (∀ e₂ : Expr L.ζ L.ps.length k,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e₂ →
        L.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : .sort lv) :=
  replays_infer_sort_sound hkm
    (replays_infer_rekind_stage1 hS1 hInf)
    (replays_whnf_rekind_stage1 hS1 hWh)
    huns L hL hLps hLu d Γ ρ Ξ φ sub hΓ hCtxEq hSubEq hSubTy hβ hLoc hFree
    (fun i hi => avoids_rekind_iff.mpr (hav i hi))








/-- **Stage-1 B3-Opt1 open-`σ` term inference soundness in `E₀` (`N1`):** strengthens a Stage-1
open-`σ` inference derivation `Derives W Δ (.infer .full σ e τ)` (where `σ` may contain arbitrary
dirty cells avoided by `e`, e.g. peeled recursive-field binders in `Vec.cons` or dirty `let`s)
into `(W₀, Δ₀)` via `derives_strengthen_stage1` + `derives_sound`, yielding a `Metalean` term
denotation `e'` and inferred type `T'` represented by `maskVal W₀ S_new F_ok τ`. -/
theorem stage1_strengthen_infer_full_sound {W₀ W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) (hKnown : KnownClean W₀ S_new)
    {g : GenContextC} {Δ Δ₀ : Ctx} {σ : CEnv} {e : U32} {τ : CVal}
    (hLocSub : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hσClean : CleanEnvFor W₀ S_new F_ok e σ)
    (he : CleanTerm W₀ S_new F_ok e)
    (hkm : GenKnownMatch W₀ g)
    (hInf : Derives W Δ (.infer .full σ e τ))
    (huns : Δ₀.unsafe_ = false)
    (L₀ : LogicalWorld)
    (hL₀ : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.infer .full (maskEnv W₀ S_new F_ok σ) e (maskVal W₀ S_new F_ok τ))) L₀)
    (hLps : L₀.ps = Δ₀.params) (hLu : L₀.unsafe_ = false)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L₀.ζ L₀.ps.length 0 n) (ρ : VarMap L₀.ζ L₀.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L₀.ζ L₀.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L₀.ζ L₀.ps.length k n)
    (hΓ : L₀.E[Γ] ⊢ ok)
    (hCtxEq : CtxEquiv L₀.E Ξ.toCtx Γ)
    (hSubEq : SubstEquiv L₀.E Γ sub Ξ.letSubst)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsOK W₀ L₀ Γ ρ Δ₀.locals)
    (hσB : σ.Below d)
    (hσNoSub : σ.noSubst = true)
    (hFree : FreeMapAgrees ρ.loc φ sub)
    (hσRep : CEnvRepOn W₀ L₀ Γ ρ (maskEnv W₀ S_new F_ok σ) L₀.ps L₀.hnodup k Level.param sub
      (fun i => ¬ Avoids W₀ e i)) :
    CleanVal W₀ S_new F_ok τ ∧
    (maskVal W₀ S_new F_ok τ).Below d ∧
    ∃ (e' : Expr L₀.ζ L₀.ps.length k) (T' : Expr L₀.ζ L₀.ps.length n),
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels L₀.ps L₀.hnodup Ξ φ e e' ∧
      ExprProjTeleOK L₀.E L₀.B L₀.nodes e e' ∧
      RepC W₀ L₀ Γ ρ (maskVal W₀ S_new F_ok τ) T' ∧
      (L₀.E[Γ] ⊢ e'.subst sub : T') ∧
      (∀ e₂ : Expr L₀.ζ L₀.ps.length k,
        ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels L₀.ps L₀.hnodup Ξ φ e e₂ →
        L₀.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : T') := by
  obtain ⟨cτ, hInf₀⟩ := derives_strengthen_stage1 hSub hKnown hInf hLocSub ⟨hσClean, he⟩
  have hM : MotiveInferFull W₀ g Δ₀ (maskEnv W₀ S_new F_ok σ) e (maskVal W₀ S_new F_ok τ) :=
    derives_sound hkm hInf₀
  obtain ⟨hτB, e', T', hden, hpt, hTRep, heT, huniq⟩ :=
    hM.2 huns L₀ hL₀ hLps hLu d Γ ρ Ξ φ sub hΓ hCtxEq hSubEq hβ hLoc
      (mask_below.2.2 hσB) (by rw [maskEnv_noSubst]; exact hσNoSub) hFree hσRep
  exact ⟨cτ, hτB, e', T', hden, hpt, hTRep, heT, huniq⟩

/-- **Stage-1 B3-Opt1 open-`σ` term-typing + conversion soundness in `E₀` (`N1`):**
composes `stage1_strengthen_infer_full_sound` with a Stage-1 conversion `Derives W Δ (.conv D τ)`
(or `.conv τ D`) against a clean expected type `D` represented by `D' : Sort uD` in `L₀.E[Γ]`,
yielding `L₀.E[Γ] ⊢ e'.subst sub : D'` directly (for `htgt` and `SetRegular` recursive indices). -/
theorem stage1_strengthen_infer_term_sound {W₀ W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) (hKnown : KnownClean W₀ S_new)
    {g : GenContextC} {Δ Δ₀ : Ctx} {σ : CEnv} {e : U32} {D τ : CVal}
    (hLocSub : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hσClean : CleanEnvFor W₀ S_new F_ok e σ)
    (he : CleanTerm W₀ S_new F_ok e)
    (hDClean : CleanVal W₀ S_new F_ok D)
    (hkm : GenKnownMatch W₀ g)
    (hInf : Derives W Δ (.infer .full σ e τ))
    (hConv : Derives W Δ (.conv D τ) ∨ Derives W Δ (.conv τ D))
    (huns : Δ₀.unsafe_ = false)
    (L₀ : LogicalWorld)
    (hL₀ : WorldAgreesC W₀ g
      (fun c =>
        Form.inputNames W₀ Δ₀ (.infer .full (maskEnv W₀ S_new F_ok σ) e (maskVal W₀ S_new F_ok τ)) c ∨
        CValNames W₀.node (maskVal W₀ S_new F_ok D) c) L₀)
    (hLps : L₀.ps = Δ₀.params) (hLu : L₀.unsafe_ = false)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L₀.ζ L₀.ps.length 0 n) (ρ : VarMap L₀.ζ L₀.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L₀.ζ L₀.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L₀.ζ L₀.ps.length k n)
    (D' : Expr L₀.ζ L₀.ps.length n) (uD : Level L₀.ps.length)
    (hΓ : L₀.E[Γ] ⊢ ok)
    (hCtxEq : CtxEquiv L₀.E Ξ.toCtx Γ)
    (hSubEq : SubstEquiv L₀.E Γ sub Ξ.letSubst)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsOK W₀ L₀ Γ ρ Δ₀.locals)
    (hσB : σ.Below d)
    (hσNoSub : σ.noSubst = true)
    (hDB : D.Below d)
    (hDRep : RepC W₀ L₀ Γ ρ (maskVal W₀ S_new F_ok D) D')
    (hDSort : L₀.E[Γ] ⊢ D' : .sort uD)
    (hFree : FreeMapAgrees ρ.loc φ sub)
    (hσRep : CEnvRepOn W₀ L₀ Γ ρ (maskEnv W₀ S_new F_ok σ) L₀.ps L₀.hnodup k Level.param sub
      (fun i => ¬ Avoids W₀ e i)) :
    ∃ (e' : Expr L₀.ζ L₀.ps.length k),
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels L₀.ps L₀.hnodup Ξ φ e e' ∧
      ExprProjTeleOK L₀.E L₀.B L₀.nodes e e' ∧
      (L₀.E[Γ] ⊢ e'.subst sub : D') ∧
      (∀ e₂ : Expr L₀.ζ L₀.ps.length k,
        ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels L₀.ps L₀.hnodup Ξ φ e e₂ →
        L₀.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : D') := by
  obtain ⟨cτ, hInf₀⟩ := derives_strengthen_stage1 hSub hKnown hInf hLocSub ⟨hσClean, he⟩
  have hMInf : MotiveInferFull W₀ g Δ₀ (maskEnv W₀ S_new F_ok σ) e (maskVal W₀ S_new F_ok τ) :=
    derives_sound hkm hInf₀
  have hLInf : WorldAgreesC W₀ g
      (Form.inputNames W₀ Δ₀ (.infer .full (maskEnv W₀ S_new F_ok σ) e (maskVal W₀ S_new F_ok τ))) L₀ :=
    hL₀.of_sub (fun _ hc => .inl hc)
  obtain ⟨hτB, e', T', hden, hpt, hTRep, heT, huniq⟩ :=
    hMInf.2 huns L₀ hLInf hLps hLu d Γ ρ Ξ φ sub hΓ hCtxEq hSubEq hβ hLoc
      (mask_below.2.2 hσB) (by rw [maskEnv_noSubst]; exact hσNoSub) hFree hσRep
  obtain ⟨uT, huT⟩ := heT.regular
  have hTD : L₀.E[Γ] ⊢ T' ≡ D' : .sort uT := by
    rcases hConv with hDτ | hτD
    · have hC₀ := (derives_strengthen_stage1 hSub hKnown hDτ hLocSub ⟨hDClean, cτ⟩).2
      have hMC : MotiveConv W₀ g Δ₀ (maskVal W₀ S_new F_ok D) (maskVal W₀ S_new F_ok τ) :=
        derives_sound hkm hC₀
      have hLC : WorldAgreesC W₀ g
          (Form.inputNames W₀ Δ₀ (.conv (maskVal W₀ S_new F_ok D) (maskVal W₀ S_new F_ok τ))) L₀ :=
        hL₀.mono (fun c hc => by
          rcases hc with hctx | hD | hτ
          · exact .ofKey (.inl (.inl hctx))
          · exact .ofKey (.inr hD)
          · exact CFootprint.mono (fun _ h => .ofKey (.inl h)) (hMInf.1.1 c hτ))
      have hDT : L₀.E[Γ] ⊢ D' ≡ T' : .sort uD :=
        hMC L₀ hLC d Γ ρ D' T' (.sort uD) (.sort uT) hΓ hβ hLoc.2 (mask_below.1 hDB) hτB
          hDRep hTRep hDSort huT
      exact (Defeq.retype L₀.hE hΓ hDT.symm huT)
    · have hC₀ := (derives_strengthen_stage1 hSub hKnown hτD hLocSub ⟨cτ, hDClean⟩).2
      have hMC : MotiveConv W₀ g Δ₀ (maskVal W₀ S_new F_ok τ) (maskVal W₀ S_new F_ok D) :=
        derives_sound hkm hC₀
      have hLC : WorldAgreesC W₀ g
          (Form.inputNames W₀ Δ₀ (.conv (maskVal W₀ S_new F_ok τ) (maskVal W₀ S_new F_ok D))) L₀ :=
        hL₀.mono (fun c hc => by
          rcases hc with hctx | hτ | hD
          · exact .ofKey (.inl (.inl hctx))
          · exact CFootprint.mono (fun _ h => .ofKey (.inl h)) (hMInf.1.1 c hτ)
          · exact .ofKey (.inr hD))
      exact hMC L₀ hLC d Γ ρ T' D' (.sort uT) (.sort uD) hΓ hβ hLoc.2 hτB (mask_below.1 hDB)
        hTRep hDRep huT hDSort
  exact ⟨e', hden, hpt, Defeq.defeqDF hTD heT, fun e₂ hden₂ => Defeq.defeqDF hTD (huniq e₂ hden₂)⟩

/-! ### 2. Two-World Family-Axiom → `InductiveBlockWF` & `EnvWF` Admission -/

/-- **Complete two-world inductive block admission (non-nested and nested):**
constructs `InductiveBlockWF E₀ I` following the exact non-circular two-world DAG of `inductive.rs`:
1. **Stage 0 (`E₀`):** `params`, `indices`, `auxIndices` (with `hauxIdxEq` and `hlevelEq`),
   `hord`, `hrecTele`, and `htgt`.
2. **World 2 (`k = ι.nsorts`, primary-only `famAxEnv`):** `hauxParams` discharges `AuxSortWF.params`.
3. **World 1 (`k = ι.nsorts + ι.nnested`, `famMapExtended`):** `famTargetExtended` (built from
   Stage 0 + World 2 `AuxSortWF.params`) translates `hrecIdx`, `hauxIhTele`, `hauxIhIdx`, and
   `hauxIhConv` directly into `DefeqNoRec` / `TypeEqNoRec` / `TeleWFNoRec`, supporting both
   primary (`.inl s`) and auxiliary (`.inr a`) IH targets via `famIndTerm_apps_defeqNoRec` and
   `famAuxTerm_apps_defeqNoRec`. -/
theorem inductiveBlockWF_of_famAx {ζ₀ : Sigs} {ι : IndSig}
    (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (auxIndices : (a : Fin ι.nnested) → Metalean.Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.auxNindices a))
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s : Fin ι.nsorts, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    (hauxIdx : ∀ a : Fin ι.nnested, TeleWF E₀ (fun _ => True) I.params (auxIndices a))
    (hauxIdxEq : ∀ (a : Fin ι.nnested)
      (i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort)),
      TypeEqNoRec E₀ I ((I.params ++ auxIndices a).map (.step .refl))
        (((I.params ++ auxIndices a).map (.step .refl)).get
          ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
          (I.auxSorts a).levels (I.auxSorts a).sort
          (fun q => ((I.auxSorts a).params q).subst (fun p => .var ⟨p.val, by omega⟩))
          (fun j => .var ⟨ι.nparams + (j.cast (I.auxSorts a).nindices_eq).val, by omega⟩) i))
    (hlevelEq : ∀ a : Fin ι.nnested,
      (E₀.get (I.auxSorts a).head).block.level{(I.auxSorts a).levels} = I.level)
    (hord : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      FieldWF E₀ (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
        ((I.ctors s c).ordinary f))
    (hrecTele : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      TeleWF E₀ (fun _ => True) (I.params ++ (I.ctors s c).ordinaryTele)
        ((I.ctors s c).recursive f).tele)
    (hrecIdx : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
      (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))),
      let M_ext := famMapExtended E₀ I auxIndices
      let Γ_rec := ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)
      let targetTy := (E₀.snoc (.inductive I)).allIndexType .here Level.param
        ((ι.ctors s c).recursiveTarget f) (fun p => .var ⟨p.val, by omega⟩)
        ((I.ctors s c).recursive f).indices i
      ∃ (idxFam tyFam : Expr (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)),
        (substFamAxM M_ext idxFam = ((I.ctors s c).recursive f).indices i ∨
          DefeqNoRec E₀ I Γ_rec (substFamAxM M_ext idxFam) (((I.ctors s c).recursive f).indices i)
            (substFamAxM M_ext tyFam)) ∧
        (substFamAxM M_ext tyFam = targetTy ∨
          TypeEqNoRec E₀ I Γ_rec (substFamAxM M_ext tyFam) targetTy) ∧
        Defeq M_ext.env
          (((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele).map
            (famAxPrefix ζ₀ ι.nlevels (ι.nsorts + ι.nnested)))
          idxFam idxFam tyFam)
    (htgt : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      I.IdxWF E₀ (I.params ++ (I.ctors s c).ordinaryTele) s Level.param
        (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices)
    (hauxRel : ∀ a : Fin ι.nnested, 0 < ι.auxNctors a →
      I.level ≤ I.level.imax ((E₀.get (I.auxSorts a).head).block.level{(I.auxSorts a).levels}))
    (hauxParams : ∀ (a : Fin ι.nnested) (q : Fin (I.auxSorts a).containerSig.nparams),
      let Γ_p := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl)
      let targetTy := ((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
        (I.auxSorts a).levels (I.auxSorts a).params q
      ∃ (pFam tyFam : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ι.nlevels ι.nparams),
        (substFamAx E₀ I pFam = (I.auxSorts a).params q ∨
          DefeqNoRec E₀ I Γ_p (substFamAx E₀ I pFam) ((I.auxSorts a).params q)
            (substFamAx E₀ I tyFam)) ∧
        (substFamAx E₀ I tyFam = targetTy ∨
          TypeEqNoRec E₀ I Γ_p (substFamAx E₀ I tyFam) targetTy) ∧
        Defeq (famAxEnv E₀ I.params I.indices I.level)
          (I.params.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
          pFam pFam tyFam)
    (hauxIhTele : ∀ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs),
      let M_ext := famMapExtended E₀ I auxIndices
      let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
      ∃ (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels 0
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields))
        (ihTeleFam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
            (ι.auxCtors a c).ihArity f)),
        CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_F ∧
        TeleEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam)
          (substFamAxCtxM M_ext ihTeleFam) (((I.auxSorts a).ctors c).ihTele f) ∧
        TeleWF M_ext.env (fun _ => True) Γ_fam ihTeleFam)
    (hauxIhIdx : ∀ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs)
      (i : Fin (ι.allNindices ((ι.auxCtors a c).ihTarget f))),
      let M_ext := famMapExtended E₀ I auxIndices
      let Γ_I := (I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c) ++
        ((I.auxSorts a).ctors c).ihTele f
      let targetTy := (E₀.snoc (.inductive I)).allIndexType .here Level.param
        ((ι.auxCtors a c).ihTarget f) (fun p => .var ⟨p.val, by omega⟩)
        (((I.auxSorts a).ctors c).ihIndices f) i
      ∃ (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels 0
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
            (ι.auxCtors a c).ihArity f))
        (idxFam tyFam : Expr (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
            (ι.auxCtors a c).ihArity f)),
        CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_I ∧
        (substFamAxM M_ext idxFam = ((I.auxSorts a).ctors c).ihIndices f i ∨
          DefeqNoRec E₀ I Γ_I (substFamAxM M_ext idxFam) (((I.auxSorts a).ctors c).ihIndices f i)
            (substFamAxM M_ext tyFam)) ∧
        (substFamAxM M_ext tyFam = targetTy ∨
          TypeEqNoRec E₀ I Γ_I (substFamAxM M_ext tyFam) targetTy) ∧
        Defeq M_ext.env Γ_fam idxFam idxFam tyFam)
    (hauxIhConv : ∀ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs),
      let M_ext := famMapExtended E₀ I auxIndices
      let E' := E₀.snoc (.inductive I)
      let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
        E'.allFieldTele .here Level.param .var (.inr a) c
      let ac := (I.auxSorts a).ctors c
      let j := (ι.auxCtors a c).ihFieldPos f
      let lhsTarget := Metalean.Ctx.get ⟨ι.nparams + j.val,
        by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩ Γ_F
      let rhsTarget := Metalean.Ctx.pi ((E'.get .here).block.sortType .here
        ((ι.auxCtors a c).ihTarget f) Level.param (fun p => .var ⟨p.val, by omega⟩) (ac.ihIndices f))
        (ac.ihTele f)
      ∃ (Γ_fam : Metalean.Ctx (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels 0
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields))
        (lhsFam rhsFam : Expr (famAxSigs ζ₀ ι.nlevels (ι.nsorts + ι.nnested)) ι.nlevels
          (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)),
        CtxEquivNoRec E₀ I (substFamAxCtxM M_ext Γ_fam) Γ_F ∧
        (substFamAxM M_ext lhsFam = lhsTarget ∨
          TypeEqNoRec E₀ I Γ_F lhsTarget (substFamAxM M_ext lhsFam)) ∧
        (substFamAxM M_ext rhsFam = rhsTarget ∨
          TypeEqNoRec E₀ I Γ_F (substFamAxM M_ext rhsFam) rhsTarget) ∧
        TypeEq M_ext.env Γ_fam lhsFam rhsFam) :
    InductiveBlockWF E₀ I := by
  -- Step 1 (World 2, k = nsorts): discharge `AuxSortWF.params`
  have hauxParams' : ∀ (a : Fin ι.nnested) (q : Fin (I.auxSorts a).containerSig.nparams),
      DefeqNoRec E₀ I (I.params.map (.step .refl))
        ((I.auxSorts a).params q) ((I.auxSorts a).params q)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
          (I.auxSorts a).levels (I.auxSorts a).params q) := fun a q => by
    obtain ⟨pFam, tyFam, hpEq, htyEq, hd⟩ := hauxParams a q
    have hnr := famAx_to_noRec hp hi hd
    rw [substFamAxCtx_of_prefix] at hnr
    rcases hpEq with hEq | hDef
    · rw [hEq] at hnr
      rcases htyEq with hTyEq | hTeq
      · rwa [hTyEq] at hnr
      · exact typeEqNoRec_retype hTeq hnr
    · rcases htyEq with hTyEq | hTeq
      · rw [hTyEq] at hDef; exact hDef.right
      · exact typeEqNoRec_retype hTeq hDef.right
  -- Step 2 (World 1, k = nsorts + nnested): construct extended target from Stage 0 + World 2
  let T_ext : FamTarget E₀ I (ι.nsorts + ι.nnested) :=
    famTargetExtended auxIndices hp hi hauxIdx hauxParams' hauxIdxEq hlevelEq
  exact
    { params := hp
      indices := hi
      ctors := fun s c =>
        { ordinary := hord s c
          recursive := fun f =>
            { tele := hrecTele s c f
              indices := fun i => by
                obtain ⟨idxFam, tyFam, hidx, hty, hd⟩ := hrecIdx s c f i
                have hnr := famAxTarget_to_noRec T_ext hd
                dsimp only [T_ext, famTargetExtended] at hnr
                rw [substFamAxCtxM_of_prefix] at hnr
                rcases hidx with hEq | hDef
                · rw [hEq] at hnr
                  rcases hty with hTyEq | hTeq
                  · rwa [hTyEq] at hnr
                  · exact typeEqNoRec_retype hTeq hnr
                · rcases hty with hTyEq | hTeq
                  · rw [hTyEq] at hDef; exact hDef.right
                  · exact typeEqNoRec_retype hTeq hDef.right }
          targetIndices := htgt s c }
      auxSorts := fun a =>
        { relevance := hauxRel a
          params := hauxParams' a
          ctors := fun c =>
            { ihTele := fun f => by
                obtain ⟨Γ_fam, ihTeleFam, hΓEq, hTeleEq, htwf⟩ := hauxIhTele a c f
                exact teleWFNoRec_of_teleEquiv hΓEq hTeleEq (famAxTarget_to_teleWFNoRec T_ext htwf)
              ihIndices := fun f i => by
                obtain ⟨Γ_fam, idxFam, tyFam, hΓEq, hidx, hty, hd⟩ := hauxIhIdx a c f i
                have hnr := defeqNoRec_ctxEquiv hΓEq (famAxTarget_to_noRec T_ext hd)
                dsimp only [T_ext, famTargetExtended] at hnr
                rcases hidx with hEq | hDef
                · rw [hEq] at hnr
                  rcases hty with hTyEq | hTeq
                  · rwa [hTyEq] at hnr
                  · exact typeEqNoRec_retype hTeq hnr
                · rcases hty with hTyEq | hTeq
                  · rw [hTyEq] at hDef; exact hDef.right
                  · exact typeEqNoRec_retype hTeq hDef.right
              ihConv := fun f => by
                obtain ⟨Γ_fam, lhsFam, rhsFam, hΓEq, hlhs, hrhs, hteq⟩ := hauxIhConv a c f
                have hnr := typeEqNoRec_ctxEquiv hΓEq (famAxTarget_to_typeEqNoRec T_ext hteq)
                dsimp only [T_ext, famTargetExtended] at hnr
                rcases hlhs with hEq | hL
                · rw [hEq] at hnr
                  rcases hrhs with hREq | hR
                  · rwa [hREq] at hnr
                  · exact typeEqNoRec_trans hnr hR
                · have h1 := typeEqNoRec_trans hL hnr
                  rcases hrhs with hREq | hR
                  · rwa [hREq] at h1
                  · exact typeEqNoRec_trans h1 hR } } }

/-- Specialized admission theorem for non-nested (`ι.nnested = 0`) inductive blocks directly on
the primary (`k = ι.nsorts`) family-axiom environment: discharges all `auxSorts` obligations
automatically via `Fin.elim0`. -/
theorem inductiveBlockWF_ordinary {ζ₀ : Sigs} {ι : IndSig}
    (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (h0 : ι.nnested = 0)
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s : Fin ι.nsorts, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    (hord : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      FieldWF E₀ (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
        ((I.ctors s c).ordinary f))
    (hrecTele : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      TeleWF E₀ (fun _ => True) (I.params ++ (I.ctors s c).ordinaryTele)
        ((I.ctors s c).recursive f).tele)
    (hrecIdx : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
      (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))),
      let Γ_rec := ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)
      let targetTy := (E₀.snoc (.inductive I)).allIndexType .here Level.param
        ((ι.ctors s c).recursiveTarget f) (fun p => .var ⟨p.val, by omega⟩)
        ((I.ctors s c).recursive f).indices i
      ∃ (idxFam tyFam : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ι.nlevels
          (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)),
        (substFamAx E₀ I idxFam = ((I.ctors s c).recursive f).indices i ∨
          DefeqNoRec E₀ I Γ_rec (substFamAx E₀ I idxFam) (((I.ctors s c).recursive f).indices i)
            (substFamAx E₀ I tyFam)) ∧
        (substFamAx E₀ I tyFam = targetTy ∨
          TypeEqNoRec E₀ I Γ_rec (substFamAx E₀ I tyFam) targetTy) ∧
        Defeq (famAxEnv E₀ I.params I.indices I.level)
          (((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele).map
            (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
          idxFam idxFam tyFam)
    (htgt : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      I.IdxWF E₀ (I.params ++ (I.ctors s c).ordinaryTele) s Level.param
        (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices) :
    InductiveBlockWF E₀ I where
  params := hp
  indices := hi
  ctors := fun s c =>
    { ordinary := hord s c
      recursive := fun f =>
        { tele := hrecTele s c f
          indices := fun i => by
            obtain ⟨idxFam, tyFam, hidx, hty, hd⟩ := hrecIdx s c f i
            have hnr := famAx_to_noRec hp hi hd
            rw [substFamAxCtx_of_prefix] at hnr
            rcases hidx with hEq | hDef
            · rw [hEq] at hnr
              rcases hty with hTyEq | hTeq
              · rwa [hTyEq] at hnr
              · exact typeEqNoRec_retype hTeq hnr
            · rcases hty with hTyEq | hTeq
              · rw [hTyEq] at hDef; exact hDef.right
              · exact typeEqNoRec_retype hTeq hDef.right }
      targetIndices := htgt s c }
  auxSorts := fun a => Fin.elim0 (a.cast h0)

/-- Single-step `EnvWF` extension for an inductive block admitted from `famAxEnv`. -/
theorem envWF_snoc_inductive_of_famAx {ζ₀ : Sigs} {ι : IndSig}
    {E₀ : Env ζ₀} (hE₀ : EnvWF E₀) (I : Inductive ζ₀ ι)
    (hBlock : InductiveBlockWF E₀ I) :
    EnvWF (E₀.snoc (.inductive I)) :=
  EnvWF.snoc hE₀ (.inductive hBlock)

/-- End-to-end bridge combining `whnfCert_sound` in an arbitrary family-axiom world `T_fam`
(`famTargetPrimary` for World 2 or `famTargetExtended` for World 1) with `famAxTarget_to_typeEqNoRec`. -/
theorem famAxTarget_whnfCert_to_typeEqNoRec {ζ₀ : Sigs} {ι : IndSig}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {kf : Nat}
    (T_fam : FamTarget E₀ I kf)
    {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx} {e w : U32}
    (hkm : GenKnownMatch W g)
    (hcert : WhnfCert W T Δ e w)
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hE_eq : L.ζ = famAxSigs ζ₀ ι.nlevels kf)
    (hEnv_eq : hE_eq ▸ L.E = T_fam.env)
    (hL : WorldAgreesC W g (OpenPairNames W { Δ with locals := T Δ.context } e w) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L.ζ L.ps.length k n)
    (hΓ : L.E[Γ] ⊢ ok)
    (hCtxEq : CtxEquiv L.E Ξ.toCtx Γ)
    (hSubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hSubTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ sub)
    (havE : ∀ i, i < k → Avoids W e i)
    (havW : ∀ i, i < k → Avoids W w i) :
    ∃ (e' w' : Expr L.ζ L.ps.length k),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ w w' ∧
      TypeEqNoRec E₀ I (substFamAxCtxM T_fam.toFamMap (hE_eq ▸ Γ))
        (substFamAxM T_fam.toFamMap (hE_eq ▸ (e'.subst sub)))
        (substFamAxM T_fam.toFamMap (hE_eq ▸ (w'.subst sub))) := by
  obtain ⟨_, _, e', w', hdenE, _, hdenW, _, _, _, hteq⟩ :=
    whnfCert_sound hkm hcert huns L hL hLps hLu d Γ ρ Ξ φ sub
      hΓ hCtxEq hSubEq hSubTy hβ hLoc hFree havE havW
  refine ⟨e', w', hdenE, hdenW, ?_⟩
  rcases L with ⟨ζL, EL, hEL, preL, BL, nodesL, srcL, psL, hndL, unsL⟩
  dsimp only at hE_eq hEnv_eq Γ e' w' sub hteq ⊢
  subst hE_eq
  dsimp only at hEnv_eq ⊢
  subst hEnv_eq
  exact famAxTarget_to_typeEqNoRec T_fam hteq

/-- Primary (`k = ι.nsorts`) specialization of `famAxTarget_whnfCert_to_typeEqNoRec`. -/
theorem famAx_whnfCert_to_typeEqNoRec {ζ₀ : Sigs} {ι : IndSig}
    {E₀ : Env ζ₀} (I : Inductive ζ₀ ι)
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s : Fin ι.nsorts, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx} {e w : U32}
    (hkm : GenKnownMatch W g)
    (hcert : WhnfCert W T Δ e w)
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hE_eq : L.ζ = famAxSigs ζ₀ ι.nlevels ι.nsorts)
    (hEnv_eq : hE_eq ▸ L.E = famAxEnv E₀ I.params I.indices I.level)
    (hL : WorldAgreesC W g (OpenPairNames W { Δ with locals := T Δ.context } e w) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L.ζ L.ps.length k n)
    (hΓ : L.E[Γ] ⊢ ok)
    (hCtxEq : CtxEquiv L.E Ξ.toCtx Γ)
    (hSubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hSubTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ sub)
    (havE : ∀ i, i < k → Avoids W e i)
    (havW : ∀ i, i < k → Avoids W w i) :
    ∃ (e' w' : Expr L.ζ L.ps.length k),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ w w' ∧
      TypeEqNoRec E₀ I (substFamAxCtx E₀ I (hE_eq ▸ Γ))
        (substFamAx E₀ I (hE_eq ▸ (e'.subst sub)))
        (substFamAx E₀ I (hE_eq ▸ (w'.subst sub))) :=
  famAxTarget_whnfCert_to_typeEqNoRec (famTargetPrimary hp hi) hkm hcert huns L hE_eq hEnv_eq
    hL hLps hLu d Γ ρ Ξ φ sub hΓ hCtxEq hSubEq hSubTy hβ hLoc hFree havE havW

/-- **End-to-end Stage-1 B2-2 + `FamTarget` bridge:** lifts a physical Stage-1 `WhnfCert` through
`rekindWorld S_new W` and translates directly into `TypeEqNoRec E₀ I` (covering both World 2
`famTargetPrimary` and World 1 `famTargetExtended`). -/
theorem stage1_rekind_whnfCert_to_typeEqNoRec {ζ₀ : Sigs} {ι : IndSig}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {kf : Nat}
    (T_fam : FamTarget E₀ I kf)
    {W : World} {S_new : U32 → Bool} (hS1 : Stage1World W S_new)
    {g : GenContextC} {T : LocalTable} {Δ : Ctx} {e w : U32}
    (hkm : GenKnownMatch (rekindWorld S_new W) g)
    (hcert : WhnfCert W T Δ e w)
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hE_eq : L.ζ = famAxSigs ζ₀ ι.nlevels kf)
    (hEnv_eq : hE_eq ▸ L.E = T_fam.env)
    (hL : WorldAgreesC (rekindWorld S_new W) g
      (OpenPairNames (rekindWorld S_new W)
        { retagCtx S_new Δ with locals := retagLocalTable S_new T Δ.context } e w) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L.ζ L.ps.length k n)
    (hΓ : L.E[Γ] ⊢ ok)
    (hCtxEq : CtxEquiv L.E Ξ.toCtx Γ)
    (hSubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hSubTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsOK (rekindWorld S_new W) L Γ ρ (retagLocalTable S_new T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ sub)
    (havE : ∀ i, i < k → Avoids W e i)
    (havW : ∀ i, i < k → Avoids W w i) :
    ∃ (e' w' : Expr L.ζ L.ps.length k),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ w w' ∧
      TypeEqNoRec E₀ I (substFamAxCtxM T_fam.toFamMap (hE_eq ▸ Γ))
        (substFamAxM T_fam.toFamMap (hE_eq ▸ (e'.subst sub)))
        (substFamAxM T_fam.toFamMap (hE_eq ▸ (w'.subst sub))) :=
  famAxTarget_whnfCert_to_typeEqNoRec T_fam hkm (whnfCert_rekind_stage1 hS1 hcert) huns L
    hE_eq hEnv_eq hL hLps hLu d Γ ρ Ξ φ sub hΓ hCtxEq hSubEq hSubTy hβ hLoc hFree
    (fun i hi => avoids_rekind_iff.mpr (havE i hi))
    (fun i hi => avoids_rekind_iff.mpr (havW i hi))

/-! ### 3. Universe, Elimination, Structure, K-Like, and Set-Model Support Bridges -/

/-- Any field level `l ≤ I.level` satisfies `I.LevelOK l` (`imax l I.level ≤ I.level`). -/
theorem levelOK_of_le {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} {l : Level ι.nlevels}
    (hle : l ≤ I.level) : I.LevelOK l := by
  intro ν
  have h := hle ν
  simp only [Level.eval_imax, Nat.imax]
  split
  · exact Nat.zero_le _
  · exact Nat.max_le.mpr ⟨h, Nat.le_refl _⟩

/-- Every level is `I.LevelOK` when `I` lives in `Prop` (`I.level = .zero`). -/
theorem levelOK_of_prop {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} {l : Level ι.nlevels}
    (h0 : I.level = .zero) : I.LevelOK l :=
  Inductive.levelOK_of_zero I h0

/-- A type-valued inductive (`Level.one ≤ I.level`) always admits large elimination. -/
theorem largeElim_of_one_le {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}
    (h1 : Level.one ≤ I.level) : I.LargeElim :=
  .inr h1

/-- A syntactic subsingleton inductive always admits large elimination. -/
theorem largeElim_of_subsingleton {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}
    (hsub : I.Subsingleton) : I.LargeElim :=
  .inl hsub

/-- Large elimination authorizes elimination into any universe level `l`. -/
theorem recAllowed_of_largeElim {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}
    (hlarge : I.LargeElim) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    I.RecAllowed ls l :=
  hlarge.recAllowed ls l

/-- Elimination into `Prop` (`Level.zero`) is unconditionally authorized for every inductive. -/
theorem recAllowed_prop {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι)
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    I.RecAllowed ls .zero :=
  Inductive.RecAllowed.zero ls

/-- An empty (0-constructor, non-nested) inductive block is automatically `Subsingleton`. -/
theorem subsingleton_of_zero_ctors {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}
    (h0 : ι.nnested = 0) (hempty : ∀ s : Fin ι.nsorts, ι.nctors s = 0) :
    I.Subsingleton :=
  .intro h0
    (fun s c => Fin.elim0 (c.cast (hempty s)))
    (fun s c => Fin.elim0 (c.cast (hempty s)))

/-- Full Prop subsingleton elimination criterion (`Metalean.Inductive.Subsingleton`, covering
`Eq`, `And`, `Acc`, and 0-field K-like inductives alike): a non-nested block with at most 1
constructor per sort whose ordinary fields live in `Prop` or occur directly as target indices, and
whose recursive fields (if any) only appear when `I.level = .zero`, satisfies `I.Subsingleton`. -/
theorem subsingleton_of_checks {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}
    (h0 : ι.nnested = 0)
    (huniq : ∀ s : Fin ι.nsorts, ι.nctors s ≤ 1)
    (hord : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      ((I.ctors s c).ordinary f).level = .zero ∨
        ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val))
    (hrec : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (_ : Fin (ι.ctors s c).nrecFields),
      I.level = .zero) :
    I.Subsingleton :=
  .intro h0
    (fun s c c' => Fin.ext (by have := huniq s; omega))
    (fun s c => ⟨hord s c, hrec s c⟩)

/-- Helper discharging `IsStructure.projectable` for `Type _`-valued structures (`1 ≤ I.level`)
or `Prop`-valued fields (`l = 0`). -/
theorem projectable_of_one_le_or_prop {ℓ : Nat} {l u : Level ℓ}
    (h : Level.one ≤ u ∨ l = .zero) : l ≤ Level.imax l u := by
  rcases h with h1 | h0
  · intro ν
    have hpos : 1 ≤ u.eval ν := h1 ν
    simp only [Level.eval_imax, Nat.imax]
    split
    · omega
    · exact Nat.le_max_left _ _
  · rw [h0]
    intro ν
    simp

/-- Structure criterion (`Metalean.Inductive.IsStructure`, matching `inductive.rs` structure /
projection eligibility, including mutual non-recursive blocks after STOP-4 and `Sort u`-polymorphic
structures): unique constructor `c`, no nesting, no indices on `s`, no recursive fields in the
block, and every field is projectable (`field.level ≤ imax field.level I.level`). -/
theorem isStructure_of_checks {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}
    {s : Fin ι.nsorts} (c : Fin (ι.nctors s))
    (huniq : ι.nctors s = 1)
    (h0 : ι.nnested = 0)
    (hnoIdx : ι.nindices s = 0)
    (hnoRec : ∀ s' c', (ι.ctors s' c').nrecFields = 0)
    (hproj : ∀ f : Fin (ι.ctors s c).nfields,
      ((I.ctors s c).ordinary f).level ≤
        Level.imax ((I.ctors s c).ordinary f).level I.level) :
    I.IsStructure s c where
  ctor_unique := fun c' => Fin.ext (by omega)
  no_nested := h0
  no_indices := ⟨fun i => Fin.elim0 (i.cast hnoIdx)⟩
  no_recursive := fun s' c' => ⟨fun r => Fin.elim0 (r.cast (hnoRec s' c'))⟩
  projectable := hproj

/-- Ordinary non-nested smallness (`Inductive.SetSmall`) from universe bounds on ordinary fields
and predecessor-scoped recursive fields. -/
theorem setSmall_of_ordinary {ζ : Sigs} {ι : IndSig} {E : Env ζ} {I : Inductive ζ ι}
    (h0 : ι.nnested = 0)
    (hord : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecTele : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      TeleWF E I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive f).tele)
    (hrecIdx : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      ∃ idx₀ : Fin (ι.nindices (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f))) →
          Expr ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f),
        (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f)),
          ((I.ctors s c).recursive f).indices i =
            (idx₀ (i.cast (ι.allNindices_eq_nindices h0 _))).map (.step .refl)) ∧
        I.IdxWF E ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele)
          (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f)) Level.param
          (fun p => .var ⟨p.val, by omega⟩) idx₀) :
    I.SetSmall E :=
  ⟨h0, hord, fun s c f => ⟨hrecTele s c f, hrecIdx s c f⟩⟩

/-- Set-model support for an ordinary (`SetSmall`) inductive block. -/
theorem setSupported_of_ordinary {ζ : Sigs} {ι : IndSig} {E : Env ζ} {I : Inductive ζ ι}
    (hsmall : I.SetSmall E) : Entry.SetSupported E (.inductive I) :=
  .inl hsmall

/-- Set-model support for a genuinely nested (`ι.nnested ≠ 0`, `NestedSupported₀`) inductive block. -/
theorem setSupported_of_nested {ζ : Sigs} {ι : IndSig} {E : Env ζ} {I : Inductive ζ ι}
    (hne : ι.nnested ≠ 0) (hnest : I.NestedSupported₀ E) :
    Entry.SetSupported E (.inductive I) :=
  .inr ⟨hne, hnest⟩

/-- Single-step set-theoretic model extension (`Extend.setSupported`) for any admitted,
set-supported inductive block, preserving all predecessor atoms. -/
noncomputable def model_extend_inductive {ζ : Sigs} {ι : IndSig} {E : Env ζ} {I : Inductive ζ ι}
    (hE : EnvWF E) (hBlock : InductiveBlockWF E I)
    (hsupp : Entry.SetSupported E (.inductive I))
    (m : Env.Model.{0} E) :
    { m' : Env.Model.{0} (E.snoc (.inductive I)) //
      AtomsMap ((Env.Prefix.step Env.Prefix.refl : Env.Prefix E (E.snoc (.inductive I))).sigs)
        m.atoms m'.atoms } :=
  Extend.setSupported hE (.inductive hBlock) (fun h => nomatch h) hsupp m

/-! ### 4. Post-Admission Former, Constructor, Recursor, and ι-Rule Soundness -/

/-- Type soundness of each admitted inductive type former `I.s.{ls}` in `E' := E₀.snoc (.inductive I)`. -/
theorem admitted_ind_hasType {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hE' : EnvWF (E₀.snoc (.inductive I)))
    {ℓ n : Nat} {Γ : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) :
    let E' := E₀.snoc (.inductive I)
    let H := indHeadSpec E' .here s ls
    E'[Γ] ⊢ H.term.wkClosed : H.type.wkClosed := by
  have ⟨hTele, hBody⟩ := indHeadSpec_wf (η := .here) (s := s) (ls := ls) hE'
  exact (indHeadSpec (E₀.snoc (.inductive I)) .here s ls).term_hasType hTele hBody

/-- Type soundness of each admitted constructor in canonical field order in `E' := E₀.snoc (.inductive I)`. -/
theorem admitted_canonCtor_hasType {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hE' : EnvWF (E₀.snoc (.inductive I)))
    {ℓ n : Nat} {Γ : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) :
    let E' := E₀.snoc (.inductive I)
    let H := canonCtorHeadSpec E' .here s c ls
    E'[Γ] ⊢ H.term.wkClosed : H.type.wkClosed := by
  have ⟨hTele, hBody⟩ := canonCtorHeadSpec_wf (η := .here) (s := s) (c := c) (ls := ls) hE'
  exact (canonCtorHeadSpec (E₀.snoc (.inductive I)) .here s c ls).term_hasType hTele hBody

/-- Type soundness of an admitted constructor under any verified source field permutation `p`
(`Perm.TeleMatch` connecting source interleaved fields to Metalean's ordinary-then-recursive order). -/
theorem admitted_ctor_hasType {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hE' : EnvWF (E₀.snoc (.inductive I)))
    {ℓ n : Nat} {Γ : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ)
    (p : Perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
    (fields' : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ℓ ι.nparams
      (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)))
    (hfields' :
      (E₀.snoc (.inductive I))[((E₀.snoc (.inductive I)).get .here).block.params{ls} ++ fields'] ⊢ ok)
    (hmatch : p.TeleMatch
      (((((E₀.snoc (.inductive I)).get .here).block.ctors s c).fieldTele
        ((E₀.snoc (.inductive I)).get .here).block .here ls .var).castEnd (Nat.add_assoc ..))
      fields') :
    let E' := E₀.snoc (.inductive I)
    let H := ctorHeadSpec E' .here s c ls p fields'
    E'[Γ] ⊢ H.term.wkClosed : H.type.wkClosed := by
  have ⟨hTele, hBody⟩ := ctorHeadSpec_wf (η := .here) (s := s) (c := c) (ls := ls) hE' hfields' hmatch
  exact (ctorHeadSpec (E₀.snoc (.inductive I)) .here s c ls p fields').term_hasType hTele hBody

/-- Type soundness of each admitted recursor (primary or auxiliary sort `s`) at any authorized
elimination level `l` (`I.RecAllowed ls l`). -/
theorem admitted_recr_hasType {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hE' : EnvWF (E₀.snoc (.inductive I)))
    {ℓ n : Nat} {Γ : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (hallow : ((E₀.snoc (.inductive I)).get .here).block.RecAllowed ls l) :
    let E' := E₀.snoc (.inductive I)
    let H := recrHeadSpec E' .here s ls l
    E'[Γ] ⊢ H.term.wkClosed : H.type.wkClosed := by
  have ⟨hTele, hBody⟩ := recrHeadSpec_wf (η := .here) (s := s) (ls := ls) (l := l) hE' hallow
  exact (recrHeadSpec (E₀.snoc (.inductive I)) .here s ls l).term_hasType hTele hBody

/-- Primary computation-rule (`Defeq.iota`) soundness in `E' := E₀.snoc (.inductive I)`:
given well-typed parameters, motives, minor premises, ordinary fields, and recursive fields,
the saturated recursor applied to the constructor is definitionally equal to the minor premise
applied to the fields and induction hypotheses. -/
theorem admitted_iota_sound {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hE' : EnvWF (E₀.snoc (.inductive I)))
    {ℓ n : Nat} {Γ : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (ms : ι.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢ ok)
    (hallow : ((E₀.snoc (.inductive I)).get .here).block.RecAllowed ls l)
    (hps : ∀ p, (E₀.snoc (.inductive I))[Γ] ⊢ ps p :
      ((E₀.snoc (.inductive I)).get .here).block.paramType ls ps p)
    (hms : ∀ t, (E₀.snoc (.inductive I))[Γ] ⊢ ms t :
      (E₀.snoc (.inductive I)).allMotiveType .here ls ps l t)
    (hmins : ∀ t c₁, (E₀.snoc (.inductive I))[Γ] ⊢ mins t c₁ :
      (E₀.snoc (.inductive I)).allCaseFnType .here ls ps ms t c₁)
    (hfds : ∀ f, (E₀.snoc (.inductive I))[Γ] ⊢ fds f :
      (((((E₀.snoc (.inductive I)).get .here).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))
    (hrecFds : ∀ f, (E₀.snoc (.inductive I))[Γ] ⊢ recFds f :
      ((((E₀.snoc (.inductive I)).get .here).block.ctors s c).recursive f).instantiatedType
        ((E₀.snoc (.inductive I)).get .here).block .here ls ps (Fin.append ps fds))
    (hσ : (E₀.snoc (.inductive I))[Γ] ⊢ Fin.append ps fds ⊣
      (((E₀.snoc (.inductive I)).get .here).block.params ++
        (((E₀.snoc (.inductive I)).get .here).block.ctors s c).ordinaryTele){ls})
    (hres : (E₀.snoc (.inductive I))[Γ] ⊢
      ((E₀.snoc (.inductive I)).get .here).block.iotaType .here ls ps ms s c fds recFds : .sort l) :
    let E' := E₀.snoc (.inductive I)
    let B := (E'.get .here).block
    E'[Γ] ⊢ B.iotaLhs .here ls l ps ms mins s c fds recFds ≡
      B.iotaRhs .here ls l ps ms mins s c fds recFds :
      B.iotaType .here ls ps ms s c fds recFds := by
  have hB := hE'.inductiveWF .here
  exact Defeq.iota hallow hps hms hmins hfds hrecFds hres
    (hB.iotaLhs_hasType s c hallow hΓ hps hms hmins hfds hrecFds hσ hres)
    (hB.iotaRhs_hasType s c hallow hΓ hps hms hmins hfds hrecFds)

/-- Auxiliary (nested-container) computation-rule (`Defeq.auxIota`) soundness in
`E' := E₀.snoc (.inductive I)`. -/
theorem admitted_auxIota_sound {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hE' : EnvWF (E₀.snoc (.inductive I)))
    {ℓ n : Nat} {Γ : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (ms : ι.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢ ok)
    (hallow : ((E₀.snoc (.inductive I)).get .here).block.RecAllowed ls l)
    (hps : ∀ p, (E₀.snoc (.inductive I))[Γ] ⊢ ps p :
      ((E₀.snoc (.inductive I)).get .here).block.paramType ls ps p)
    (hms : ∀ t, (E₀.snoc (.inductive I))[Γ] ⊢ ms t :
      (E₀.snoc (.inductive I)).allMotiveType .here ls ps l t)
    (hmins : ∀ t c₁, (E₀.snoc (.inductive I))[Γ] ⊢ mins t c₁ :
      (E₀.snoc (.inductive I)).allCaseFnType .here ls ps ms t c₁)
    (hfds : ∀ f : Fin (ι.auxCtors a c).ctorNfields,
      let E' := E₀.snoc (.inductive I)
      let B := (E'.get .here).block
      let aux := B.auxSorts a
      let I_a := (E'.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E'[Γ] ⊢ fds f :
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{B.auxLevels a ls}.subst
          (Fin.append (B.auxParams .here a ls ps) fun previous : Fin f.val =>
            fds (previous.castLE f.isLt.le)))
    (hrecFds : ∀ f : Fin (ι.auxCtors a c).ctorNrecFields,
      let E' := E₀.snoc (.inductive I)
      let B := (E'.get .here).block
      let aux := B.auxSorts a
      let I_a := (E'.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      E'[Γ] ⊢ recFds f :
        ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
          I_a aux.head (B.auxLevels a ls) (B.auxParams .here a ls ps)
          (Fin.append (B.auxParams .here a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))) :
    let E' := E₀.snoc (.inductive I)
    let B := (E'.get .here).block
    E'[Γ] ⊢ E'.auxIotaLhs .here ls l ps ms mins a c fds recFds ≡
      B.auxIotaRhs .here ls l ps ms mins a c fds recFds :
      E'.auxIotaType .here ls ps ms a c fds recFds := by
  have hB := hE'.inductiveWF .here
  exact Defeq.auxIota hallow hps hms hmins hfds hrecFds
    (hB.auxIotaType_isType a c hΓ hps (hms (.inr a)) hfds hrecFds)
    (hB.auxIotaLhs_hasType a c hallow hΓ hps hms hmins hfds hrecFds)
    (hB.auxIotaRhs_hasType a c hallow hΓ hps hms hmins hfds hrecFds)


end Layered.Check
