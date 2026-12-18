import Layered.Check.CheckTyped
import Layered.Check.WorldMatches
import Layered.Check.QuotientDeclareSound
import Layered.Check.NativeFrame
import Layered.Nbe.NbeSoundness

/-!
# End-to-End Metalean Soundness for Declaration & Quotient Checking

Composes the outer physical refinement (`Layered.Check.CheckTyped`, `Layered.Check.WorldMatches`,
`Layered.Check.QuotientDeclareSound`) with the 177-rule Route L logical soundness theorem
(`Layered.Nbe.Sound.derives_sound`) and `Layered.Nbe.NbeSoundness`:

- `declCertificate_metalean_sound` & `declCertificate_envWF` — turns any `DeclCertificate` in a
  `NoLocals` frame into closed `Metalean` typing derivations (`L.E[.nil] ⊢ ty' : .sort lv`,
  `thm = true → lv = .zero`, `value = some v → L.E[.nil] ⊢ v' : ty'`) plus single-step
  `Metalean.EnvWF` extensions (`EnvWF (L.E.snoc (.axiom ty'))`, `EnvWF (L.E.snoc (.def ty' v'))`,
  `EnvWF (L.E.snoc (.opaque ty'))`).
- `check_typed_metalean_sound` — end-to-end Metalean soundness for `check.check_typed`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement (LocalContext ExprDenotes arenaCell arenaLen termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv)

namespace Layered.Check

/-! ### 1. Universe-Zero, Empty-Store Scope Frame, and Frozen-Overlay Helpers -/

/-- Under a duplicate-free universe parameter list `ps`, any Metalean level denoted by `Lvl.zero`
is syntactically `Level.zero`. -/
theorem lvlDenotes_zero_eq {ps : List U32} (hnd : ps.Nodup) {lv : Level ps.length}
    (h : LvlDenotes ps Lvl.zero lv) : lv = .zero := by
  classical
  apply Level.ext
  intro ν
  let φ : Assign := fun p =>
    if hex : ∃ i : Fin ps.length, ps[i] = p then ν hex.choose else 0
  have hmatch : AssignMatches ps φ ν := by
    intro i
    have hex : ∃ j : Fin ps.length, ps[j] = ps[i] := ⟨i, rfl⟩
    simp only [φ, hex, ↓reduceDIte]
    have heq : hex.choose = i := by
      have hspec : ps[hex.choose.val] = ps[i.val] := hex.choose_spec
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hspec)
    rw [heq]
  have hev := h ν φ hmatch
  change lv.eval ν = Level.zero.eval ν
  simpa [Lvl.zero, Level.eval_zero] using hev

/-- When the returned engine has no ambient checker locals (`en'.locals.val = []`), `OpenLocalsOK`
ensures `G'.locals Δ.context` is empty (even if the pooled store arena `en'.s.locals.val` still
retains slots from earlier contexts), giving a `NoLocals` frame matching `ScopeFrame`. -/
theorem noLocals_scopeFrame_of_empty_locals {W : World} {G' : Ghost} {Δ : Ctx} {en' : nbe.Engine}
    (hinv' : Inv W G' Δ en') (hloc : en'.locals.val = []) :
    ∃ Δ' : Ctx, NoLocals Δ' ∧ ScopeFrame G'.locals Δ Δ' := by
  let Δ' : Ctx := { Δ with locals := fun _ => none }
  have hcur : FrameCurrent Δ' G'.locals := by
    intro lid
    cases hgl : G'.locals Δ.context lid with
    | none => rfl
    | some l =>
      obtain ⟨_, hget, _⟩ := hinv'.extra.openLocals lid l hgl
      rw [hloc] at hget
      cases hget
  exact ⟨Δ', fun _ => rfl, hcur, rfl, rfl, rfl, rfl, rfl⟩

/-- When the returned store has no materialized locals (`en'.s.locals.val = []`), `LocalsBackedOK`
ensures `G'.locals` is empty at every context, giving a `NoLocals` frame matching `ScopeFrame`. -/
theorem noLocals_scopeFrame_of_empty_store {W : World} {G' : Ghost} {Δ : Ctx} {en' : nbe.Engine}
    (hinv' : Inv W G' Δ en') (hloc : en'.s.locals.val = []) :
    ∃ Δ' : Ctx, NoLocals Δ' ∧ ScopeFrame G'.locals Δ Δ' := by
  let Δ' : Ctx := { Δ with locals := fun _ => none }
  have hcur : FrameCurrent Δ' G'.locals := by
    intro lid
    cases hgl : G'.locals Δ.context lid with
    | none => rfl
    | some l =>
      obtain ⟨_, _, _, hget, _, _, _, _, _⟩ := hinv'.extra.localsBacked Δ.context lid l hgl
      rw [hloc] at hget
      cases hget
  exact ⟨Δ', fun _ => rfl, hcur, rfl, rfl, rfl, rfl, rfl⟩

/-- `Known.new ev ctx` satisfies `KnownOK ev ctx` for any context (unconditionally when
`ctx.live = true`, and assuming `KnownOK ev ctx ctx.known` when `ctx.live = false`). -/
theorem knownOK_of_context {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    (hdead : ctx.live = false → KnownOK ev ctx ctx.known)
    (hkn : nbe.Known.new ev ctx = Result.ok kn) : KnownOK ev ctx kn := by
  cases hlive : ctx.live with
  | false =>
    unfold nbe.Known.new synthetic.known at hkn
    simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hkn
    cases Result.ok_injective hkn
    exact hdead hlive
  | true =>
    have hres : ∀ text, synthetic.resolve ev ctx text =
        synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev text := by
      intro text
      obtain ⟨r, hr⟩ := position_ok text
      unfold synthetic.resolve
      rw [hr, bind_ok]
      simp only [hlive, ↓reduceIte]
      rfl
    unfold nbe.Known.new synthetic.known at hkn
    simp only [hlive, ↓reduceIte] at hkn
    unfold nbe.Known.resolved at hkn
    obtain ⟨o0, h0, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o1, h1, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o2, h2, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o3, h3, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o4, h4, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o5, h5, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o6, h6, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o7, h7, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o8, h8, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o9, h9, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o10, h10, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o11, h11, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o12, _, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o13, _, hkn⟩ := bind_eq_ok hkn
    cases Result.ok_injective hkn
    intro slot text hmem
    simp only [knownSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [hres] <;> assumption


/-! ### 2. `DeclCertificate` → Closed `Metalean` Typing & `EnvWF` Extensions -/

/-- Declaration input names: every constant/projection owner occurring in `d.ty` or (when present)
in `value`. -/
def DeclInputNames (W : World) (d : env.Decl) (value : Option U32) (c : U32) : Prop :=
  CTermNames W.node d.ty c ∨ ∃ v, value = some v ∧ CTermNames W.node v c

private theorem noLocals_cctxNames_false' {W : World} {Δ : Ctx} (hnl : NoLocals Δ) {c : U32}
    (h : CCtxNames W.node Δ c) : False := by
  obtain ⟨_, _, hloc, _⟩ := h
  rw [hnl] at hloc
  cases hloc

private theorem cenvNames_empty_false' {W : World} {c : U32}
    (h : CEnvNames W.node CEnv.empty c) : False :=
  CEnvNames.empty_cells h

private theorem cenvRepOn_empty' {W : World} {L : LogicalWorld}
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    (P : Nat → Prop) :
    CEnvRepOn W L Γ ρ CEnv.empty L.ps L.hnodup 0 Level.param Fin.elim0 P := by
  refine ⟨fun _ _ hm => ?_, fun v => v.elim0, fun _ _ h => ?_, fun _ hi _ => (Nat.not_lt_zero _ hi).elim⟩
  · intro i; dsimp only [CEnv.empty, CEnv.subst]; rw [Level.eval_param]; exact hm i
  · simp [CEnv.empty, CEnv.cell, CEnv.cells] at h

private theorem subst_elim0_zero' {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) :
    e.subst Fin.elim0 = e := by
  have heq : (Fin.elim0 : Subst ζ ℓ 0 0) = Subst.id := by
    funext v; exact v.elim0
  rw [heq, Expr.subst_id]

/-- Closed inference, normalization and value-checking derivations give typing judgments in every agreeing logical world. -/
theorem closedDerivations_metalean_sound {W : World} {g : GenContextC} {Δ : Ctx}
    {d : env.Decl} {value : Option U32} {thm : Bool} {τ : CVal} {u : Lvl}
    (hkm : GenKnownMatch W g) (hnl : NoLocals Δ) (huns : Δ.unsafe_ = false)
    (hdInf : Derives W Δ (.infer .full CEnv.empty d.ty τ)) (hdWhnf : Derives W Δ (.whnf τ (.sort u)))
    (hthm : thm = true → u = Lvl.zero)
    (hvalDer : ∀ v, value = some v → Derives W Δ (.checkValue true CEnv.empty v d.ty))
    (L : LogicalWorld) (hL : WorldAgreesC W g (DeclInputNames W d value) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false) :
    ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
      (L.E[.nil] ⊢ ty' : .sort lv) ∧
      (thm = true → lv = .zero) ∧
      (∀ ty₂ : Expr L.ζ L.ps.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
        L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
      (∀ v, value = some v →
        ∃ v' : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
          ExprProjTeleOK L.E L.B L.nodes v v' ∧
          (L.E[.nil] ⊢ v' : ty') ∧
          (∀ v₂ : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v₂ →
            L.E[.nil] ⊢ v' ≡ v₂ : ty')) := by
  have hMInf : MotiveInferFull W g Δ CEnv.empty d.ty τ := derives_sound hkm hdInf
  have hMWh : MotiveWhnf W g Δ τ (.sort u) := derives_sound hkm hdWhnf
  have hL_inf : WorldAgreesC W g (Form.inputNames W Δ (.infer .full CEnv.empty d.ty τ)) L :=
    hL.of_sub (fun c hc => by
      rcases hc with hctx | hce | hct
      · exact (noLocals_cctxNames_false' hnl hctx).elim
      · exact (cenvNames_empty_false' hce).elim
      · exact .inl hct)
  let ρ₀ : VarMap L.ζ L.ps.length 0 := VarMap.empty
  have hβ₀ : RigidDomBelow ρ₀.rigid 0 := fun _ h => (h rfl).elim
  have hσB : CEnv.empty.Below 0 := CEnv.Below.root
  obtain ⟨hτB, ty', T', hdenTy, hptTy, hTRep, htyT, huniqTy⟩ :=
    hMInf.2 huns L hL_inf hLps hLu
      0 .nil ρ₀ .nil (fun _ => none) Fin.elim0 .nil CtxEquiv.nil (fun v => v.elim0)
      hβ₀ (LocalsOK.of_noLocals hnl) hσB rfl FreeMapAgrees.empty (cenvRepOn_empty' _)
  have hL_wh : WorldAgreesC W g (Form.inputNames W Δ (.whnf τ (.sort u))) L :=
    hL_inf.mono (fun c hc => by
      rcases hc with hctx | hcv
      · exact (noLocals_cctxNames_false' hnl hctx).elim
      · exact hMInf.1.1 c hcv)
  obtain ⟨uT, hTsort⟩ := htyT.regular
  obtain ⟨_, s', hsRep, hsEq⟩ :=
    hMWh.2 L hL_wh 0 .nil ρ₀ T' .nil hβ₀ (LocalsPartialOK.of_noLocals hnl) hτB hTRep ⟨.sort uT, hTsort⟩
  cases hsRep with
  | @sort _ lv hlv =>
    have hTsEq := hsEq (.sort uT) hTsort
    have htySort : L.E[.nil] ⊢ ty' : .sort lv := by
      rw [← subst_elim0_zero' ty']
      exact Defeq.defeqDF hTsEq htyT
    have hthmLv : thm = true → lv = .zero := fun ht => by
      rw [hthm ht] at hlv
      exact lvlDenotes_zero_eq L.hnodup hlv
    have huniqTy' : ∀ ty₂ : Expr L.ζ L.ps.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
        L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv := fun ty₂ hden₂ => by
      have h := Defeq.defeqDF hTsEq (huniqTy ty₂ hden₂)
      rwa [subst_elim0_zero', subst_elim0_zero'] at h
    refine ⟨lv, ty', hdenTy, hptTy, htySort, hthmLv, huniqTy', fun v hv => ?_⟩
    have hdCV := hvalDer v hv
    have hMCV : MotiveCheckValue W g Δ true CEnv.empty v d.ty := derives_sound hkm hdCV
    have hL_cv : WorldAgreesC W g (Form.inputNames W Δ (.checkValue true CEnv.empty v d.ty)) L :=
      hL.of_sub (fun c hc => by
        rcases hc with hctx | hce | hcv | hct
        · exact (noLocals_cctxNames_false' hnl hctx).elim
        · exact (cenvNames_empty_false' hce).elim
        · exact .inr ⟨v, hv, hcv⟩
        · exact .inl hct)
    obtain ⟨v', hdenV, hptV, hvTy, huniqV⟩ :=
      hMCV huns L hL_cv hLps hLu
        0 .nil ρ₀ .nil .nil (fun _ => none) Fin.elim0 ty' lv .nil CtxEquiv.nil (fun w => w.elim0)
        hβ₀ (LocalsOK.of_noLocals hnl) hσB rfl FreeMapAgrees.empty (cenvRepOn_empty' _) hdenTy hptTy (by rwa [subst_elim0_zero'])
    rw [subst_elim0_zero', subst_elim0_zero'] at hvTy
    refine ⟨v', hdenV, hptV, hvTy, fun v₂ hden₂ => ?_⟩
    have h := huniqV v₂ hden₂
    rwa [subst_elim0_zero', subst_elim0_zero', subst_elim0_zero'] at h

/-- **Certificate soundness:** any `DeclCertificate` in a `NoLocals` frame of a safe declaration
yields real closed `Metalean` typing derivations in every agreeing `LogicalWorld`:
- `L.E[.nil] ⊢ ty' : .sort lv` (with `thm = true → lv = .zero`),
- `ExprDenotes` + `ExprProjTeleOK` + alternate-reading agreement for `d.ty`, and
- when `value = some v`, `L.E[.nil] ⊢ v' : ty'` + `ExprDenotes` + `ExprProjTeleOK` + agreement. -/
theorem declCertificate_metalean_sound {W : World} {g : GenContextC} {T : LocalTable}
    {Δ Δ' : Ctx} {d : env.Decl} {value : Option U32} {thm : Bool}
    (hkm : GenKnownMatch W g)
    (hcert : DeclCertificate W T Δ d value thm)
    (hf : ScopeFrame T Δ Δ')
    (hnl : NoLocals Δ')
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hL : WorldAgreesC W g (DeclInputNames W d value) L)
    (hLps : L.ps = Δ.params)
    (hLu : L.unsafe_ = false) :
    ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
      (L.E[.nil] ⊢ ty' : .sort lv) ∧
      (thm = true → lv = .zero) ∧
      (∀ ty₂ : Expr L.ζ L.ps.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
        L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
      (∀ v, value = some v →
        ∃ v' : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
          ExprProjTeleOK L.E L.B L.nodes v v' ∧
          (L.E[.nil] ⊢ v' : ty') ∧
          (∀ v₂ : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v₂ →
            L.E[.nil] ⊢ v' ≡ v₂ : ty')) := by
  obtain ⟨τ, u, ty, prop, val⟩ := hcert
  obtain ⟨inferred, sort⟩ := ty Δ' hf
  exact closedDerivations_metalean_sound hkm hnl (hf.2.2.2.2.1.trans huns)
    inferred sort prop (fun v hv => val v hv Δ' hf) L hL (hLps.trans hf.2.2.1.symm) hLu

/-- **M1 single-step `Metalean.EnvWF` extension from a `DeclCertificate`:**
extends `L.E` with `.axiom ty'` unconditionally (and with `.def ty' v'` and `.opaque ty'`
whenever `value = some v`), preserving `EnvWF`. -/
theorem declCertificate_envWF {W : World} {g : GenContextC} {T : LocalTable}
    {Δ Δ' : Ctx} {d : env.Decl} {value : Option U32} {thm : Bool}
    (hkm : GenKnownMatch W g)
    (hcert : DeclCertificate W T Δ d value thm)
    (hf : ScopeFrame T Δ Δ')
    (hnl : NoLocals Δ')
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hL : WorldAgreesC W g (DeclInputNames W d value) L)
    (hLps : L.ps = Δ.params)
    (hLu : L.unsafe_ = false) :
    ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
      (L.E[.nil] ⊢ ty' : .sort lv) ∧
      (thm = true → lv = .zero) ∧
      EnvWF (L.E.snoc (.axiom ty')) ∧
      (∀ v, value = some v →
        ∃ v' : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
          (L.E[.nil] ⊢ v' : ty') ∧
          EnvWF (L.E.snoc (.def ty' v')) ∧
          EnvWF (L.E.snoc (.opaque ty'))) := by
  obtain ⟨lv, ty', hdenTy, _, htySort, hthmLv, _, hval⟩ :=
    declCertificate_metalean_sound hkm hcert hf hnl huns L hL hLps hLu
  refine ⟨lv, ty', hdenTy, htySort, hthmLv,
    EnvWF.snoc L.hE (.«axiom» ⟨lv, htySort⟩), fun v hv => ?_⟩
  obtain ⟨v', hdenV, _, hvTy, _⟩ := hval v hv
  exact ⟨v', hdenV, hvTy,
    EnvWF.snoc L.hE (.«def» ⟨lv, htySort⟩ hvTy),
    EnvWF.snoc L.hE (.«opaque» hvTy ⟨lv, htySort⟩)⟩

/-! ### 3. End-to-End Metalean Soundness for `check_typed` and `check_declaration` -/

/-- **End-to-end Metalean soundness for `check.check_typed`:**
when a safe declaration is accepted on an engine with no ambient checker locals
(`en.locals.val = []`, even if the pooled store `en.s.locals` retains slots from earlier contexts),
every agreeing `LogicalWorld` obtains full closed `Metalean` typing + `EnvWF` extensions
for `d.ty` (at `.sort .zero` for theorems) and `value`. -/
theorem check_typed_metalean_sound {W : World} {g : GenContextC} {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {d : env.Decl} {value : Option U32} {thm : Bool}
    (hkm : GenKnownMatch W g)
    (hinv : Inv W G Δ en)
    (huns : Δ.unsafe_ = false)
    (h : check.check_typed en d value thm = Result.ok (.Ok (), en'))
    (hlocEmpty : en.locals.val = []) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ∀ (L : LogicalWorld),
        WorldAgreesC W g (DeclInputNames W d value) L →
        L.ps = Δ.params → L.unsafe_ = false →
        ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
          ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
          (L.E[.nil] ⊢ ty' : .sort lv) ∧
          (thm = true → lv = .zero) ∧
          EnvWF (L.E.snoc (.axiom ty')) ∧
          (∀ ty₂ : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
            L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
          (∀ v, value = some v →
            ∃ v' : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
              ExprProjTeleOK L.E L.B L.nodes v v' ∧
              (L.E[.nil] ⊢ v' : ty') ∧
              EnvWF (L.E.snoc (.def ty' v')) ∧
              EnvWF (L.E.snoc (.opaque ty')) ∧
              (∀ v₂ : Expr L.ζ L.ps.length 0,
                ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v₂ →
                L.E[.nil] ⊢ v' ≡ v₂ : ty')) := by
  obtain ⟨G', hp, hcert⟩ := check_typed_sound W hinv h
  have hloc' : en'.locals.val = [] := by rw [hp.sameLocalsVec]; exact hlocEmpty
  obtain ⟨Δ', hnl, hf⟩ := noLocals_scopeFrame_of_empty_locals hp.inv hloc'
  refine ⟨G', hp, fun L hL hLps hLu => ?_⟩
  obtain ⟨lv, ty', hdenTy, hptTy, htySort, hthmLv, huniqTy, hval⟩ :=
    declCertificate_metalean_sound hkm hcert hf hnl huns L hL hLps hLu
  refine ⟨lv, ty', hdenTy, hptTy, htySort, hthmLv,
    EnvWF.snoc L.hE (.«axiom» ⟨lv, htySort⟩), huniqTy, fun v hv => ?_⟩
  obtain ⟨v', hdenV, hptV, hvTy, huniqV⟩ := hval v hv
  exact ⟨v', hdenV, hptV, hvTy,
    EnvWF.snoc L.hE (.«def» ⟨lv, htySort⟩ hvTy),
    EnvWF.snoc L.hE (.«opaque» hvTy ⟨lv, htySort⟩), huniqV⟩


end Layered.Check
