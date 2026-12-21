import LeapRefinement.Host.Twin.Bodies.L015_0
import LeapRefinement.Host.PureRun
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesD
import SessionTheory.ListLemmas

/-!
# Batch D: `projection_type_loop0_loop0`, `projection_type_loop0`, and `projection_type`

Proves step preservation on `Proof.Core` for all 3 `projection_type` components:
- `nbe.Engine.projection_type_loop0_loop0` (`ProjTypeLoop0Loop0Spec`),
- `nbe.Engine.projection_type_loop0` (`ProjTypeLoop0Spec`),
- `nbe.Engine.projection_type` (`ProjTypeSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Models

namespace Layered.Nbe.Physical

private theorem range_next_u32_spec {iter iter' : core.ops.range.Range U32} {o : Option U32}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = ok (o, iter')) :
    (iter.start.val < iter.end.val →
      o = some iter.start ∧ iter'.start.val = iter.start.val + 1 ∧ iter'.end = iter.end) ∧
    (iter.end.val ≤ iter.start.val → o = none ∧ iter' = iter) := by
  have hsp := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .U32)
    (cloneInst := core.clone.CloneU32)
    (partialOrdInst := core.cmp.PartialOrdU32)
    (fun _ => rfl)
    (fun _ _ => rfl)
    iter
  change core.iter.range.IteratorRange.next core.iter.range.StepU32 iter ⦃ _ ⦄ at hsp
  rw [h, WP.spec_ok] at hsp
  obtain ⟨hcond, hend⟩ := hsp
  constructor
  · intro hlt
    rw [ite_eq_left hlt] at hcond
    exact ⟨hcond.1, hcond.2, hend⟩
  · intro hge
    have hnot : ¬ (iter.start.val < iter.end.val) := by omega
    rw [ite_eq_right hnot] at hcond
    refine ⟨hcond.1, ?_⟩
    cases iter; cases iter'; simp only at hcond hend
    have h1 := hcond.2; subst h1; subst hend; rfl

private theorem piRep_lift_origin {W G} {Δ : Ctx} {R pi P o₁ o₂}
    (hpi : PiRep W G R pi P o₁) (href : o₁.Refines o₂) :
    PiRep W G R pi P o₂ := by
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpi
    refine ⟨σ, henv, rfl, huE.trans href, ?_, ?_⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfd hf
      cases ho : o₂ with
      | independent =>
        have hthis := href { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfb hf
      cases ho : o₂ with
      | independent =>
        have hthis := href { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, σ, hsv, hpR, rfl, henv, huP.trans href⟩
  | Value p =>
    obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP.trans href⟩

private theorem piRep_mono_post {W G1 G2 Δ en1 en2 pi P o}
    (hp : EnginePost W G1 Δ en1 en2 G2) (hpi : PiRep W G1 (EngineRd en1) pi P o) :
    PiRep W G2 (EngineRd en2) pi P o := by
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpi
    exact ⟨σ, henv.mono hp.ext, rfl, by rw [hp.ghost.envOrigin henv]; exact huE, hfd, hfb⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, σ, hp.ext.vals _ _ hsv, hpR.mono hp.ext, rfl, henv.mono hp.ext,
      by rw [hp.ghost.valOrigin hpR]; exact huP⟩
  | Value p =>
    obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpi
    exact ⟨d, D, env1, σ, b, hp.ext.vals _ _ hsv, hpR.mono hp.ext, rfl, henv.mono hp.ext,
      by rw [hp.ghost.valOrigin hpR]; exact huP⟩

private theorem spineHandles_mono_pt {R R' : Rd} (hx : StoreExtends R R') {sp : U32} {vs : List nbe.V}
    (h : SpineHandles R sp vs) : SpineHandles R' sp vs := by
  obtain ⟨nd, hnd, hlen, hat⟩ := h
  exact ⟨nd, hx.spines _ _ hnd, hlen, fun k hk => hx.spine_args _ _ (hat k hk)⟩

private theorem spine_forall2_pt {R : Rd} {sp : U32} {args : List CVal} {vs : List nbe.V}
    (hsp : Reads R .spine sp args) (hbvs : SpineHandles R sp vs) :
    List.Forall₂ (ReadsVal R) vs args := by
  cases hsp with
  | @spine _ nd0 vs0 _ hnd0 hvs0 hlen0 hall0 hreads0 =>
    obtain ⟨nd1, hnd1, hlen1, ha1⟩ := hbvs
    have hndEq : nd1 = nd0 := Option.some.inj (hnd1.symm.trans hnd0)
    subst hndEq
    have hvsEq : vs = vs0 := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < vs.length
      · have hk0 : k < vs0.length := by omega
        have h1 := ha1 k hk
        have h2 := hall0 k hk0
        have hEq : vs[k]'hk = vs0[k]'hk0 := Option.some.inj (h1.symm.trans h2)
        rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk0, hEq]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [hvsEq]
    exact List.forall₂_iff_get.mpr ⟨by omega, fun k hk1 hk2 => hreads0 k hk1⟩

private theorem pi_uses_binder_avoids {W G Δ en en' pi P o uses}
    (hinv : Inv W G Δ en) (hpi : PiRep W G (EngineRd en) pi P o)
    (h : nbe.Engine.pi_uses_binder en pi = ok (uses, en')) :
    en' = en ∧ (uses = false → PiAvoids W P) := by
  obtain ⟨heq, hmatch⟩ := pi_uses_binder_spec hinv h
  refine ⟨heq, fun hf => ?_⟩
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, _, rfl, _, _, _⟩ := hpi
    exact hmatch hf
  | Closure p env1 b =>
    obtain ⟨d, σ, _, _, rfl, _, _⟩ := hpi
    exact hmatch hf
  | Value p =>
    obtain ⟨d, D, env1, σ, b, _, hpR, rfl, _, _⟩ := hpi
    exact hmatch _ hpR hf

private theorem projectionFields_prepend {W : World} {G₁ G₂ G₃ G₄ : Ghost} {Δ : Ctx}
    {self₁ self₂ self₃ out : nbe.Engine} {o : LocalOrigin} {field : nbe.V}
    {a P fieldVal T₀ T' T₂ : CVal} {n i : U32} {prop : Bool} {start next : Nat}
    {tcNext : TyCode}
    (advance : next = start + 1) (bound : start < i.val) (pi : IsPi P)
    (first : EnginePost W G₁ Δ self₁ self₂ G₂) (second : EnginePost W G₂ Δ self₂ self₃ G₃)
    (tail : EnginePost W G₃ Δ self₃ out G₄)
    (whnf : Evidence W G₁.locals o (.whnf T₀ P))
    (tyEv : TyEvalEv W G₄.locals o tcNext T')
    (bridge : ∀ T value, LocalTable.Grows G₃.locals T →
      TyEvalEv W T (o.join (G₂.handles.val field)) tcNext value →
      ∀ context, FrameCurrent context T → o.Allows context → Derives W context (.inst P fieldVal value))
    (fieldKind : (∃ D, (prop = true → Evidence W G₂.locals o (.dom P D) ∧
        Evidence W G₂.locals o (.propGuard prop D)) ∧ Evidence W G₂.locals o (.project a n start fieldVal)) ∨
      (fieldVal = .unused ∧ PiAvoids W P))
    (fields : Evidence W G₄.locals o (.projFields a n prop next i.val T' T₂)) :
    Evidence W G₄.locals o (.projFields a n prop start i.val T₀ T₂) := by
  have grow₂ := (second.ghost.trans tail.ghost second.ext).locals
  have grow₁ := (first.ghost.trans (second.ghost.trans tail.ghost second.ext) first.ext).locals
  have eval : TyEvalEv W G₄.locals (o.join (G₂.handles.val field)) tcNext T' := tyEv.mono_origin (fun _ allows => LocalOrigin.join_allows_left allows)
  have instantiate := bridge G₄.locals T' tail.ghost.locals eval
  intro context current allows
  have startWhnf := Evidence.mono_locals grow₁ whnf context current allows
  have rest : Derives W context (.projFields a n prop (start + 1) i.val T' T₂) :=
    advance ▸ fields context current allows
  rcases fieldKind with ⟨D, guard, project⟩ | ⟨rfl, avoids⟩
  · exact .projFieldsUses bound startWhnf pi
      (fun hit => Evidence.mono_locals grow₂ (guard hit).1 context current allows)
      (fun hit => Evidence.mono_locals grow₂ (guard hit).2 context current allows)
      (Evidence.mono_locals grow₂ project context current allows)
      (instantiate context current allows) rest
  · exact .projFieldsAvoids bound startWhnf pi avoids (instantiate context current allows) rest

/-- Batch D step theorem for `nbe.Engine.projection_type_loop0_loop0` on `Proof.Core`. -/
theorem projection_type_loop0_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjTypeLoop0Loop0Spec W (Proof.Core.projection_type_loop0_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.projection_type_loop0_loop0.eq_body]
  intro G Δ iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
    i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
    s1 s2 dm1 e c s3 s4 dm2 e1 c1 s5 s6 dm3 e2 c2 s7 s8 dm4 e3 c3 s9 s10 dm5 e4 c4
    a A tc o out hinv hsR hle hend htyR haBel hABel htcBel hoA hsUs htyUs htyA hcall
  core_opaque dsimp only [Proof.Core.projection_type_loop0_loop0.body] at hcall
  have hsV : ValAt G Δ (EngineRd en) en.d s := ⟨a, hsR, haBel, hsUs Δ hoA⟩
  obtain ⟨⟨o1, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_u32_spec hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst hoptSome
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val haBel hABel) htyA htypi
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        obtain ⟨⟨b4, self2⟩, hpub, hcall⟩ := bind_eq_ok hcall
        have ⟨hself2, hpubFalse⟩ := pi_uses_binder_avoids hp1.inv hpiR_o hpub
        subst self2
        obtain ⟨s12, hs12, hcall⟩ := bind_eq_ok hcall
        obtain ⟨s13, hs13, hcall⟩ := bind_eq_ok hcall
        have hs12Spec :
            (∃ G2 self2' field fieldVal, s12 = .inl (self2', iter1, field) ∧
              EnginePost W G1 Δ self1 self2' G2 ∧
              ReadsVal (EngineRd self2') field fieldVal ∧
              ScopedBy (fun k => a.Below k ∧ A.Below k) fieldVal ∧
              UsableBy o (G2.handles.val field) ∧
              ((∃ D, (prop = true → Evidence W G2.locals o (.dom P D) ∧
                  Evidence W G2.locals o (.propGuard prop D)) ∧
                Evidence W G2.locals o (.project a n iter.start.val fieldVal)) ∨
               (fieldVal = .unused ∧ PiAvoids W P))) ∨
            (∃ G2 rErr self2', s12 = .inr (rErr, self2') ∧ EnginePost W G1 Δ self1 self2' G2 ∧
              ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2' err) := by
          cases b4 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs12
            cases Result.ok_injective hs12
            exact .inl ⟨G1, self1, nbe.UNUSED, .unused, rfl, EnginePost.refl hp1.inv,
              .unused hp1.inv.extra.unused0.1, fun _ _ => .unused,
              by rw [hp1.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
              .inr ⟨rfl, hpubFalse rfl⟩⟩
          | true =>
            simp only [↓reduceIte] at hs12
            obtain ⟨s13a, hs13a, hs12⟩ := bind_eq_ok hs12
            obtain ⟨s14a, hs14a, hs12⟩ := bind_eq_ok hs12
            have hs13aSpec :
                (∃ G2 self2', s13a = .inl (self2', iter1) ∧ EnginePost W G1 Δ self1 self2' G2 ∧
                  (prop = true → ∃ D, Evidence W G2.locals o (.dom P D) ∧
                    Evidence W G2.locals o (.propGuard prop D))) ∨
                (∃ G2 rErr self2', s13a = .inr (rErr, self2') ∧ EnginePost W G1 Δ self1 self2' G2 ∧
                  ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2' err) := by
              cases prop with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs13a
                cases Result.ok_injective hs13a
                exact .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => nomatch hc0⟩
              | true =>
                simp only [↓reduceIte] at hs13a
                obtain ⟨⟨r1, self3⟩, hdom, hs13a⟩ := bind_eq_ok hs13a
                obtain ⟨G2, hp2, hdomOut⟩ := hc.pi_domain hp1.inv hpiR_o
                  (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel)) hoA hdom
                cases r1 with
                | Err e1 =>
                  cases Result.ok_injective hs13a
                  exact .inr ⟨G2, .Err e1, self3, rfl, hp2, e1, rfl, hdomOut⟩
                | Ok valD =>
                  obtain ⟨D, hDR, hscD, huD, hevD⟩ := hdomOut
                  obtain ⟨⟨r2, self4⟩, hisp, hs13a⟩ := bind_eq_ok hs13a
                  obtain ⟨G3, hp3, hispOut⟩ := hc.is_prop_type hp2.inv hDR
                    (hp2.sameD ▸ hp1.sameD ▸ hscD en.d.val (hscP en.d.val (htcBel en.d.val haBel hABel)))
                    (huD Δ hoA) hisp
                  have hp23 := hp2.trans hp3
                  cases r2 with
                  | Err e2 =>
                    cases Result.ok_injective hs13a
                    exact .inr ⟨G3, .Err e2, self4, rfl, hp23, e2, rfl, hispOut⟩
                  | Ok isP =>
                    cases isP with
                    | true =>
                      cases Result.ok_injective hs13a
                      exact .inl ⟨G3, self4, rfl, hp23, fun _ => ⟨D,
                        Evidence.mono_locals hp3.ghost.locals hevD,
                        fun Δ' hcur hΔ' => .propGuardCheck (hispOut Δ' hcur (huD Δ' hΔ'))⟩⟩
                    | false =>
                      obtain ⟨⟨f1, self5⟩, hperr, hs13a⟩ := bind_eq_ok hs13a
                      obtain ⟨hpE, hfail⟩ := projection_error_spec hp23.inv hperr
                      have hf1 := hfail a (hsR1.mono hp23.ext) (hp23.sameD ▸ hp1.sameD ▸ haBel)
                        (by rw [hp23.ghost.valOrigin hsR1]; exact hsA1)
                      cases Result.ok_injective hs13a
                      exact .inr ⟨G3, .Err f1, self5, rfl, hp23.trans hpE, f1, rfl, hf1⟩
            rcases hs13aSpec with ⟨G2, self2', rfl, hp2, hpropEv⟩ | ⟨G2, rErr, self2', rfl, hp2, err, rfl, hf_hp2⟩
            · obtain ⟨⟨r2, self4⟩, hproj, hs14a⟩ := bind_eq_ok hs14a
              have hsUs2 : UsableBy o (G2.handles.val s) := by
                rw [(hp1.trans hp2).ghost.valOrigin hsR]; exact hsUs
              obtain ⟨G3, hp3, hprojOut⟩ := hc.project hp2.inv (hsR.mono (hp1.ext.trans hp2.ext))
                (hp2.sameD ▸ hp1.sameD ▸ haBel) (hsUs2 Δ hoA) hproj
              have hp23 := hp2.trans hp3
              cases r2 with
              | Err e2 =>
                cases Result.ok_injective hs14a
                cases Result.ok_injective hs12
                exact .inr ⟨G3, .Err e2, self4, rfl, hp23, e2, rfl, hprojOut⟩
              | Ok fvH =>
                cases Result.ok_injective hs14a
                cases Result.ok_injective hs12
                obtain ⟨fv, hfvR, hscFv, huFv, hevFv⟩ := hprojOut
                refine .inl ⟨G3, self4, fvH, fv, rfl, hp23, hfvR, fun k hk => hscFv k hk.1,
                  huFv.trans hsUs2, .inl ?_⟩
                cases prop with
                | false =>
                  exact ⟨.unused, fun hc0 => (nomatch hc0),
                    fun Δ' hcur hΔ' => hevFv Δ' hcur (hsUs2 Δ' hΔ')⟩
                | true =>
                  obtain ⟨D, hdomD, hpgD⟩ := hpropEv rfl
                  exact ⟨D, fun _ => ⟨Evidence.mono_locals hp3.ghost.locals hdomD,
                    Evidence.mono_locals hp3.ghost.locals hpgD⟩,
                    fun Δ' hcur hΔ' => hevFv Δ' hcur (hsUs2 Δ' hΔ')⟩
            · cases Result.ok_injective hs14a
              cases Result.ok_injective hs12
              exact .inr ⟨G2, .Err err, self2', rfl, hp2, err, rfl, hf_hp2⟩
        rcases hs12Spec with ⟨G2, self2', field, fieldVal, rfl, hp2, hfvR, hscFv, huFv, hfieldKind⟩ |
            ⟨G2, rErr, self2', rfl, hp2, err, rfl, hf_hp2⟩
        · have hp12 := hp1.trans hp2
          obtain ⟨⟨r1, self4⟩, hpia, hs13⟩ := bind_eq_ok hs13
          have hpiR2 := piRep_mono_post hp2 hpiR_o
          obtain ⟨G3, hp3, hpiaOut⟩ := hc.pi_apply hp2.inv hpiR2 hfvR
            (hp12.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel))
            (hp12.sameD ▸ hscFv en.d.val ⟨haBel, hABel⟩) hoA (huFv Δ hoA) hpia
          have hp13 := hp12.trans hp3
          cases r1 with
          | Err e5 =>
            cases Result.ok_injective hs13
            cases Result.ok_injective hcall
            exact ⟨fun r en' heq => by cases heq; exact ⟨G3, hp13, e5, rfl, hpiaOut⟩,
                   fun _ _ heq => nomatch heq⟩
          | Ok tyNext =>
            cases Result.ok_injective hs13
            obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
            have hjoinRef : (o.join (G2.handles.val field)).Refines o := by
              intro Δ' hΔ'
              exact (LocalOrigin.join_allows_refines hΔ' (huFv Δ' hΔ')).1
            have hsUs3 : UsableBy o (G3.handles.val s) := by
              rw [hp13.ghost.valOrigin hsR]; exact hsUs
            have htcNextBelFull : ∀ k, a.Below k → A.Below k → tcNext.Below k := fun k haK hAK =>
              htcNextBel k (hscP k (htcBel k haK hAK)) (hscFv k ⟨haK, hAK⟩)
            have hrec := hc.projection_type_loop0_0 hp3.inv (hsR.mono hp13.ext)
              (hiter1Start ▸ (hend ▸ Nat.succ_le_of_lt hlt)) (hiter1End.trans hend) htcNextR
              (hp13.sameD ▸ haBel) (hp13.sameD ▸ hABel) htcNextBelFull hoA hsUs3
              (htyNextUs.trans hjoinRef) htyNextA hcall
            refine ⟨fun r en' heq => ?_, fun valOut enOut heq => ?_⟩
            · obtain ⟨G4, hp4, err, herr⟩ := hrec.1 r en' heq
              exact ⟨G4, hp13.trans hp4, err, herr⟩
            · obtain ⟨G4, τ, T', T2, P2, hp4, hvalR, hscτ, huτ, htyEv', hpfEv, hwh2, hpi2, hdom2, hpg2⟩ :=
                hrec.2 valOut enOut heq
              have hp14 := hp13.trans hp4
              have hg14 := ((hp2.trans hp3).ghost.trans hp4.ghost (hp2.ext.trans hp3.ext)).locals
              have htyEv0_4 := htyEv0_o.mono_locals hg14
              exact ⟨G4, τ, T0, T2, P2, hp14, hvalR, hscτ, huτ, htyEv0_4,
                projectionFields_prepend hiter1Start (hend ▸ hlt) hpiR_o.isPi hp2 hp3 hp4
                  hwh0_o htyEv' (fun T value grow eval current frame allows =>
                    hinstBridge T value grow eval current frame (hjoinRef current allows)) hfieldKind hpfEv,
                hwh2, hpi2, hdom2, hpg2⟩
        · cases Result.ok_injective hs13
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp1.trans hp2, err, rfl, hf_hp2⟩,
                 fun _ _ heq => nomatch heq⟩
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst hnone
    have hstartEq : iter.start.val = i.val := by rw [hend] at hge; omega
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val haBel hABel) htyA htypi
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        obtain ⟨⟨r1, self2⟩, hdom, hcall⟩ := bind_eq_ok hcall
        obtain ⟨s12, hs12, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G2, hp2, hdomOut⟩ := hc.pi_domain hp1.inv hpiR_o
          (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel)) hoA hdom
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e1 =>
          cases Result.ok_injective hs12
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp12, e1, rfl, hdomOut⟩,
                 fun _ _ heq => nomatch heq⟩
        | Ok valT =>
          obtain ⟨τ, hτR, hscτ, huτ, hevDom⟩ := hdomOut
          obtain ⟨s13, hs13, hs12⟩ := bind_eq_ok hs12
          cases prop with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs13
            cases Result.ok_injective hs13
            cases Result.ok_injective hs12
            cases Result.ok_injective hcall
            refine ⟨fun _ _ heq => (nomatch heq), fun valOut enOut heq => ?_⟩
            cases heq
            refine ⟨G2, τ, T0, T0, P, hp12, hτR,
              fun k hk => hscτ k (hscP k (htcBel k hk.1 hk.2)), huτ,
              htyEv0_o.mono_locals hp2.ghost.locals,
              fun _ _ _ => hstartEq ▸ .projFieldsDone,
              Evidence.mono_locals hp2.ghost.locals hwh0_o, hpiR_o.isPi, hevDom,
              fun _ _ _ => .propGuardSkip⟩
          | true =>
            simp only [↓reduceIte] at hs13
            obtain ⟨⟨r2, self3⟩, hisp, hs13⟩ := bind_eq_ok hs13
            obtain ⟨G3, hp3, hispOut⟩ := hc.is_prop_type hp2.inv hτR
              (hp12.sameD ▸ hscτ en.d.val (hscP en.d.val (htcBel en.d.val haBel hABel)))
              (huτ Δ hoA) hisp
            have hp13 := hp12.trans hp3
            cases r2 with
            | Err e5 =>
              cases Result.ok_injective hs13
              cases Result.ok_injective hs12
              cases Result.ok_injective hcall
              exact ⟨fun r en' heq => by cases heq; exact ⟨G3, hp13, e5, rfl, hispOut⟩,
                     fun _ _ heq => nomatch heq⟩
            | Ok isP =>
              cases isP with
              | true =>
                cases Result.ok_injective hs13
                cases Result.ok_injective hs12
                cases Result.ok_injective hcall
                refine ⟨fun _ _ heq => (nomatch heq), fun valOut enOut heq => ?_⟩
                cases heq
                have hg13 : LocalTable.Grows G1.locals G3.locals :=
                  (hp2.ghost.trans hp3.ghost hp2.ext).locals
                refine ⟨G3, τ, T0, T0, P, hp13, hτR.mono hp3.ext,
                  fun k hk => hscτ k (hscP k (htcBel k hk.1 hk.2)),
                  by rw [hp3.ghost.valOrigin hτR]; exact huτ,
                  htyEv0_o.mono_locals hg13,
                  fun _ _ _ => hstartEq ▸ .projFieldsDone,
                  Evidence.mono_locals hg13 hwh0_o, hpiR_o.isPi,
                  Evidence.mono_locals hp3.ghost.locals hevDom,
                  fun Δ' hcur hΔ' => .propGuardCheck (hispOut Δ' hcur (huτ Δ' hΔ'))⟩
              | false =>
                obtain ⟨⟨f1, self4⟩, hperr, hs13⟩ := bind_eq_ok hs13
                obtain ⟨hpE, hfail⟩ := projection_error_spec hp13.inv hperr
                have hf1 := hfail a (hsR.mono hp13.ext) (hp13.sameD ▸ haBel)
                  (by rw [hp13.ghost.valOrigin hsR]; exact hsUs Δ hoA)
                cases Result.ok_injective hs13
                cases Result.ok_injective hs13
                cases Result.ok_injective hs12
                cases Result.ok_injective hcall
                exact ⟨fun r en' heq => by cases heq; exact ⟨G3, hp13.trans hpE, f1, rfl, hf1⟩,
                       fun _ _ heq => (nomatch heq)⟩

/-- Batch D step theorem for `nbe.Engine.projection_type_loop0` on `Proof.Core`. -/
theorem projection_type_loop0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjTypeLoop0Spec W (Proof.Core.projection_type_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.projection_type_loop0.eq_body]
  intro G Δ iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
    i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
    s1 s2 dm6 e c s3 s4 dm7 e1 c1 s5 s6 dm8 e2 c2 s7 s8 dm9 e3 c3
    a A sargs vs tc o out hinv hsR hsp hbvs hspNd hle hend htyR haBel hABel hsargsBel htcBel
    hoA hsUs hargUs htyUs htyA hcall
  core_opaque dsimp only [Proof.Core.projection_type_loop0.body] at hcall
  have hsV : ValAt G Δ (EngineRd en) en.d s := ⟨a, hsR, haBel, hsUs Δ hoA⟩
  obtain ⟨⟨o1, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_usize_spec hnext
  obtain ⟨nd, hnd, hstart, hparamsLen⟩ := hspNd
  have ⟨nd', hnd', hvsLen, hargsAt⟩ := hbvs
  have hndEq : nd' = nd := Option.some.inj (hnd'.symm.trans hnd)
  subst nd'
  have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs sargs := spine_forall2_pt hsp hbvs
  have hsargsLen : sargs.length = params.val := by
    rw [← hforAll.length_eq, hvsLen, hparamsLen]
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst hoptSome
    obtain ⟨i5, hi5, hcall⟩ := bind_eq_ok hcall
    obtain ⟨ap, hap, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    have hposVs : iter.start.val < vs.length := by rw [hvsLen, ← hparamsLen, ← hend]; exact hlt
    have hi5Val : i5.val = start.val + iter.start.val := by
      rw [← Result.ok_injective hi5]
      apply usize_wrapping_add_val
      have hentry := (List.getElem?_eq_some_iff.mp (hargsAt iter.start.val hposVs)).1
      change nd.start.val + iter.start.val < en.s.spine_args.val.length at hentry
      rw [hstart]
      exact (Nat.le_of_lt hentry).trans en.s.spine_args.slice.property
    have hposArgs : iter.start.val < sargs.length := by rw [hsargsLen, ← hend]; exact hlt
    have hapEq : ap = vs[iter.start.val]'hposVs := by
      have hget := vec_index_usize_eq hap
      rw [hi5Val, hstart, hargsAt iter.start.val hposVs] at hget
      exact Option.some.inj hget.symm
    have hapR : ReadsVal (EngineRd en) ap (sargs[iter.start.val]'hposArgs) := by
      rw [hapEq]
      exact List.Forall₂.getElem hforAll iter.start.val hposVs hposArgs
    have hapMem : ap ∈ vs := hapEq ▸ List.getElem_mem hposVs
    have hapBel : ScopedBy A.Below (sargs[iter.start.val]'hposArgs) :=
      hsargsBel _ (List.getElem_mem hposArgs)
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val haBel hABel) htyA htypi
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        obtain ⟨⟨r1, self2⟩, hpia, hcall⟩ := bind_eq_ok hcall
        have hapUs1 : UsableBy o (G1.handles.val ap) := by
          rw [hp1.ghost.valOrigin hapR]; exact hargUs ap hapMem
        obtain ⟨G2, hp2, hpiaOut⟩ := hc.pi_apply hp1.inv hpiR_o (hapR.mono hp1.ext)
          (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel))
          (hp1.sameD ▸ hapBel en.d.val hABel) hoA (hapUs1 Δ hoA) hpia
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e4 =>
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp12, e4, rfl, hpiaOut⟩,
                 fun _ _ heq => nomatch heq⟩
        | Ok tyNext =>
          obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
          have hjoinRef : (o.join (G1.handles.val ap)).Refines o := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines hΔ' (hapUs1 Δ' hΔ')).1
          have hsUs2 : UsableBy o (G2.handles.val s) := by
            rw [hp12.ghost.valOrigin hsR]; exact hsUs
          have hargUs2 : ∀ u ∈ vs, UsableBy o (G2.handles.val u) := by
            intro u hu
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
            have hkA : k < sargs.length := hforAll.length_eq ▸ hk
            rw [hp12.ghost.valOrigin (List.Forall₂.getElem hforAll k hk hkA)]
            exact hargUs _ hu
          have htcNextBelFull : ∀ k, a.Below k → A.Below k → tcNext.Below k := fun k haK hAK =>
            htcNextBel k (hscP k (htcBel k haK hAK)) (hapBel k hAK)
          have hrec := hc.projection_type_loop0 hp2.inv (hsR.mono hp12.ext)
            (hsp.mono hp12.ext) (spineHandles_mono_pt hp12.ext hbvs)
            ⟨nd, hp12.ext.spines _ _ hnd, hstart, hparamsLen⟩
            (hiter1Start ▸ (hend ▸ Nat.succ_le_of_lt hlt)) (hiter1End.trans hend)
            htcNextR (hp12.sameD ▸ haBel) (hp12.sameD ▸ hABel) hsargsBel htcNextBelFull
            hoA hsUs2 hargUs2 (htyNextUs.trans hjoinRef) htyNextA hcall
          refine ⟨fun r en' heq => ?_, fun valOut enOut heq => ?_⟩
          · obtain ⟨G3, hp3, err, herr⟩ := hrec.1 r en' heq
            exact ⟨G3, hp12.trans hp3, err, herr⟩
          · obtain ⟨G3, τ, T', T1, T2, P2, hp3, hvalR, hscτ, huτ, htyEv', himEv, hpfEv, hwh2, hpi2, hdom2, hpg2⟩ :=
              hrec.2 valOut enOut heq
            have hp13 := hp12.trans hp3
            have htyEv'_join : TyEvalEv W G3.locals (o.join (G1.handles.val ap)) tcNext T' :=
              htyEv'.mono_origin (fun Δ' hΔ' => LocalOrigin.join_allows_left hΔ')
            have hinstEv : Evidence W G3.locals o (.inst P (sargs[iter.start.val]'hposArgs) T') :=
              fun Δ' hcur hΔ' =>
                hinstBridge G3.locals T' hp3.ghost.locals htyEv'_join Δ' hcur (hjoinRef Δ' hΔ')
            have hg13 : LocalTable.Grows G1.locals G3.locals :=
              (hp2.ghost.trans hp3.ghost hp2.ext).locals
            have htyEv0_3 : TyEvalEv W G3.locals o tc T0 := htyEv0_o.mono_locals hg13
            have hwh0_3 : Evidence W G3.locals o (.whnf T0 P) := Evidence.mono_locals hg13 hwh0_o
            have hdropEq : sargs.drop iter.start.val =
                (sargs[iter.start.val]'hposArgs) :: sargs.drop iter1.start.val := by
              rw [hiter1Start]; exact List.drop_eq_getElem_cons hposArgs
            refine ⟨G3, τ, T0, T1, T2, P2, hp13, hvalR, hscτ, huτ, htyEv0_3, ?_, hpfEv, hwh2, hpi2, hdom2, hpg2⟩
            rw [hdropEq]
            intro Δ' hcur hΔ'
            exact .instManyCons (hwh0_3 Δ' hcur hΔ') hpiR_o.isPi (hinstEv Δ' hcur hΔ') (himEv Δ' hcur hΔ')
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst hnone
    obtain ⟨s9, hinner, hcall⟩ := bind_eq_ok hcall
    have hs9Eq : s9 = out := by
      cases s9 with
      | inl _ => exact Result.ok_injective hcall
      | inr _ => exact Result.ok_injective hcall
    subst hs9Eq
    have hrec := hc.projection_type_loop0_0 hinv hsR (Nat.zero_le _) rfl htyR
      haBel hABel htcBel hoA hsUs htyUs htyA hinner
    have hdropNil : sargs.drop iter.start.val = [] :=
      List.drop_eq_nil_of_le (by rw [hsargsLen, ← hend]; exact hge)
    refine ⟨hrec.1, fun valOut enOut heq => ?_⟩
    obtain ⟨G1, τ, T0, T2, P2, hp1, hvalR, hscτ, huτ, htyEv0, hpfEv, hwh2, hpi2, hdom2, hpg2⟩ :=
      hrec.2 valOut enOut heq
    refine ⟨G1, τ, T0, T0, T2, P2, hp1, hvalR, hscτ, huτ, htyEv0, ?_, ?_, hwh2, hpi2, hdom2, hpg2⟩
    · rw [hdropNil]; exact fun _ _ _ => .instManyNil
    · simpa [UScalar.ofNatCore_val_eq] using hpfEv

/-- Batch D step theorem for `nbe.Engine.projection_type` on `Proof.Core`. -/
theorem projection_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjTypeSpec W (Proof.Core.projection_type (Proof.Core.body fs)) := by
  rw [Proof.Core.projection_type.eq_body]
  intro G Δ en en' s st n i check1 a A r hinv hsR hstR haBel hABel hsA hstA hcall
  core_opaque dsimp only [Proof.Core.projection_type.body] at hcall
  have hsV : ValAt G Δ (EngineRd en) en.d s := ⟨a, hsR, haBel, hsA⟩
  obtain ⟨⟨r0, self1⟩, hwh, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hwhOut⟩ := hc.whnf hinv hstR hABel hstA hwh
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, hwhOut⟩
  | Ok stVal =>
    obtain ⟨B, hBR, hscB, huB, hevWh⟩ := hwhOut
    obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
    obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | Neutral hd sp =>
      cases hd with
      | Const sn ls cls =>
        cases hBR with
        | neutral hsv' hh hsp =>
          rw [hsv] at hsv'; cases hsv'
          cases hh with
          | const hl =>
            rename_i sargs us
            have hneCheck : sn != n ↔ sn ≠ n := by simp
            by_cases hsn : sn = n
            · subst hsn
              have hneF : (sn != sn) = false := by simp
              simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hcall
              obtain ⟨⟨r1, self2⟩, hdecl, hcall⟩ := bind_eq_ok hcall
              cases r1 with
              | Err e1 =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                exact ⟨G1, hp1.trans (Inv.of_decl hp1.inv hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
              | Ok val1 =>
                obtain ⟨hself2, di, hwd, _, _, hdiKind, hdiUn, hdiPa⟩ := hp1.inv.of_decl_ok hdecl
                subst self2
                obtain ⟨s1Guard, hs1Guard, hcall⟩ := bind_eq_ok hcall
                have hs1GuardSpec :
                    (s1Guard = .inl (self1, val1) ∧
                      (check1 = true → self1.unsafe_ = false → val1.unsafe_ = false ∧ val1.partial = false)) ∨
                    (∃ err self', s1Guard = .inr (.Err err, self') ∧ EnginePost W G1 Δ self1 self' G1 ∧
                      FailureIn W G1 Δ self' err) := by
                  cases check1 with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs1Guard
                    exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun hc => by cases hc⟩
                  | true =>
                    simp only [↓reduceIte] at hs1Guard
                    obtain ⟨s2Guard, hs2Guard, hs1Guard⟩ := bind_eq_ok hs1Guard
                    have hs2Spec :
                        (s2Guard = .inl self1 ∧ (self1.unsafe_ = false → val1.unsafe_ = false)) ∨
                        ∃ err self', s2Guard = .inr (.Err err, self') ∧ EnginePost W G1 Δ self1 self' G1 ∧
                          FailureIn W G1 Δ self' err := by
                      cases hUn : val1.unsafe_ with
                      | false =>
                        rw [hUn] at hs2Guard; simp only [Bool.false_eq_true, ↓reduceIte] at hs2Guard
                        exact .inl ⟨(Result.ok_injective hs2Guard).symm, fun _ => rfl⟩
                      | true =>
                        rw [hUn] at hs2Guard; simp only [↓reduceIte] at hs2Guard
                        cases hSelfUn : self1.unsafe_ with
                        | true =>
                          rw [hSelfUn] at hs2Guard; simp only [↓reduceIte] at hs2Guard
                          exact .inl ⟨(Result.ok_injective hs2Guard).symm, fun hf => by cases hf⟩
                        | false =>
                          rw [hSelfUn] at hs2Guard; simp only [Bool.false_eq_true, ↓reduceIte] at hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨_, _, hs2Guard⟩ := bind_eq_ok hs2Guard
                          obtain ⟨⟨f, self'⟩, hfl, hs2Guard⟩ := bind_eq_ok hs2Guard
                          exact .inr ⟨f, self', (Result.ok_injective hs2Guard).symm, EnginePost.of_fail hp1.inv hfl,
                            FailureIn.of_plain (fail_from_string_plain hfl)⟩
                    rcases hs2Spec with ⟨hs2Inl, hValUn⟩ | ⟨err, self', hs2Inr, hpG, hfG⟩
                    · rw [hs2Inl] at hs1Guard; dsimp only at hs1Guard
                      cases hPa : val1.partial with
                      | false =>
                        rw [hPa] at hs1Guard; simp only [Bool.false_eq_true, ↓reduceIte] at hs1Guard
                        exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun _ hsu => ⟨hValUn hsu, rfl⟩⟩
                      | true =>
                        rw [hPa] at hs1Guard; simp only [↓reduceIte] at hs1Guard
                        cases hSelfUn : self1.unsafe_ with
                        | true =>
                          rw [hSelfUn] at hs1Guard; simp only [↓reduceIte] at hs1Guard
                          exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun _ hf => by cases hf⟩
                        | false =>
                          rw [hSelfUn] at hs1Guard; simp only [Bool.false_eq_true, ↓reduceIte] at hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨_, _, hs1Guard⟩ := bind_eq_ok hs1Guard
                          obtain ⟨⟨f, self'⟩, hfl, hs1Guard⟩ := bind_eq_ok hs1Guard
                          exact .inr ⟨f, self', (Result.ok_injective hs1Guard).symm, EnginePost.of_fail hp1.inv hfl,
                            FailureIn.of_plain (fail_from_string_plain hfl)⟩
                    · rw [hs2Inr] at hs1Guard; dsimp only at hs1Guard
                      exact .inr ⟨err, self', (Result.ok_injective hs1Guard).symm, hpG, hfG⟩
                rcases hs1GuardSpec with ⟨rfl, hValSafe⟩ | ⟨err, self', rfl, hpG, hfG⟩
                swap
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                  exact ⟨G1, hp1.trans hpG, hfG⟩
                simp only [Aeneas.Std.uncurry_apply_pair] at hcall
                cases hkind : val1.kind with
                | Inductive params indices ctors rec refl nst all result idx =>
                  rw [hkind] at hcall
                  by_cases hind0 : indices = 0#usize
                  · subst hind0
                    have hindNe : (0#usize != 0#usize) = false := by simp
                    simp only [hindNe, Bool.false_eq_true, ↓reduceIte] at hcall
                    by_cases hct1 : alloc.vec.Vec.len ctors = 1#usize
                    · have hctNe : (alloc.vec.Vec.len ctors != 1#usize) = false := by simp [hct1]
                      simp only [hctNe, Bool.false_eq_true, ↓reduceIte] at hcall
                      obtain ⟨vs, hbvs⟩ : ∃ vs, SpineHandles (EngineRd self1) sp vs := by
                        cases hsp with
                        | spine hnd hvs _ hall _ => exact ⟨_, _, hnd, hvs, hall⟩
                      simp only [hvw, bind_ok] at hcall
                      obtain ⟨i4, hsplen, hcall⟩ := bind_eq_ok hcall
                      simp only [lift, bind_ok] at hcall
                      have hi4Val : i4.val = vs.length := view_spine_len_spec hvw hbvs hsplen
                      have hforAll := spine_forall2_pt hsp hbvs
                      have hsargsLen : sargs.length = i4.val := by rw [← hforAll.length_eq, hi4Val]
                      by_cases hspEq : UScalar.cast .Usize i4 = params
                      · have hspNe : (UScalar.cast .Usize i4 != params) = false := by simp [hspEq]
                        simp only [hspNe, Bool.false_eq_true, ↓reduceIte] at hcall
                        have hlenEq : sargs.length = params.val := by
                          rw [hsargsLen, ← cast_u32_usize_val i4, hspEq]
                        obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
                        obtain ⟨hjoinA, hsUsJoin, hstUsJoin⟩ := LocalOrigin.join_allows_refines hsA hstA
                        have huBJoin : UsableBy ((G.handles.val s).join (G.handles.val st)) (G1.handles.val stVal) :=
                          huB.trans hstUsJoin
                        have hs1Spec :
                            (∃ G2 self2 prop, s1 = .inl (self2, prop) ∧
                              EnginePost W G1 Δ self1 self2 G2 ∧
                              Evidence W G2.locals ((G.handles.val s).join (G.handles.val st))
                                (.projProp (if check1 then .full else .io) (.neutral (.const sn us cls) sargs) prop)) ∨
                            (∃ G2 rErr self2, s1 = .inr (rErr, self2) ∧
                              EnginePost W G1 Δ self1 self2 G2 ∧ ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err) := by
                          cases check1 with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
                            cases Result.ok_injective hs1
                            exact .inl ⟨G1, self1, false, rfl, EnginePost.refl hp1.inv, fun _ _ _ => .projPropIO⟩
                          | true =>
                            simp only [↓reduceIte] at hs1 ⊢
                            obtain ⟨b2, hb2, hs1⟩ := bind_eq_ok hs1
                            obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
                            have hpos := Inv.of_terms_level_eq_zero hp1.inv hwd (hdiKind.trans hkind) hb2
                            cases b2 with
                            | true =>
                              simp only [↓reduceIte] at hs2
                              cases Result.ok_injective hs2
                              cases Result.ok_injective hs1
                              exact .inl ⟨G1, self1, true, rfl, EnginePost.refl hp1.inv,
                                fun _ _ _ => .projPropDeclared hpos⟩
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                              obtain ⟨⟨r2, self2⟩, hisp, hs2⟩ := bind_eq_ok hs2
                              obtain ⟨G2, hp2, hispOut⟩ := hc.is_prop_type hp1.inv (.neutral hsv (.const hl) hsp)
                                (hp1.sameD ▸ hscB en.d.val hABel) (huBJoin Δ hjoinA) hisp
                              cases r2 with
                              | Err e2 =>
                                cases Result.ok_injective hs2
                                cases Result.ok_injective hs1
                                exact .inr ⟨G2, .Err e2, self2, rfl, hp2, e2, rfl, hispOut⟩
                              | Ok val2 =>
                                cases Result.ok_injective hs2
                                cases Result.ok_injective hs1
                                exact .inl ⟨G2, self2, val2, rfl, hp2, fun Δ' hcur hΔ' =>
                                  .projPropCheck hpos (hispOut Δ' hcur (huBJoin Δ' hΔ'))⟩
                        rcases hs1Spec with ⟨G2, self2, prop, rfl, hp2, hppEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf_hp2⟩
                        · have hp12 := hp1.trans hp2
                          obtain ⟨ctor, hctorIdx, hcall⟩ := bind_eq_ok hcall
                          obtain ⟨⟨r2, self3⟩, hct, hcall⟩ := bind_eq_ok hcall
                          have hctLen1 : ctors.val.length = 1 := by
                            unfold alloc.vec.Vec.len at hct1
                            have := congrArg UScalar.val hct1
                            simpa using this
                          have hctorsList : ctors.val = [ctor] := by
                            have hg := vec_index_usize_eq hctorIdx
                            cases hcl : ctors.val with
                            | nil => simp [hcl] at hctLen1
                            | cons c0 cs =>
                              cases cs with
                              | nil =>
                                simp only [hcl, UScalar.ofNatCore_val_eq, List.getElem?_cons_zero, Option.some.injEq] at hg
                                subst hg; rfl
                              | cons _ _ => simp [hcl] at hctLen1
                          obtain ⟨G3, hp3, hctOut⟩ := hc.const_type hp2.inv (hp2.ext.lvls hl) hct
                          have hp13 := hp12.trans hp3
                          cases r2 with
                          | Err e2 =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                            exact ⟨G3, hp13, hctOut⟩
                          | Ok val2 =>
                            obtain ⟨T0, hT0R, hclT0, hGval2, hevCT⟩ := hctOut
                            obtain ⟨nd, hnd, hcall⟩ := bind_eq_ok hcall
                            obtain ⟨s3, hloop, hcall⟩ := bind_eq_ok hcall
                            have hndGet : self3.s.spines.val[sp.val]? = some nd := by
                              have hg := vec_index_usize_eq hnd
                              rw [cast_u32_usize_val] at hg; exact hg
                            have hndLenEq : params.val = nd.len.val := by
                              obtain ⟨nd0, hnd0, hvsLen0, _⟩ := hbvs
                              have hnd03 := (hp2.ext.trans hp3.ext).spines _ _ hnd0
                              have hEq : nd0 = nd := Option.some.inj (hnd03.symm.trans hndGet)
                              subst hEq
                              rw [← hlenEq, ← hforAll.length_eq, hvsLen0]
                            have hsUs3 : UsableBy ((G.handles.val s).join (G.handles.val st)) (G3.handles.val s) := by
                              rw [hp13.ghost.valOrigin hsR]; exact hsUsJoin
                            have hargUs3 : ∀ u ∈ vs, UsableBy ((G.handles.val s).join (G.handles.val st)) (G3.handles.val u) := by
                              intro u hu
                              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
                              have hkA : k < sargs.length := hforAll.length_eq ▸ hk
                              have hru := List.Forall₂.getElem hforAll k hk hkA
                              rw [(hp2.ghost.trans hp3.ghost hp2.ext).valOrigin hru]
                              exact ((hp1.inv.neuOrigin stVal (.Const sn ls cls) sp vs hsv hbvs).2.1 _ hu).trans huBJoin
                            have hsargsBel : ∀ x ∈ sargs, ScopedBy A.Below x := fun x hx k hAK => by
                              cases hscB k hAK with | neutral _ h2 => exact h2 x hx
                            have hrec := hc.projection_type_loop0 hp3.inv (hsR.mono hp13.ext)
                              (hsp.mono (hp2.ext.trans hp3.ext))
                              (spineHandles_mono_pt (hp2.ext.trans hp3.ext) hbvs)
                              ⟨nd, hndGet, cast_u32_usize_val nd.start, hndLenEq⟩
                              (Nat.zero_le _) rfl (.val hT0R)
                              (hp13.sameD ▸ haBel) (hp13.sameD ▸ hABel) hsargsBel
                              (fun k _ _ => hclT0 k) hjoinA hsUs3 hargUs3
                              (by rw [tyOrigin, hGval2]; exact LocalOrigin.Refines.independent _)
                              (by rw [tyAllows, hGval2]; trivial) hloop
                            cases s3 with
                            | inl p1 =>
                              cases Result.ok_injective hcall
                              obtain ⟨G4, hp4, err, rfl, hf4⟩ := hrec.1 r en' rfl
                              exact ⟨G4, hp13.trans hp4, hf4⟩
                            | inr p1 =>
                              rcases p1 with ⟨v3, e1⟩
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                              obtain ⟨G4, τ, T0', T1, T2, P2, hp4, hv3R, hscτ, huτ, htyEv0,
                                himEv, hpfEv, hwh2, hpi2, hdom2, hpg2⟩ := hrec.2 v3 e1 rfl
                              change T0' = T0 at htyEv0
                              subst T0'
                              have hp14 := hp13.trans hp4
                              have hg14 : LocalTable.Grows G1.locals G4.locals :=
                                ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).locals
                              have hg24 : LocalTable.Grows G2.locals G4.locals :=
                                (hp3.ghost.trans hp4.ghost hp3.ext).locals
                              have hwh4 := Evidence.mono_locals hg14 hevWh
                              have hpp4 := Evidence.mono_locals hg24 hppEv
                              have hct4 := Evidence.mono_locals hp4.ghost.locals hevCT
                              have htakeEq : sargs.take params.val = sargs.drop 0 := by
                                rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hlenEq)]
                              refine ⟨G4, hp14, τ, hv3R, hscτ, huτ, ?_⟩
                              cases check1 with
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte] at hpp4 ⊢
                                intro Δ' hcur hΔ'
                                exact .projType (hwh4 Δ' hcur (hstUsJoin Δ' hΔ')) hwd
                                  (fun hg => by cases hg) (hdiKind.trans hkind)
                                  hctorsList ⟨rfl, hlenEq⟩ (hpp4 Δ' hcur hΔ') (hct4 Δ' hcur trivial)
                                  (by rw [htakeEq]; simpa [UScalar.ofNatCore_val_eq] using himEv Δ' hcur hΔ')
                                  (hpfEv Δ' hcur hΔ') (hwh2 Δ' hcur hΔ') hpi2 (hdom2 Δ' hcur hΔ')
                                  (hpg2 Δ' hcur hΔ')
                              | true =>
                                simp only [↓reduceIte] at hpp4 ⊢
                                refine ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp14.inv.frame.scopeEntry,
                                  fun Δ' hcur _ _ hu' _ hΔ' => ?_⟩
                                have hdiSafe : Δ'.unsafe_ = false → di.Safe := fun huF => by
                                  have hsu : self1.unsafe_ = false := by
                                    rw [hp1.inv.frame.unsafe_]; exact hu'.symm.trans huF
                                  obtain ⟨hu1, hp1_⟩ := hValSafe rfl hsu
                                  exact ⟨hdiUn.trans hu1, hdiPa.trans hp1_⟩
                                exact .projType (hwh4 Δ' hcur (hstUsJoin Δ' hΔ')) hwd
                                  (fun _ => hdiSafe) (hdiKind.trans hkind)
                                  hctorsList ⟨rfl, hlenEq⟩ (hpp4 Δ' hcur hΔ') (hct4 Δ' hcur trivial)
                                  (by rw [htakeEq]; simpa [UScalar.ofNatCore_val_eq] using himEv Δ' hcur hΔ')
                                  (hpfEv Δ' hcur hΔ') (hwh2 Δ' hcur hΔ') hpi2 (hdom2 Δ' hcur hΔ')
                                  (hpg2 Δ' hcur hΔ')
                        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                          exact ⟨G2, hp1.trans hp2, hf_hp2⟩
                      · have hspNe : (UScalar.cast .Usize i4 != params) = true := by simp [hspEq]
                        simp only [hspNe, ↓reduceIte] at hcall
                        obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                        exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
                          (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
                    · have hctNe : (alloc.vec.Vec.len ctors != 1#usize) = true := by simp [hct1]
                      simp only [hctNe, ↓reduceIte] at hcall
                      obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                      obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                      exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
                        (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
                  · have hindNe : (indices != 0#usize) = true := by simp [hind0]
                    simp only [hindNe, ↓reduceIte] at hcall
                    obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                    obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                    exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
                      (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
                | _ =>
                  rw [hkind] at hcall
                  obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
                  obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
                  exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
                    (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
            · have hneT : (sn != n) = true := by simp [hsn]
              simp only [hneT, ↓reduceIte] at hcall
              obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
              obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
              exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
                (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
        | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
          rw [hsv] at hsv'; cases hsv'
      | _ =>
        obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
          (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩
    | _ =>
      obtain ⟨⟨f0, self2⟩, hperr, hcall'⟩ := bind_eq_ok hcall
      obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G1, hp1.trans hpE, hfail a (hsR.mono hp1.ext) (hp1.sameD ▸ haBel)
        (by rw [hp1.ghost.valOrigin hsR]; exact hsA)⟩

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private noncomputable abbrev projectionFieldLoopMember :=
  Twin.Body.Kernel.nbe.Engine.projection_type_loop0_loop0.member

private def ProjectionResultPost (W : World) (G : Ghost) (Δ : Ctx) (out : nbe.Engine)
    (success : Ghost → nbe.V → Prop) (r : core.result.Result nbe.V nbe.Fail) : Prop :=
  match r with
  | .Err f => FailureIn W G Δ out f
  | .Ok v => success G v

private theorem projection_refused {W : World} {G G' : Ghost} {Δ : Ctx} {en mid out : nbe.Engine}
    {s : nbe.V} {n i : U32} {msg : Str} {r : core.result.Result nbe.V nbe.Fail}
    {success : Ghost → nbe.V → Prop}
    (post : EnginePost W G Δ en mid G') (subject : ValAt G Δ (EngineRd en) en.d s)
    (run : (Aeneas.Std.bind (mid.projection_error s n i msg) fun p =>
      let (f, e) := p
      Result.ok (.Err f, e)) = Result.ok (r, out)) :
    ∃ G', EnginePost W G Δ en out G' ∧ ProjectionResultPost W G' Δ out success r := by
  obtain ⟨⟨f, stopped⟩, refusal, finish⟩ := bind_eq_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  obtain ⟨a, read, bound, allows⟩ := ValAt.post post subject
  obtain ⟨step, failure⟩ := projection_error_spec post.inv refusal
  exact ⟨G', post.trans step, failure a read bound allows⟩

private abbrev ProjectionIn := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev ProjectionOut := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private abbrev ProjectionCursor := Cursor pureSignature
private abbrev ProjectionCalls := ∀ i, ProjectionIn i → Core pureSignature (ProjectionOut i)
private abbrev ProjectionFailure := core.result.Result nbe.V nbe.Fail × nbe.Engine
private abbrev ProjectionRange := core.ops.range.Range U32

private noncomputable def projectionDomainGuard (en : nbe.Engine) (pi : nbe.Pi) (prop : Bool)
    (s : nbe.V) (n i : U32) (iter : ProjectionRange) :
    MBody pureSignature _ ProjectionIn ProjectionOut ((nbe.Engine × ProjectionRange) ⊕ ProjectionFailure) :=
  if _ : prop = true then
    (MBody.call Twin.Body.Kernel.nbe.Engine.pi_domain.index (en, pi)).bind fun domain =>
      core.result.Result.casesOn domain.1
        (fun v =>
          (MBody.call Twin.Body.Kernel.nbe.Engine.is_prop_type.index (domain.2, v)).bind fun checked =>
            MBody.lift (let (r, e) := checked
              match r with
              | .Ok allowed =>
                if allowed = true then Result.ok (.inl (e, iter))
                else Aeneas.Std.bind (e.projection_error s n i (toStr "projection depends on data in Prop")) fun p =>
                  let (f, e') := p
                  Result.ok (.inr (.Err f, e'))
              | .Err f => Result.ok (.inr (.Err f, e))))
        (fun f => MBody.lift (Result.ok (.inr (.Err f, domain.2))))
  else MBody.lift (Result.ok (.inl (en, iter)))

private theorem projectionDomainGuard_postP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ProjectionCalls} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {pi : nbe.Pi} {s : nbe.V}
    {prop : Bool} {n i : U32} {iter : ProjectionRange} {P : CVal} {o : LocalOrigin}
    {q rest : ProjectionCursor} {result : (nbe.Engine × ProjectionRange) ⊕ ProjectionFailure}
    {body : MBody pureSignature _ ProjectionIn ProjectionOut ((nbe.Engine × ProjectionRange) ⊕ ProjectionFailure)}
    (pre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hDomain : ∀ q, AllReplies (LegalReply cl own) q →
      PiDomainSpec W (fun en pi => atCursor (cc Twin.Body.Kernel.nbe.Engine.pi_domain.index) q (en, pi)))
    (hIsProp : ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeSpec W (fun en v => atCursor (cc Twin.Body.Kernel.nbe.Engine.is_prop_type.index) q (en, v)))
    (legal : AllReplies (LegalReply cl own) q) (inv : Inv W G Δ en)
    (piRep : PiRep W G (EngineRd en) pi P o) (piBound : P.Below en.d.val) (allowed : o.Allows Δ)
    (subject : ValAt G Δ (EngineRd en) en.d s)
    (run : body.evalWith cc body.entry q = .ok (result, rest))
    (bodyEq : body = projectionDomainGuard en pi prop s n i iter) :
    (∃ G' out, result = .inl (out, iter) ∧ EnginePost W G Δ en out G' ∧
      (prop = true → ∃ D, Evidence W G'.locals o (.dom P D) ∧
        Evidence W G'.locals o (.propGuard prop D))) ∨
    (∃ G' rErr out, result = .inr (rErr, out) ∧ EnginePost W G Δ en out G' ∧
      ∃ err, rErr = .Err err ∧ FailureIn W G' Δ out err) := by
  rw [bodyEq] at run
  unfold projectionDomainGuard at run
  cases prop with
  | false =>
    replace run := (evalWith_dite_neg Bool.false_ne_true).symm.trans run
    obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective eq
    exact .inl ⟨G, en, rfl, EnginePost.refl inv, fun h => nomatch h⟩
  | true =>
    replace run := (evalWith_dite_pos (rfl : true = true)).symm.trans run
    obtain ⟨⟨r, e₁⟩, mid, dom, run⟩ := bind_call_ok run
    obtain ⟨G₁, first, domPost⟩ := hDomain q legal inv piRep piBound allowed (atCursor_of dom)
    cases r with
    | Err f =>
      obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective eq
      exact .inr ⟨G₁, .Err f, e₁, rfl, first, f, rfl, domPost⟩
    | Ok val =>
      obtain ⟨head, cut⟩ := pre _ _ _ _ _ dom
      have legal := allReplies_suffix (cut ▸ legal)
      obtain ⟨D, read, bound, use, ev⟩ := domPost
      obtain ⟨⟨r, e₂⟩, finish, propRun, run⟩ := bind_call_ok run
      obtain ⟨G₂, second, propPost⟩ :=
        hIsProp mid legal first.inv read (first.sameD ▸ bound _ piBound) (use Δ allowed) (atCursor_of propRun)
      have post := first.trans second
      obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
      cases r with
      | Err f =>
        cases Result.ok_injective eq
        exact .inr ⟨G₂, .Err f, e₂, rfl, post, f, rfl, propPost⟩
      | Ok check =>
        cases check with
        | true =>
          cases Result.ok_injective eq
          exact .inl ⟨G₂, e₂, rfl, post, fun _ => ⟨D, Evidence.mono_locals second.ghost.locals ev,
            fun context current allow => .propGuardCheck (propPost context current (use context allow))⟩⟩
        | false =>
          obtain ⟨⟨f, out⟩, failureRun, eq⟩ := bind_eq_ok eq
          cases Result.ok_injective eq
          obtain ⟨step, failure⟩ := projection_error_spec post.inv failureRun
          obtain ⟨value, read, bound, allows⟩ := ValAt.post post subject
          exact .inr ⟨G₂, .Err f, out, rfl, post.trans step, f, rfl, failure value read bound allows⟩

private noncomputable def projectionDoneGuard (en : nbe.Engine) (value : nbe.V) (prop : Bool)
    (s : nbe.V) (n i : U32) :
    MBody pureSignature _ ProjectionIn ProjectionOut ((nbe.Engine × nbe.V) ⊕ ProjectionFailure) :=
  if _ : prop = true then
    (MBody.call Twin.Body.Kernel.nbe.Engine.is_prop_type.index (en, value)).bind fun checked =>
      MBody.lift (let (r, out) := checked
        match r with
        | .Ok allowed =>
          if allowed = true then Result.ok (.inl (out, value))
          else Aeneas.Std.bind (out.projection_error s n i (toStr "data projection out of Prop")) fun p =>
            let (f, e) := p
            Result.ok (.inr (.Err f, e))
        | .Err f => Result.ok (.inr (.Err f, out)))
  else MBody.lift (Result.ok (.inl (en, value)))

private theorem projectionDoneGuard_postP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ProjectionCalls} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {value s : nbe.V}
    {prop : Bool} {n i : U32} {τ : CVal} {o : LocalOrigin}
    {q rest : ProjectionCursor} {result : (nbe.Engine × nbe.V) ⊕ ProjectionFailure}
    {body : MBody pureSignature _ ProjectionIn ProjectionOut ((nbe.Engine × nbe.V) ⊕ ProjectionFailure)}
    (hIsProp : ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeSpec W (fun en v => atCursor (cc Twin.Body.Kernel.nbe.Engine.is_prop_type.index) q (en, v)))
    (legal : AllReplies (LegalReply cl own) q) (inv : Inv W G Δ en)
    (read : ReadsVal (EngineRd en) value τ) (bound : τ.Below en.d.val)
    (allowed : o.Allows Δ) (use : UsableBy o (G.handles.val value))
    (subject : ValAt G Δ (EngineRd en) en.d s)
    (run : body.evalWith cc body.entry q = .ok (result, rest))
    (bodyEq : body = projectionDoneGuard en value prop s n i) :
    (∃ G' out, result = .inl (out, value) ∧ EnginePost W G Δ en out G' ∧
      Evidence W G'.locals o (.propGuard prop τ)) ∨
    (∃ G' rErr out, result = .inr (rErr, out) ∧ EnginePost W G Δ en out G' ∧
      ∃ err, rErr = .Err err ∧ FailureIn W G' Δ out err) := by
  rw [bodyEq] at run
  unfold projectionDoneGuard at run
  cases prop with
  | false =>
    replace run := (evalWith_dite_neg Bool.false_ne_true).symm.trans run
    obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective eq
    exact .inl ⟨G, en, rfl, EnginePost.refl inv, fun _ _ _ => .propGuardSkip⟩
  | true =>
    replace run := (evalWith_dite_pos (rfl : true = true)).symm.trans run
    obtain ⟨⟨r, out⟩, mid, propRun, run⟩ := bind_call_ok run
    obtain ⟨G', frame, propPost⟩ := hIsProp q legal inv read bound (use Δ allowed) (atCursor_of propRun)
    obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
    cases r with
    | Err f =>
      cases Result.ok_injective eq
      exact .inr ⟨G', .Err f, out, rfl, frame, f, rfl, propPost⟩
    | Ok check =>
      cases check with
      | true =>
        cases Result.ok_injective eq
        exact .inl ⟨G', out, rfl, frame, fun context current allow =>
          .propGuardCheck (propPost context current (use context allow))⟩
      | false =>
        obtain ⟨⟨f, stopped⟩, failureRun, eq⟩ := bind_eq_ok eq
        cases Result.ok_injective eq
        obtain ⟨step, failure⟩ := projection_error_spec frame.inv failureRun
        obtain ⟨value, read, bound, allows⟩ := ValAt.post frame subject
        exact .inr ⟨G', .Err f, stopped, rfl, frame.trans step, f, rfl, failure value read bound allows⟩

private abbrev ProjectionFieldResult := ProjectionFailure ⊕ (nbe.V × nbe.Engine)

private noncomputable def projectionDoneBody (en : nbe.Engine) (pi : nbe.Pi) (prop : Bool)
    (s : nbe.V) (n i : U32) : MBody pureSignature _ ProjectionIn ProjectionOut ProjectionFieldResult :=
  (MBody.call Twin.Body.Kernel.nbe.Engine.pi_domain.index (en, pi)).bind fun domain =>
    (core.result.Result.casesOn domain.1
      (fun value =>
        (projectionDoneGuard domain.2 value prop s n i).bind fun step =>
          MBody.lift (match step with
            | .inl p => let (e, val) := p; Result.ok (.inr (val, e))
            | .inr p => Result.ok (.inl p)))
      (fun f => MBody.lift (Result.ok (.inl (.Err f, domain.2)))) :
        MBody pureSignature _ ProjectionIn ProjectionOut ProjectionFieldResult).bind fun r =>
        MBody.lift (match r with
          | .inl _ => Result.ok r
          | .inr _ => Result.ok r)

private theorem projectionDone_postP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ProjectionCalls} {G : Ghost} {Δ : Ctx} {self1 : nbe.Engine} {pi : nbe.Pi} {s : nbe.V}
    {prop : Bool} {n i : U32} {start : Nat} {P a A T0 : CVal} {tc : TyCode} {o : LocalOrigin}
    {q rest : ProjectionCursor} {out : ProjectionFieldResult}
    {body : MBody pureSignature _ ProjectionIn ProjectionOut ProjectionFieldResult}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hDomain : ∀ q, AllReplies (LegalReply cl own) q →
      PiDomainSpec W (fun en pi => atCursor (cc Twin.Body.Kernel.nbe.Engine.pi_domain.index) q (en, pi)))
    (hIsProp : ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeSpec W (fun en v => atCursor (cc Twin.Body.Kernel.nbe.Engine.is_prop_type.index) q (en, v)))
    (legal : AllReplies (LegalReply cl own) q) (inv : Inv W G Δ self1)
    (piRep : PiRep W G (EngineRd self1) pi P o) (piBound : P.Below self1.d.val)
    (scopedPi : ∀ k, a.Below k → A.Below k → P.Below k)
    (hoA : o.Allows Δ) (subject : ValAt G Δ (EngineRd self1) self1.d s)
    (hstartEq : start = i.val) (htyEv0_o : TyEvalEv W G.locals o tc T0)
    (hwh0_o : Evidence W G.locals o (.whnf T0 P))
    (run : body.evalWith cc body.entry q = .ok (out, rest))
    (bodyEq : body = projectionDoneBody self1 pi prop s n i) :
    (∀ r outEn, out = .inl (r, outEn) →
      ∃ G', EnginePost W G Δ self1 outEn G' ∧ ∃ err, r = .Err err ∧ FailureIn W G' Δ outEn err) ∧
    (∀ val outEn, out = .inr (val, outEn) →
      ∃ G' τ T0 T2 P, EnginePost W G Δ self1 outEn G' ∧ ReadsVal (EngineRd outEn) val τ ∧
        ScopedBy (fun k => a.Below k ∧ A.Below k) τ ∧ UsableBy o (G'.handles.val val) ∧
        TyEvalEv W G'.locals o tc T0 ∧ Evidence W G'.locals o (.projFields a n prop start i.val T0 T2) ∧
        Evidence W G'.locals o (.whnf T2 P) ∧ IsPi P ∧ Evidence W G'.locals o (.dom P τ) ∧
        Evidence W G'.locals o (.propGuard prop τ)) := by
  rw [bodyEq] at run
  unfold projectionDoneBody at run
  obtain ⟨⟨r1, self2⟩, qDom, hdom, afterDom⟩ := bind_call_ok run
  have legalDom : AllReplies (LegalReply cl own) qDom := by
    obtain ⟨front, cut⟩ := hpre _ _ _ _ _ hdom
    exact allReplies_suffix (cut ▸ legal)
  obtain ⟨s12, _, hs12, hcall⟩ := MBody.evalWith_bind_ok afterDom
  obtain ⟨G2, hp2, hdomOut⟩ := hDomain q legal inv piRep piBound hoA (atCursor_of hdom)

  cases r1 with
  | Err e1 =>
    obtain ⟨hs12, _⟩ := MBody.evalWith_lift_ok hs12
    cases Result.ok_injective hs12
    obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
    cases Result.ok_injective hcall
    exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp2, e1, rfl, hdomOut⟩,
           fun _ _ heq => nomatch heq⟩
  | Ok valT =>
    obtain ⟨τ, hτR, hscτ, huτ, hevDom⟩ := hdomOut
    obtain ⟨s13, _, hs13, hs12⟩ := MBody.evalWith_bind_ok hs12
    have done := projectionDoneGuard_postP (prop := prop) (n := n) (i := i)
      hIsProp legalDom hp2.inv hτR (hp2.sameD ▸ hscτ self1.d.val piBound)
      hoA huτ (ValAt.post hp2 subject) hs13 (by unfold projectionDoneGuard; rfl)
    rcases done with ⟨G3, self3, rfl, hp3, guard⟩ | ⟨G3, refused, self3, rfl, hp3, err, rfl, failure⟩
    · obtain ⟨hs12, -⟩ := MBody.evalWith_lift_ok hs12
      cases Result.ok_injective hs12
      obtain ⟨hcall, -⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall
      refine ⟨fun _ _ heq => (nomatch heq), fun valOut enOut heq => ?_⟩
      cases heq
      have grow := (hp2.ghost.trans hp3.ghost hp2.ext).locals
      exact ⟨G3, τ, T0, T0, P, hp2.trans hp3, hτR.mono hp3.ext,
        fun k hk => hscτ k (scopedPi k hk.1 hk.2),
        by rw [hp3.ghost.valOrigin hτR]; exact huτ,
        htyEv0_o.mono_locals grow, fun _ _ _ => hstartEq ▸ .projFieldsDone,
        Evidence.mono_locals grow hwh0_o, piRep.isPi,
        Evidence.mono_locals hp3.ghost.locals hevDom, guard⟩
    · obtain ⟨hs12, -⟩ := MBody.evalWith_lift_ok hs12
      cases Result.ok_injective hs12
      obtain ⟨hcall, -⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G3, hp2.trans hp3, err, rfl, failure⟩,
        fun _ _ heq => nomatch heq⟩


-- The large argument tuple is projected through the recursive branch.
/-- Replay one round of the dependent projection field loop at a legal reply cursor. -/
theorem projection_type_loop0_loop0_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hTyPi : ∀ q, AllReplies (LegalReply cl own) q →
      TyPiSpec W (fun en ty => atCursor (cc Twin.Body.Kernel.nbe.Engine.ty_pi.index) q (en, ty)))
    (hDomain : ∀ q, AllReplies (LegalReply cl own) q →
      PiDomainSpec W (fun en pi => atCursor (cc Twin.Body.Kernel.nbe.Engine.pi_domain.index) q (en, pi)))
    (hIsProp : ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeSpec W (fun en v => atCursor (cc Twin.Body.Kernel.nbe.Engine.is_prop_type.index) q (en, v)))
    (hProject : ∀ q, AllReplies (LegalReply cl own) q →
      ProjectSpec W (fun en v n i => atCursor (cc Twin.Body.Kernel.nbe.Engine.project.index) q (en, v, n, i)))
    (hPiApply : ∀ q, AllReplies (LegalReply cl own) q →
      PiApplySpec W (fun en pi v => atCursor (cc Twin.Body.Kernel.nbe.Engine.pi_apply.index) q (en, pi, v)))
    (hUsesSrc : ∀ {G Δ en pi q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.nbe.Engine.pi_uses_binder en pi) q = ok out →
        nbe.Engine.pi_uses_binder en pi = ok out)
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Loop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
          i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
          s1 s2 dm1 e c s3 s4 dm2 e1 c1 s5 s6 dm3 e2 c2 s7 s8 dm4 e3 c3 s9 s10 dm5 e4 c4 =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.projection_type_loop0_loop0.index) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b, b1,
          i3, v1, result, i4, b2, b3, opt, params1, indices1, result1, prop, ty, start,
          s1, s2, dm1, e, c, s3, s4, dm2, e1, c1, s5, s6, dm3, e2, c2, s7, s8, dm4, e3, c3, s9, s10, dm5, e4, c4))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Loop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
          i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
          s1 s2 dm1 e c s3 s4 dm2 e1 c1 s5 s6 dm3 e2 c2 s7 s8 dm4 e3 c3 s9 s10 dm5 e4 c4 =>
        atCursor (fun arg => (projectionFieldLoopMember arg).evalWith cc (projectionFieldLoopMember arg).entry) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b, b1,
          i3, v1, result, i4, b2, b3, opt, params1, indices1, result1, prop, ty, start,
          s1, s2, dm1, e, c, s3, s4, dm2, e1, c1, s5, s6, dm3, e2, c2, s7, s8, dm4, e3, c3, s9, s10, dm5, e4, c4)) := by
  intro q hq G Δ iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
    i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
    s1 s2 dm1 e c s3 s4 dm2 e1 c1 s5 s6 dm3 e2 c2 s7 s8 dm4 e3 c3 s9 s10 dm5 e4 c4
    a A tc o out hinv hsR hle hend htyR haBel hABel htcBel hoA hsUs htyUs htyA hcall
  obtain ⟨rest, hcall⟩ := of_atCursor hcall
  dsimp only [projectionFieldLoopMember] at hcall
  rw [Twin.Body.Kernel.nbe.Engine.projection_type_loop0_loop0.member.eq_body] at hcall
  dsimp only at hcall
  have hsV : ValAt G Δ (EngineRd en) en.d s := ⟨a, hsR, haBel, hsUs Δ hoA⟩
  obtain ⟨⟨o1, iter1⟩, hnext, hcall⟩ := bind_lift_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_u32_spec hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst o1
    obtain ⟨⟨r0, self1⟩, qTy, htypi, afterTy⟩ := bind_call_ok hcall
    have legalTy : AllReplies (LegalReply cl own) qTy := by
      obtain ⟨front, cut⟩ := hpre _ _ _ _ _ htypi
      exact allReplies_suffix (cut ▸ hq)
    obtain ⟨G1, hp1, htypiOut⟩ := hTyPi q hq hinv htyR (htcBel en.d.val haBel hABel) htyA (atCursor_of htypi)
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterTy
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterTy
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        obtain ⟨⟨b4, self2⟩, qUses, usesRun, afterUses⟩ := bind_body_ok afterTy
        have hpub := hUsesSrc hp1.inv legalTy (bodyAt_of usesRun)
        have legalUses : AllReplies (LegalReply cl own) qUses := by
          obtain ⟨front, cut⟩ := body_prefix _ _ usesRun
          exact allReplies_suffix (cut ▸ legalTy)
        have ⟨hself2, hpubFalse⟩ := pi_uses_binder_avoids hp1.inv hpiR_o hpub
        subst self2
        obtain ⟨s12, q12, hs12, hcall⟩ := MBody.evalWith_bind_ok afterUses
        have legal12 : AllReplies (LegalReply cl own) q12 := by
          obtain ⟨front, cut⟩ := member_prefix hpre _ _ hs12
          exact allReplies_suffix (cut ▸ legalUses)
        obtain ⟨s13, q13, hs13, hcall⟩ := MBody.evalWith_bind_ok hcall
        have legal13 : AllReplies (LegalReply cl own) q13 := by
          obtain ⟨front, cut⟩ := member_prefix hpre _ _ hs13
          exact allReplies_suffix (cut ▸ legal12)
        have hs12Spec :
            (∃ G2 self2' field fieldVal, s12 = .inl (self2', iter1, field) ∧
              EnginePost W G1 Δ self1 self2' G2 ∧
              ReadsVal (EngineRd self2') field fieldVal ∧
              ScopedBy (fun k => a.Below k ∧ A.Below k) fieldVal ∧
              UsableBy o (G2.handles.val field) ∧
              ((∃ D, (prop = true → Evidence W G2.locals o (.dom P D) ∧
                  Evidence W G2.locals o (.propGuard prop D)) ∧
                Evidence W G2.locals o (.project a n iter.start.val fieldVal)) ∨
               (fieldVal = .unused ∧ PiAvoids W P))) ∨
            (∃ G2 rErr self2', s12 = .inr (rErr, self2') ∧ EnginePost W G1 Δ self1 self2' G2 ∧
              ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2' err) := by
          cases b4 with
          | false =>
            replace hs12 := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans hs12
            obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs12
            cases Result.ok_injective eq
            exact .inl ⟨G1, self1, nbe.UNUSED, .unused, rfl, EnginePost.refl hp1.inv,
              .unused hp1.inv.extra.unused0.1, fun _ _ => .unused,
              by rw [hp1.inv.extra.unused0.2]; exact LocalOrigin.Refines.independent _,
              .inr ⟨rfl, hpubFalse rfl⟩⟩
          | true =>
            replace hs12 := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans hs12
            obtain ⟨s13a, q13a, hs13a, hs12⟩ := MBody.evalWith_bind_ok hs12
            have legal13a : AllReplies (LegalReply cl own) q13a := by
              obtain ⟨front, cut⟩ := member_prefix hpre _ _ hs13a
              exact allReplies_suffix (cut ▸ legalUses)
            obtain ⟨s14a, _, hs14a, hs12⟩ := MBody.evalWith_bind_ok hs12
            obtain ⟨hs12, _⟩ := MBody.evalWith_lift_ok hs12
            have hs13aSpec := projectionDomainGuard_postP (prop := prop) (n := n) (i := i) (iter := iter1)
              hpre hDomain hIsProp legalUses hp1.inv hpiR_o
              (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel)) hoA (ValAt.post hp1 hsV) hs13a
              (by unfold projectionDomainGuard; rfl)
            rcases hs13aSpec with ⟨G2, self2', rfl, hp2, hpropEv⟩ | ⟨G2, rErr, self2', rfl, hp2, err, rfl, hf_hp2⟩
            · obtain ⟨⟨r2, self4⟩, _, hproj, afterProj⟩ := bind_call_ok hs14a
              obtain ⟨hs14a, _⟩ := MBody.evalWith_lift_ok afterProj
              have hsUs2 : UsableBy o (G2.handles.val s) := by
                rw [(hp1.trans hp2).ghost.valOrigin hsR]; exact hsUs
              obtain ⟨G3, hp3, hprojOut⟩ := hProject q13a legal13a hp2.inv (hsR.mono (hp1.ext.trans hp2.ext))
                (hp2.sameD ▸ hp1.sameD ▸ haBel) (hsUs2 Δ hoA) (atCursor_of hproj)
              have hp23 := hp2.trans hp3
              cases r2 with
              | Err e2 =>
                cases Result.ok_injective hs14a
                cases Result.ok_injective hs12
                exact .inr ⟨G3, .Err e2, self4, rfl, hp23, e2, rfl, hprojOut⟩
              | Ok fvH =>
                cases Result.ok_injective hs14a
                cases Result.ok_injective hs12
                obtain ⟨fv, hfvR, hscFv, huFv, hevFv⟩ := hprojOut
                refine .inl ⟨G3, self4, fvH, fv, rfl, hp23, hfvR, fun k hk => hscFv k hk.1,
                  huFv.trans hsUs2, .inl ?_⟩
                cases prop with
                | false =>
                  exact ⟨.unused, fun hc0 => (nomatch hc0),
                    fun Δ' hcur hΔ' => hevFv Δ' hcur (hsUs2 Δ' hΔ')⟩
                | true =>
                  obtain ⟨D, hdomD, hpgD⟩ := hpropEv rfl
                  exact ⟨D, fun _ => ⟨Evidence.mono_locals hp3.ghost.locals hdomD,
                    Evidence.mono_locals hp3.ghost.locals hpgD⟩,
                    fun Δ' hcur hΔ' => hevFv Δ' hcur (hsUs2 Δ' hΔ')⟩
            · obtain ⟨hs14a, _⟩ := MBody.evalWith_lift_ok hs14a
              cases Result.ok_injective hs14a
              cases Result.ok_injective hs12
              exact .inr ⟨G2, .Err err, self2', rfl, hp2, err, rfl, hf_hp2⟩
        rcases hs12Spec with ⟨G2, self2', field, fieldVal, rfl, hp2, hfvR, hscFv, huFv, hfieldKind⟩ |
            ⟨G2, rErr, self2', rfl, hp2, err, rfl, hf_hp2⟩
        · have hp12 := hp1.trans hp2
          obtain ⟨⟨r1, self4⟩, _, hpia, afterApply⟩ := bind_call_ok hs13
          obtain ⟨hs13, _⟩ := MBody.evalWith_lift_ok afterApply
          have hpiR2 := piRep_mono_post hp2 hpiR_o
          obtain ⟨G3, hp3, hpiaOut⟩ := hPiApply q12 legal12 hp2.inv hpiR2 hfvR
            (hp12.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel))
            (hp12.sameD ▸ hscFv en.d.val ⟨haBel, hABel⟩) hoA (huFv Δ hoA) (atCursor_of hpia)
          have hp13 := hp12.trans hp3
          cases r1 with
          | Err e5 =>
            cases Result.ok_injective hs13
            obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hcall
            cases Result.ok_injective eq
            exact ⟨fun r en' heq => by cases heq; exact ⟨G3, hp13, e5, rfl, hpiaOut⟩,
                   fun _ _ heq => nomatch heq⟩
          | Ok tyNext =>
            cases Result.ok_injective hs13
            obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
            have hjoinRef : (o.join (G2.handles.val field)).Refines o := by
              intro Δ' hΔ'
              exact (LocalOrigin.join_allows_refines hΔ' (huFv Δ' hΔ')).1
            have hsUs3 : UsableBy o (G3.handles.val s) := by
              rw [hp13.ghost.valOrigin hsR]; exact hsUs
            have htcNextBelFull : ∀ k, a.Below k → A.Below k → tcNext.Below k := fun k haK hAK =>
              htcNextBel k (hscP k (htcBel k haK hAK)) (hscFv k ⟨haK, hAK⟩)
            have hrec := hLoop q13 legal13 hp3.inv (hsR.mono hp13.ext)
              (hiter1Start ▸ (hend ▸ Nat.succ_le_of_lt hlt)) (hiter1End.trans hend) htcNextR
              (hp13.sameD ▸ haBel) (hp13.sameD ▸ hABel) htcNextBelFull hoA hsUs3
              (htyNextUs.trans hjoinRef) htyNextA (atCursor_of (MBody.evalWith_call_ok hcall))
            refine ⟨fun r en' heq => ?_, fun valOut enOut heq => ?_⟩
            · obtain ⟨G4, hp4, err, herr⟩ := hrec.1 r en' heq
              exact ⟨G4, hp13.trans hp4, err, herr⟩
            · obtain ⟨G4, τ, T', T2, P2, hp4, hvalR, hscτ, huτ, htyEv', hpfEv, hwh2, hpi2, hdom2, hpg2⟩ :=
                hrec.2 valOut enOut heq
              have hp14 := hp13.trans hp4
              have hg14 := ((hp2.trans hp3).ghost.trans hp4.ghost (hp2.ext.trans hp3.ext)).locals
              have htyEv0_4 := htyEv0_o.mono_locals hg14
              exact ⟨G4, τ, T0, T2, P2, hp14, hvalR, hscτ, huτ, htyEv0_4,
                projectionFields_prepend hiter1Start (hend ▸ hlt) hpiR_o.isPi hp2 hp3 hp4
                  hwh0_o htyEv' (fun T value grow eval current frame allows =>
                    hinstBridge T value grow eval current frame (hjoinRef current allows)) hfieldKind hpfEv,
                hwh2, hpi2, hdom2, hpg2⟩
        · obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs13
          cases Result.ok_injective eq
          obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hcall
          cases Result.ok_injective eq
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp1.trans hp2, err, rfl, hf_hp2⟩,
                 fun _ _ heq => nomatch heq⟩
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst o1
    have hstartEq : iter.start.val = i.val := by rw [hend] at hge; omega
    obtain ⟨⟨r0, self1⟩, qTy, htypi, afterTy⟩ := bind_call_ok hcall
    have legalTy : AllReplies (LegalReply cl own) qTy := by
      obtain ⟨front, cut⟩ := hpre _ _ _ _ _ htypi
      exact allReplies_suffix (cut ▸ hq)
    obtain ⟨G1, hp1, htypiOut⟩ := hTyPi q hq hinv htyR (htcBel en.d.val haBel hABel) htyA (atCursor_of htypi)
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterTy
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterTy
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        have done := projectionDone_postP (prop := prop) (n := n) hpre hDomain hIsProp legalTy hp1.inv hpiR_o
          (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel)) (fun k ha hA => hscP k (htcBel k ha hA))
          hoA (ValAt.post hp1 hsV) hstartEq htyEv0_o hwh0_o afterTy
          (by unfold projectionDoneBody projectionDoneGuard; rfl)
        refine ⟨fun r e eq => ?_, fun val e eq => ?_⟩
        · obtain ⟨G', frame, failure⟩ := done.1 r e eq
          exact ⟨G', hp1.trans frame, failure⟩
        · obtain ⟨G', τ, T, T2, P, frame, tail⟩ := done.2 val e eq
          exact ⟨G', τ, T, T2, P, hp1.trans frame, tail⟩


private theorem projection_refusedP {W : World} {G G' : Ghost} {Δ : Ctx}
    {en mid out : nbe.Engine} {cc : ProjectionCalls} {q rest : ProjectionCursor}
    {s : nbe.V} {n i : U32} {msg : Str} {r : core.result.Result nbe.V nbe.Fail}
    {success : Ghost → nbe.V → Prop}
    (post : EnginePost W G Δ en mid G') (subject : ValAt G Δ (EngineRd en) en.d s)
    (run : let body : MBody pureSignature _ ProjectionIn ProjectionOut ProjectionFailure :=
      MBody.lift (Aeneas.Std.bind (mid.projection_error s n i msg) fun p =>
        let (f, e) := p
        Result.ok (.Err f, e))
      body.evalWith cc body.entry q = Result.ok ((r, out), rest)) :
    ∃ G', EnginePost W G Δ en out G' ∧ ProjectionResultPost W G' Δ out success r :=
  projection_refused post subject (MBody.evalWith_lift_ok run).1

private theorem spineArgs_usable {R : Rd} {G G' : Ghost} {o : LocalOrigin}
    {handles : List nbe.V} {args : List CVal}
    (related : List.Forall₂ (ReadsVal R) handles args) (ghost : GhostExtends G G' R)
    (usable : ∀ u ∈ handles, UsableBy o (G.handles.val u)) :
    ∀ u ∈ handles, UsableBy o (G'.handles.val u) := by
  intro u mem
  obtain ⟨index, inside, rfl⟩ := List.getElem_of_mem mem
  have insideArgs : index < args.length := related.length_eq ▸ inside
  rw [ghost.valOrigin (List.Forall₂.getElem related index inside insideArgs)]
  exact usable _ mem

private theorem projection_constant_read {R : Rd} {value : nbe.V} {B : CVal} {n : U32}
    {ls : nbe.List} {cls : nbe.Class} {sp : U32}
    (reads : ReadsVal R value B) (slot : R.slotVal value = some (.Neutral (.Const n ls cls) sp)) :
    ∃ us args, B = .neutral (.const n us cls) args ∧ R.LvlsReads ls us ∧ Reads R .spine sp args := by
  cases reads with
  | neutral stored head spine =>
    rw [slot] at stored
    cases stored
    cases head with
    | const levels => exact ⟨_, _, rfl, levels, spine⟩
  | lam stored _ | pi stored _ | lamType stored _ _ | sort stored _ | nat stored _ | str stored | unused stored =>
    rw [slot] at stored
    cases stored

private theorem projection_guard_error {α β γ η θ ξ : Type}
    {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {cc : ProjectionCalls} {q rest : ProjectionCursor}
    {view : Result β} {nameRead : β → Body pureSignature γ}
    {display : γ → Result η} {arguments : η → Result θ} {format : θ → Result ξ} {use : ξ → Result String}
    {out : α ⊕ ProjectionFailure}
    (inv : Inv W G Δ en)
    (run : let body : MBody pureSignature _ ProjectionIn ProjectionOut (α ⊕ ProjectionFailure) :=
      (MBody.lift view).bind fun v =>
        (MBody.ofBody (nameRead v)).bind fun named =>
          MBody.lift (
            Aeneas.Std.bind (display named) fun shown =>
              Aeneas.Std.bind (arguments shown) fun args =>
                Aeneas.Std.bind (format args) fun fmt =>
                  Aeneas.Std.bind (use fmt) fun msg =>
                    Aeneas.Std.bind (en.fail (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromString) msg) fun p =>
                      let (err, stopped) := p
                      Result.ok (.inr (.Err err, stopped)))
      body.evalWith cc body.entry q = ok (out, rest)) :
    ∃ err stopped, out = .inr (.Err err, stopped) ∧ EnginePost W G Δ en stopped G ∧
      FailureIn W G Δ stopped err := by
  obtain ⟨observed, -, run⟩ := bind_lift_ok run
  obtain ⟨label, after, -, run⟩ := bind_body_ok run
  obtain ⟨finish, -⟩ := MBody.evalWith_lift_ok run
  obtain ⟨shown, -, finish⟩ := bind_eq_ok finish
  obtain ⟨args, -, finish⟩ := bind_eq_ok finish
  obtain ⟨fmt, -, finish⟩ := bind_eq_ok finish
  obtain ⟨msg, -, finish⟩ := bind_eq_ok finish
  obtain ⟨⟨err, stopped⟩, failRun, finish⟩ := bind_eq_ok finish
  exact ⟨err, stopped, (Result.ok_injective finish).symm, EnginePost.of_fail inv failRun,
    FailureIn.of_plain (fail_from_string_plain failRun)⟩

private noncomputable abbrev projectionTypeMember :=
  Twin.Body.Kernel.nbe.Engine.projection_type.member

private abbrev ProjectionOwnerGuardResult := (nbe.Engine × Bool) ⊕ ProjectionFailure

private noncomputable def projectionOwnerGuard (en : nbe.Engine) (resLvl : U32)
    (value : nbe.V) (check : Bool) : MBody pureSignature _ ProjectionIn ProjectionOut ProjectionOwnerGuardResult :=
  if _ : check = true then
    (MBody.ofBody (Twin.Body.Kernel.universe.Terms.level_eq en.t resLvl 0#u32)).bind fun isZero =>
      ((if _ : isZero = true then MBody.lift (Result.ok (.inl (en, true)))
        else
          (MBody.call Twin.Body.Kernel.nbe.Engine.is_prop_type.index (en, value)).bind fun tested =>
            MBody.lift (let (r, out) := tested
              match r with
              | .Ok isProp => Result.ok (.inl (out, isProp))
              | .Err f => Result.ok (.inr (.Err f, out)))) :
        MBody pureSignature _ ProjectionIn ProjectionOut ProjectionOwnerGuardResult).bind fun r =>
        MBody.lift (match r with
          | .inl _ => Result.ok r
          | .inr _ => Result.ok r)
  else MBody.lift (Result.ok (.inl (en, false)))

private theorem projectionOwnerGuard_postP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ProjectionCalls} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n resLvl : U32}
    {us : List Lvl} {cls : nbe.Class} {sargs : List CVal} {value : nbe.V} {o : LocalOrigin}
    {check : Bool} {q rest : ProjectionCursor} {result : ProjectionOwnerGuardResult}
    {body : MBody pureSignature _ ProjectionIn ProjectionOut ProjectionOwnerGuardResult}
    (hIsProp : ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeSpec W (fun en v => atCursor (cc Twin.Body.Kernel.nbe.Engine.is_prop_type.index) q (en, v)))
    (levelOK : ∀ b, bodyAt (Twin.Body.Kernel.universe.Terms.level_eq en.t resLvl 0#u32) q = ok b →
      ProjectionOwnerSort W n b)
    (legal : AllReplies (LegalReply cl own) q) (inv : Inv W G Δ en)
    (read : ReadsVal (EngineRd en) value (.neutral (.const n us cls) sargs))
    (bound : (CVal.neutral (.const n us cls) sargs).Below en.d.val)
    (allowed : o.Allows Δ) (use : UsableBy o (G.handles.val value))
    (run : body.evalWith cc body.entry q = .ok (result, rest))
    (bodyEq : body = projectionOwnerGuard en resLvl value check) :
    (∃ G' out prop, result = .inl (out, prop) ∧ EnginePost W G Δ en out G' ∧
      Evidence W G'.locals o (.projProp (if check then .full else .io) (.neutral (.const n us cls) sargs) prop)) ∨
    (∃ G' rErr out, result = .inr (rErr, out) ∧ EnginePost W G Δ en out G' ∧
      ∃ err, rErr = .Err err ∧ FailureIn W G' Δ out err) := by
  rw [bodyEq] at run
  unfold projectionOwnerGuard at run
  cases check with
  | false =>
    replace run := (evalWith_dite_neg Bool.false_ne_true).symm.trans run
    obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective eq
    exact .inl ⟨G, en, false, rfl, EnginePost.refl inv, fun _ _ _ => .projPropIO⟩
  | true =>
    replace run := (evalWith_dite_pos (rfl : true = true)).symm.trans run
    obtain ⟨isZero, mid, levelRun, run⟩ := bind_body_ok run
    have sort := levelOK isZero (bodyAt_of levelRun)
    obtain ⟨tested, after, guardRun, run⟩ := MBody.evalWith_bind_ok run
    cases isZero with
    | true =>
      replace guardRun := (evalWith_dite_pos (rfl : true = true)).symm.trans guardRun
      obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok guardRun
      cases Result.ok_injective eq
      obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective eq
      exact .inl ⟨G, en, true, rfl, EnginePost.refl inv, fun _ _ _ => .projPropDeclared sort⟩
    | false =>
      replace guardRun := (evalWith_dite_neg Bool.false_ne_true).symm.trans guardRun
      obtain ⟨⟨r, out⟩, tail, propRun, guardRun⟩ := bind_call_ok guardRun
      obtain ⟨pre, cut⟩ := body_prefix _ _ levelRun
      obtain ⟨G', frame, propPost⟩ :=
        hIsProp mid (allReplies_suffix (cut ▸ legal)) inv read bound (use Δ allowed) (atCursor_of propRun)
      obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok guardRun
      cases r with
      | Err f =>
        cases Result.ok_injective eq
        obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective eq
        exact .inr ⟨G', .Err f, out, rfl, frame, f, rfl, propPost⟩
      | Ok res =>
        cases Result.ok_injective eq
        obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
        cases Result.ok_injective eq
        exact .inl ⟨G', out, res, rfl, frame, fun context current allow =>
          .projPropCheck sort (propPost context current (use context allow))⟩

private theorem projectionType_evidence {W : World} {G₁ G₂ G₃ G₄ : Ghost} {Δ : Ctx}
    {out : nbe.Engine} {n i ctor : U32} {di : DeclInfo} {params indices : Usize}
    {ctors all : alloc.vec.Vec U32} {rec refl : Bool} {nst : Usize} {res idx : U32}
    {a A τ T₀ T₁ T₂ P : CVal} {levels : List Lvl} {cls : nbe.Class} {args : List CVal}
    {prop check : Bool} {origin originType : LocalOrigin}
    (frame : Inv W G₄ Δ out)
    (growWh : LocalTable.Grows G₁.locals G₄.locals) (growProp : LocalTable.Grows G₂.locals G₄.locals)
    (growType : LocalTable.Grows G₃.locals G₄.locals)
    (typeUsable : originType.Refines origin)
    (decl : W.decl n = some di) (safe : check = true → Δ.unsafe_ = false → di.Safe)
    (kind : di.kind = .Inductive params indices ctors rec refl nst all res idx)
    (ctorsList : ctors.val = [ctor]) (zeroIndices : indices = 0#usize) (len : args.length = params.val)
    (whnf : Evidence W G₁.locals originType (.whnf A (.neutral (.const n levels cls) args)))
    (isProp : Evidence W G₂.locals origin (.projProp (if check then .full else .io) (.neutral (.const n levels cls) args) prop))
    (constType : Evidence W G₃.locals LocalOrigin.independent (.constType ctor levels T₀))
    (instantiate : Evidence W G₄.locals origin (.instMany T₀ (args.drop 0) T₁))
    (fields : Evidence W G₄.locals origin (.projFields a n prop 0 i.val T₁ T₂))
    (whnfResult : Evidence W G₄.locals origin (.whnf T₂ P)) (pi : IsPi P)
    (domain : Evidence W G₄.locals origin (.dom P τ)) (guard : Evidence W G₄.locals origin (.propGuard prop τ)) :
    if check then ScopedEvidence W G₄ origin Δ.scope (.projType .full a A n i.val τ)
    else Evidence W G₄.locals origin (.projType .io a A n i.val τ) := by
  have whnf := Evidence.mono_locals growWh whnf
  have isProp := Evidence.mono_locals growProp isProp
  have constType := Evidence.mono_locals growType constType
  have instantiate : Evidence W G₄.locals origin (.instMany T₀ (args.take params.val) T₁) := by
    rw [List.take_of_length_le (Nat.le_of_eq len), ← List.drop_zero (l := args)]
    exact instantiate
  cases check with
  | false =>
    intro context current allow
    exact .projType (whnf context current (typeUsable context allow)) decl
      (fun h => nomatch h) kind ctorsList ⟨zeroIndices, len⟩ (isProp context current allow)
      (constType context current trivial) (instantiate context current allow) (fields context current allow)
      (whnfResult context current allow) pi (domain context current allow) (guard context current allow)
  | true =>
    refine ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, frame.frame.scopeEntry, fun context current _ _ unsafeEq _ allow => ?_⟩
    exact .projType (whnf context current (typeUsable context allow)) decl
      (fun _ hu => safe rfl (unsafeEq.symm.trans hu)) kind ctorsList ⟨zeroIndices, len⟩
      (isProp context current allow) (constType context current trivial) (instantiate context current allow)
      (fields context current allow) (whnfResult context current allow) pi (domain context current allow)
      (guard context current allow)

-- The member has nested declaration guards and a large loop argument tuple.
/-- Replay projection typing over a legal reply cursor. -/
theorem projection_type_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v => atCursor (cc Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hIsProp : ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeSpec W (fun en v => atCursor (cc Twin.Body.Kernel.nbe.Engine.is_prop_type.index) q (en, v)))
    (hConstType : ∀ q, AllReplies (LegalReply cl own) q →
      ConstTypeSpec W (fun en n levels => atCursor (cc Twin.Body.Kernel.nbe.Engine.const_type.index) q (en, n, levels)))
    (hDeclSrc : ∀ {G Δ en n q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.nbe.Engine.decl en n) q = ok out → nbe.Engine.decl en n = ok out)
    (hLevelEqSrc : ∀ {G Δ en a b q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.universe.Terms.level_eq en.t a b) q = ok out → universe.Terms.level_eq en.t a b = ok out)
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
          i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
          s1 s2 dm1 e c s3 s4 dm2 e1 c1 s5 s6 dm3 e2 c2 s7 s8 dm4 e3 c3 =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.projection_type_loop0.index) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b, b1,
          i3, v1, result, i4, b2, b3, opt, params1, indices1, result1, prop, ty, start,
          s1, s2, dm1, e, c, s3, s4, dm2, e1, c1, s5, s6, dm3, e2, c2, s7, s8, dm4, e3, c3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun en s st n i check1 =>
        atCursor (fun arg => (projectionTypeMember arg).evalWith cc (projectionTypeMember arg).entry)
          q (en, s, st, n, i, check1)) := by
  intro q hq G Δ en en' s st n i check1 a A r hinv hsR hstR haBel hABel hsA hstA hcall
  obtain ⟨rest, hcall⟩ := of_atCursor hcall
  dsimp only [projectionTypeMember] at hcall
  rw [Twin.Body.Kernel.nbe.Engine.projection_type.member.eq_body] at hcall
  dsimp only at hcall
  have hsV : ValAt G Δ (EngineRd en) en.d s := ⟨a, hsR, haBel, hsA⟩
  obtain ⟨⟨r0, self1⟩, qWh, hwh, afterWhnf⟩ := bind_call_ok hcall
  have legalWh : AllReplies (LegalReply cl own) qWh := by
    obtain ⟨front, cut⟩ := hpre _ _ _ _ _ hwh
    exact allReplies_suffix (cut ▸ hq)
  obtain ⟨G1, hp1, hwhOut⟩ := hWhnf q hq hinv hstR hABel hstA (atCursor_of hwh)
  cases r0 with
  | Err e0 =>
    obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterWhnf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, hwhOut⟩
  | Ok stVal =>
    obtain ⟨B, hBR, hscB, huB, hevWh⟩ := hwhOut
    obtain ⟨vw, hvw, afterWhnf⟩ := bind_lift_ok afterWhnf
    obtain ⟨v1, hv1, viewRun⟩ := bind_lift_ok afterWhnf
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | Neutral hd sp =>
      cases hd with
      | Const sn ls cls =>
        obtain ⟨us, sargs, rfl, hl, hsp⟩ := projection_constant_read hBR hsv
        by_cases hsn : sn = n
        · subst n
          have hneF : ¬ (sn != sn) = true := by simp
          replace viewRun := (evalWith_dite_neg hneF).symm.trans viewRun
          obtain ⟨⟨r1, self2⟩, qDecl, declRun, afterDecl⟩ := bind_body_ok viewRun
          have hdecl := hDeclSrc hp1.inv legalWh (bodyAt_of declRun)
          have legalDecl : AllReplies (LegalReply cl own) qDecl := by
            obtain ⟨front, cut⟩ := body_prefix _ _ declRun
            exact allReplies_suffix (cut ▸ legalWh)
          cases r1 with
          | Err e1 =>
            obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterDecl
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨G1, hp1.trans (Inv.of_decl hp1.inv hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
          | Ok val1 =>
            obtain ⟨hself2, di, hwd, _, _, hdiKind, hdiUn, hdiPa⟩ := hp1.inv.of_decl_ok hdecl
            subst self2
            obtain ⟨s1Guard, qGuard, hs1Guard, hcall⟩ := MBody.evalWith_bind_ok afterDecl
            have legalGuard : AllReplies (LegalReply cl own) qGuard := by
              obtain ⟨front, cut⟩ := member_prefix hpre _ _ hs1Guard
              exact allReplies_suffix (cut ▸ legalDecl)
            have hs1GuardSpec :
                (s1Guard = .inl (self1, val1) ∧
                  (check1 = true → self1.unsafe_ = false → val1.unsafe_ = false ∧ val1.partial = false)) ∨
                (∃ err self', s1Guard = .inr (.Err err, self') ∧ EnginePost W G1 Δ self1 self' G1 ∧
                  FailureIn W G1 Δ self' err) := by
              cases check1 with
              | false =>
                replace hs1Guard := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans hs1Guard
                obtain ⟨hs1Guard, _⟩ := MBody.evalWith_lift_ok hs1Guard
                exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun hc => by cases hc⟩
              | true =>
                replace hs1Guard := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans hs1Guard
                obtain ⟨s2Guard, _, hs2Guard, hs1Guard⟩ := MBody.evalWith_bind_ok hs1Guard
                have hs2Spec :
                    (s2Guard = .inl self1 ∧ (self1.unsafe_ = false → val1.unsafe_ = false)) ∨
                    ∃ err self', s2Guard = .inr (.Err err, self') ∧ EnginePost W G1 Δ self1 self' G1 ∧
                      FailureIn W G1 Δ self' err := by
                  cases hUn : val1.unsafe_ with
                  | false =>
                    replace hs2Guard := (evalWith_dite_neg (show ¬ val1.unsafe_ = true by simp [hUn])).symm.trans hs2Guard
                    obtain ⟨hs2Guard, _⟩ := MBody.evalWith_lift_ok hs2Guard
                    exact .inl ⟨(Result.ok_injective hs2Guard).symm, fun _ => rfl⟩
                  | true =>
                    replace hs2Guard := (evalWith_dite_pos (hUn)).symm.trans hs2Guard
                    cases hSelfUn : self1.unsafe_ with
                    | true =>
                      replace hs2Guard := (evalWith_dite_pos hSelfUn).symm.trans hs2Guard
                      obtain ⟨hs2Guard, _⟩ := MBody.evalWith_lift_ok hs2Guard
                      exact .inl ⟨(Result.ok_injective hs2Guard).symm, fun hf => by cases hf⟩
                    | false =>
                      replace hs2Guard := (evalWith_dite_neg (show ¬ self1.unsafe_ = true by simp [hSelfUn])).symm.trans hs2Guard
                      exact .inr (projection_guard_error hp1.inv hs2Guard)
                rcases hs2Spec with ⟨hs2Inl, hValUn⟩ | ⟨err, self', hs2Inr, hpG, hfG⟩
                · rw [hs2Inl] at hs1Guard; dsimp only at hs1Guard
                  cases hPa : val1.partial with
                  | false =>
                    replace hs1Guard := (evalWith_dite_neg (show ¬ val1.partial = true by simp [hPa])).symm.trans hs1Guard
                    obtain ⟨hs1Guard, _⟩ := MBody.evalWith_lift_ok hs1Guard
                    exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun _ hsu => ⟨hValUn hsu, rfl⟩⟩
                  | true =>
                    replace hs1Guard := (evalWith_dite_pos (hPa)).symm.trans hs1Guard
                    cases hSelfUn : self1.unsafe_ with
                    | true =>
                      replace hs1Guard := (evalWith_dite_pos hSelfUn).symm.trans hs1Guard
                      obtain ⟨hs1Guard, _⟩ := MBody.evalWith_lift_ok hs1Guard
                      exact .inl ⟨(Result.ok_injective hs1Guard).symm, fun _ hf => by cases hf⟩
                    | false =>
                      replace hs1Guard := (evalWith_dite_neg (show ¬ self1.unsafe_ = true by simp [hSelfUn])).symm.trans hs1Guard
                      exact .inr (projection_guard_error hp1.inv hs1Guard)
                · rw [hs2Inr] at hs1Guard
                  obtain ⟨hs1Guard, _⟩ := MBody.evalWith_lift_ok hs1Guard
                  exact .inr ⟨err, self', (Result.ok_injective hs1Guard).symm, hpG, hfG⟩
            rcases hs1GuardSpec with ⟨rfl, hValSafe⟩ | ⟨err, self', rfl, hpG, hfG⟩
            swap
            · obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
              exact ⟨G1, hp1.trans hpG, hfG⟩
            dsimp only at hcall
            generalize hkind : val1.kind = kind at hcall
            cases kind with
            | Inductive params indices ctors rec refl nst all result idx =>
              dsimp only at hcall
              by_cases hind0 : indices = 0#usize
              · have sameIndex : ¬ (indices != 0#usize) = true := fun h => bne_iff_ne.mp h hind0
                replace hcall := (evalWith_dite_neg sameIndex).symm.trans hcall
                by_cases hct1 : alloc.vec.Vec.len ctors = 1#usize
                · replace hcall := (evalWith_dite_neg (show ¬ (alloc.vec.Vec.len ctors != 1#usize) = true by simp [hct1])).symm.trans hcall
                  obtain ⟨vs, hbvs⟩ : ∃ vs, SpineHandles (EngineRd self1) sp vs := by
                    cases hsp with
                    | spine hnd hvs _ hall _ => exact ⟨_, _, hnd, hvs, hall⟩
                  obtain ⟨vw', hvw', hcall⟩ := bind_lift_ok hcall
                  obtain ⟨i4, hsplen, hcall⟩ := bind_lift_ok hcall
                  obtain ⟨count, castRun, hcall⟩ := bind_lift_ok hcall
                  cases Result.ok_injective castRun
                  have hi4Val : i4.val = vs.length := view_spine_len_spec hvw' hbvs hsplen
                  have hforAll := spine_forall2_pt hsp hbvs
                  have hsargsLen : sargs.length = i4.val := by rw [← hforAll.length_eq, hi4Val]
                  by_cases hspEq : UScalar.cast .Usize i4 = params
                  · replace hcall := (evalWith_dite_neg (show ¬ (UScalar.cast .Usize i4 != params) = true by simp [hspEq])).symm.trans hcall
                    have hlenEq : sargs.length = params.val := by
                      rw [hsargsLen, ← cast_u32_usize_val i4, hspEq]
                    obtain ⟨s1, qS1, hs1, hcall⟩ := MBody.evalWith_bind_ok hcall
                    have legalS1 : AllReplies (LegalReply cl own) qS1 := by
                      obtain ⟨front, cut⟩ := member_prefix hpre _ _ hs1
                      exact allReplies_suffix (cut ▸ legalGuard)
                    obtain ⟨hjoinA, hsUsJoin, hstUsJoin⟩ := LocalOrigin.join_allows_refines hsA hstA
                    have huBJoin : UsableBy ((G.handles.val s).join (G.handles.val st)) (G1.handles.val stVal) :=
                      huB.trans hstUsJoin
                    have hs1Spec := projectionOwnerGuard_postP (check := check1) (resLvl := result)
                      hIsProp (fun _ run =>
                        Inv.of_terms_level_eq_zero hp1.inv hwd (hdiKind.trans hkind)
                          (hLevelEqSrc hp1.inv legalGuard run))
                      legalGuard hp1.inv (.neutral hsv (.const hl) hsp)
                      (hp1.sameD ▸ hscB en.d.val hABel) hjoinA huBJoin hs1
                      (by unfold projectionOwnerGuard; rfl)
                    rcases hs1Spec with ⟨G2, self2, prop, rfl, hp2, hppEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf_hp2⟩
                    · have hp12 := hp1.trans hp2
                      obtain ⟨ctor, hctorIdx, hcall⟩ := bind_lift_ok hcall
                      obtain ⟨⟨r2, self3⟩, qCt, hct, afterConst⟩ := bind_call_ok hcall
                      have legalCt : AllReplies (LegalReply cl own) qCt := by
                        obtain ⟨front, cut⟩ := hpre _ _ _ _ _ hct
                        exact allReplies_suffix (cut ▸ legalS1)
                      have hctLen1 : ctors.val.length = 1 := by
                        unfold alloc.vec.Vec.len at hct1
                        have := congrArg UScalar.val hct1
                        simpa using this
                      have hctorsList : ctors.val = [ctor] := by
                        have hg := vec_index_usize_eq hctorIdx
                        cases hcl : ctors.val with
                        | nil => simp [hcl] at hctLen1
                        | cons c0 cs =>
                          cases cs with
                          | nil =>
                            simp only [hcl, UScalar.ofNatCore_val_eq, List.getElem?_cons_zero, Option.some.injEq] at hg
                            subst hg; rfl
                          | cons _ _ => simp [hcl] at hctLen1
                      obtain ⟨G3, hp3, hctOut⟩ := hConstType qS1 legalS1 hp2.inv (hp2.ext.lvls hl) (atCursor_of hct)
                      have hp13 := hp12.trans hp3
                      cases r2 with
                      | Err e2 =>
                        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok afterConst
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                        exact ⟨G3, hp13, hctOut⟩
                      | Ok val2 =>
                        obtain ⟨T0, hT0R, hclT0, hGval2, hevCT⟩ := hctOut
                        obtain ⟨index, castRun, afterConst⟩ := bind_lift_ok afterConst
                        cases Result.ok_injective castRun
                        obtain ⟨nd, hnd, afterConst⟩ := bind_lift_ok afterConst
                        obtain ⟨base, baseRun, afterConst⟩ := bind_lift_ok afterConst
                        cases Result.ok_injective baseRun
                        obtain ⟨s3, _, hloop, hcall⟩ := bind_call_ok afterConst
                        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
                        have hndGet : self3.s.spines.val[sp.val]? = some nd := by
                          have hg := vec_index_usize_eq hnd
                          rw [cast_u32_usize_val] at hg; exact hg
                        have hndLenEq : params.val = nd.len.val := by
                          obtain ⟨nd0, hnd0, hvsLen0, _⟩ := hbvs
                          have hnd03 := (hp2.ext.trans hp3.ext).spines _ _ hnd0
                          have hEq : nd0 = nd := Option.some.inj (hnd03.symm.trans hndGet)
                          subst hEq
                          rw [← hlenEq, ← hforAll.length_eq, hvsLen0]
                        have hsUs3 : UsableBy ((G.handles.val s).join (G.handles.val st)) (G3.handles.val s) := by
                          rw [hp13.ghost.valOrigin hsR]; exact hsUsJoin
                        have hargUs3 := spineArgs_usable hforAll (hp2.ghost.trans hp3.ghost hp2.ext)
                          (fun u mem => ((hp1.inv.neuOrigin stVal (.Const sn ls cls) sp vs hsv hbvs).2.1 u mem).trans huBJoin)
                        have hsargsBel : ∀ x ∈ sargs, ScopedBy A.Below x := fun x hx k hAK => by
                          cases hscB k hAK with | neutral _ h2 => exact h2 x hx
                        have hrec := hLoop qCt legalCt hp3.inv (hsR.mono hp13.ext)
                          (hsp.mono (hp2.ext.trans hp3.ext))
                          (spineHandles_mono_pt (hp2.ext.trans hp3.ext) hbvs)
                          ⟨nd, hndGet, cast_u32_usize_val nd.start, hndLenEq⟩
                          (Nat.zero_le _) rfl (.val hT0R)
                          (hp13.sameD ▸ haBel) (hp13.sameD ▸ hABel) hsargsBel
                          (fun k _ _ => hclT0 k) hjoinA hsUs3 hargUs3
                          (by rw [tyOrigin, hGval2]; exact LocalOrigin.Refines.independent _)
                          (by rw [tyAllows, hGval2]; trivial) (atCursor_of hloop)
                        cases s3 with
                        | inl p1 =>
                          cases Result.ok_injective hcall
                          obtain ⟨G4, hp4, err, rfl, hf4⟩ := hrec.1 r en' rfl
                          exact ⟨G4, hp13.trans hp4, hf4⟩
                        | inr p1 =>
                          rcases p1 with ⟨v3, e1⟩
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                          obtain ⟨G4, τ, T0', T1, T2, P2, hp4, hv3R, hscτ, huτ, htyEv0,
                            himEv, hpfEv, hwh2, hpi2, hdom2, hpg2⟩ := hrec.2 v3 e1 rfl
                          change T0' = T0 at htyEv0
                          subst T0'
                          have hp14 := hp13.trans hp4
                          have hg14 : LocalTable.Grows G1.locals G4.locals :=
                            ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).locals
                          have hg24 : LocalTable.Grows G2.locals G4.locals :=
                            (hp3.ghost.trans hp4.ghost hp3.ext).locals
                          have safe : check1 = true → Δ.unsafe_ = false → di.Safe := fun check hu => by
                            obtain ⟨hu1, hp1'⟩ := hValSafe check (hp1.inv.frame.unsafe_.symm ▸ hu)
                            exact ⟨hdiUn.trans hu1, hdiPa.trans hp1'⟩
                          exact ⟨G4, hp14, τ, hv3R, hscτ, huτ,
                            projectionType_evidence hp14.inv hg14 hg24 hp4.ghost.locals hstUsJoin hwd safe
                              (hdiKind.trans hkind) hctorsList hind0 hlenEq hevWh hppEv hevCT
                              himEv hpfEv hwh2 hpi2 hdom2 hpg2⟩
                    · obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                      exact ⟨G2, hp1.trans hp2, hf_hp2⟩
                  · have hspNe : (UScalar.cast .Usize i4 != params) = true := by simp [hspEq]
                    replace hcall := (evalWith_dite_pos hspNe).symm.trans hcall
                    exact projection_refusedP (i := i) (msg := toStr "invalid structure projection") hp1 hsV hcall
                · have hctNe : (alloc.vec.Vec.len ctors != 1#usize) = true := by simp [hct1]
                  replace hcall := (evalWith_dite_pos hctNe).symm.trans hcall
                  exact projection_refusedP (i := i) (msg := toStr "invalid structure projection") hp1 hsV hcall
              · have hindNe : (indices != 0#usize) = true := by simp [hind0]
                replace hcall := (evalWith_dite_pos hindNe).symm.trans hcall
                exact projection_refusedP (i := i) (msg := toStr "projection from an indexed family") hp1 hsV hcall
            | _ =>
              exact projection_refusedP (i := i) (msg := toStr "projection from non-inductive") hp1 hsV hcall
        · have hneT : (sn != n) = true := by simp [hsn]
          have hcall := (evalWith_dite_pos hneT).symm.trans viewRun
          exact projection_refusedP (i := i) (msg := toStr "projection structure name mismatch") hp1 hsV hcall
      | _ =>
        exact projection_refusedP (i := i) (msg := toStr "projection from non-structure") hp1 hsV viewRun
    | _ =>
      exact projection_refusedP (i := i) (msg := toStr "projection from non-structure") hp1 hsV viewRun



private noncomputable abbrev projectionParamLoopMember :=
  Twin.Body.Kernel.nbe.Engine.projection_type_loop0.member

-- The large argument tuple is projected through the recursive branch.
/-- Replay one round of the projection parameter instantiation loop at a legal reply cursor. -/
theorem projection_type_loop0_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hTyPi : ∀ q, AllReplies (LegalReply cl own) q →
      TyPiSpec W (fun en ty => atCursor (cc Twin.Body.Kernel.nbe.Engine.ty_pi.index) q (en, ty)))
    (hPiApply : ∀ q, AllReplies (LegalReply cl own) q →
      PiApplySpec W (fun en pi v => atCursor (cc Twin.Body.Kernel.nbe.Engine.pi_apply.index) q (en, pi, v)))
    (hLoop0 : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
          i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
          s1 s2 dm6 e c s3 s4 dm7 e1 c1 s5 s6 dm8 e2 c2 s7 s8 dm9 e3 c3 =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.projection_type_loop0.index) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b, b1,
          i3, v1, result, i4, b2, b3, opt, params1, indices1, result1, prop, ty, start,
          s1, s2, dm6, e, c, s3, s4, dm7, e1, c1, s5, s6, dm8, e2, c2, s7, s8, dm9, e3, c3)))
    (hInner : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Loop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
          i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
          s1 s2 dm1 e c s3 s4 dm2 e1 c1 s5 s6 dm3 e2 c2 s7 s8 dm4 e3 c3 s9 s10 dm5 e4 c4 =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.projection_type_loop0_loop0.index) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b, b1,
          i3, v1, result, i4, b2, b3, opt, params1, indices1, result1, prop, ty, start,
          s1, s2, dm1, e, c, s3, s4, dm2, e1, c1, s5, s6, dm3, e2, c2, s7, s8, dm4, e3, c3, s9, s10, dm5, e4, c4))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeLoop0Spec W (fun iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
          i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
          s1 s2 dm6 e c s3 s4 dm7 e1 c1 s5 s6 dm8 e2 c2 s7 s8 dm9 e3 c3 =>
        atCursor (fun arg => (projectionParamLoopMember arg).evalWith cc (projectionParamLoopMember arg).entry) q
          (iter, en, s, st, n, i, check1, st1, sn, ls, sp, i1, v, i2, params, indices, ctors, b, b1,
          i3, v1, result, i4, b2, b3, opt, params1, indices1, result1, prop, ty, start,
          s1, s2, dm6, e, c, s3, s4, dm7, e1, c1, s5, s6, dm8, e2, c2, s7, s8, dm9, e3, c3)) := by
  intro q hq G Δ iter en s st n i check1 st1 sn ls sp i1 v i2 params indices ctors b b1
    i3 v1 result i4 b2 b3 opt params1 indices1 result1 prop ty start
    s1 s2 dm6 e c s3 s4 dm7 e1 c1 s5 s6 dm8 e2 c2 s7 s8 dm9 e3 c3
    a A sargs vs tc o out hinv hsR hsp hbvs hspNd hle hend htyR haBel hABel hsargsBel htcBel
    hoA hsUs hargUs htyUs htyA hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [projectionParamLoopMember] at hcall
  rw [Twin.Body.Kernel.nbe.Engine.projection_type_loop0.member.eq_body] at hcall
  dsimp only at hcall
  have hsV : ValAt G Δ (EngineRd en) en.d s := ⟨a, hsR, haBel, hsUs Δ hoA⟩
  obtain ⟨⟨o1, iter1⟩, hnext, hcall⟩ := bind_lift_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_usize_spec hnext
  obtain ⟨nd, hnd, hstart, hparamsLen⟩ := hspNd
  have ⟨nd', hnd', hvsLen, hargsAt⟩ := hbvs
  have hndEq : nd' = nd := Option.some.inj (hnd'.symm.trans hnd)
  subst nd'
  have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs sargs := spine_forall2_pt hsp hbvs
  have hsargsLen : sargs.length = params.val := by
    rw [← hforAll.length_eq, hvsLen, hparamsLen]
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst hoptSome
    obtain ⟨i5, hi5, hcall⟩ := bind_lift_ok hcall
    obtain ⟨ap, hap, hcall⟩ := bind_lift_ok hcall
    obtain ⟨⟨r0, self1⟩, q1, htypi, hcall⟩ := bind_call_ok hcall
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ htypi; exact allReplies_suffix hq
    have hposVs : iter.start.val < vs.length := by rw [hvsLen, ← hparamsLen, ← hend]; exact hlt
    have hi5Val : i5.val = start.val + iter.start.val := by
      rw [← Result.ok_injective hi5]
      apply usize_wrapping_add_val
      have hentry := (List.getElem?_eq_some_iff.mp (hargsAt iter.start.val hposVs)).1
      change nd.start.val + iter.start.val < en.s.spine_args.val.length at hentry
      rw [hstart]
      exact (Nat.le_of_lt hentry).trans en.s.spine_args.slice.property
    have hposArgs : iter.start.val < sargs.length := by rw [hsargsLen, ← hend]; exact hlt
    have hapEq : ap = vs[iter.start.val]'hposVs := by
      have hget := vec_index_usize_eq hap
      rw [hi5Val, hstart, hargsAt iter.start.val hposVs] at hget
      exact Option.some.inj hget.symm
    have hapR : ReadsVal (EngineRd en) ap (sargs[iter.start.val]'hposArgs) := by
      rw [hapEq]
      exact List.Forall₂.getElem hforAll iter.start.val hposVs hposArgs
    have hapMem : ap ∈ vs := hapEq ▸ List.getElem_mem hposVs
    have hapBel : ScopedBy A.Below (sargs[iter.start.val]'hposArgs) :=
      hsargsBel _ (List.getElem_mem hposArgs)
    obtain ⟨G1, hp1, htypiOut⟩ := hTyPi q hq hinv htyR (htcBel en.d.val haBel hABel) htyA (atCursor_of htypi)
    have hsR1 : ReadsVal (EngineRd self1) s a := hsR.mono hp1.ext
    have hsA1 : (G1.handles.val s).Allows Δ := by rw [hp1.ghost.valOrigin hsR]; exact hsUs Δ hoA
    cases r0 with
    | Err e5 =>
      obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1, e5, rfl, htypiOut⟩,
             fun _ _ heq => (nomatch heq)⟩
    | Ok opi =>
      cases opi with
      | none =>
        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨⟨f1, self2⟩, hperr, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hpE, hfail⟩ := projection_error_spec hp1.inv hperr
        have hf1 := hfail a hsR1 (hp1.sameD ▸ haBel) hsA1
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by cases heq; exact ⟨G1, hp1.trans hpE, f1, rfl, hf1⟩,
               fun _ _ heq => (nomatch heq)⟩
      | some pi =>
        obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
        have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_lift_origin (Δ := Δ) hpiR htyUs
        have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
        have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
          hwh0 Δ' hcur (htyUs Δ' hΔ')
        obtain ⟨⟨r1, self2⟩, q2, hpia, hcall⟩ := bind_call_ok hcall
        have hq2 : AllReplies (LegalReply cl own) q2 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hpia; exact allReplies_suffix hq1
        have hapUs1 : UsableBy o (G1.handles.val ap) := by
          rw [hp1.ghost.valOrigin hapR]; exact hargUs ap hapMem
        obtain ⟨G2, hp2, hpiaOut⟩ := hPiApply q1 hq1 hp1.inv hpiR_o (hapR.mono hp1.ext)
          (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val haBel hABel))
          (hp1.sameD ▸ hapBel en.d.val hABel) hoA (hapUs1 Δ hoA) (atCursor_of hpia)
        have hp12 := hp1.trans hp2
        cases r1 with
        | Err e4 =>
          obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by cases heq; exact ⟨G2, hp12, e4, rfl, hpiaOut⟩,
                 fun _ _ heq => nomatch heq⟩
        | Ok tyNext =>
          obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
          have hjoinRef : (o.join (G1.handles.val ap)).Refines o := by
            intro Δ' hΔ'
            exact (LocalOrigin.join_allows_refines hΔ' (hapUs1 Δ' hΔ')).1
          have hsUs2 : UsableBy o (G2.handles.val s) := by
            rw [hp12.ghost.valOrigin hsR]; exact hsUs
          have hargUs2 : ∀ u ∈ vs, UsableBy o (G2.handles.val u) := by
            intro u hu
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
            have hkA : k < sargs.length := hforAll.length_eq ▸ hk
            rw [hp12.ghost.valOrigin (List.Forall₂.getElem hforAll k hk hkA)]
            exact hargUs _ hu
          have htcNextBelFull : ∀ k, a.Below k → A.Below k → tcNext.Below k := fun k haK hAK =>
            htcNextBel k (hscP k (htcBel k haK hAK)) (hapBel k hAK)
          have hrec := hLoop0 q2 hq2 hp2.inv (hsR.mono hp12.ext)
            (hsp.mono hp12.ext) (spineHandles_mono_pt hp12.ext hbvs)
            ⟨nd, hp12.ext.spines _ _ hnd, hstart, hparamsLen⟩
            (hiter1Start ▸ (hend ▸ Nat.succ_le_of_lt hlt)) (hiter1End.trans hend)
            htcNextR (hp12.sameD ▸ haBel) (hp12.sameD ▸ hABel) hsargsBel htcNextBelFull
            hoA hsUs2 hargUs2 (htyNextUs.trans hjoinRef) htyNextA (atCursor_of (MBody.evalWith_call_ok hcall))
          refine ⟨fun r en' heq => ?_, fun valOut enOut heq => ?_⟩
          · obtain ⟨G3, hp3, err, herr⟩ := hrec.1 r en' heq
            exact ⟨G3, hp12.trans hp3, err, herr⟩
          · obtain ⟨G3, τ, T', T1, T2, P2, hp3, hvalR, hscτ, huτ, htyEv', himEv, hpfEv, hwh2, hpi2, hdom2, hpg2⟩ :=
              hrec.2 valOut enOut heq
            have hp13 := hp12.trans hp3
            have htyEv'_join : TyEvalEv W G3.locals (o.join (G1.handles.val ap)) tcNext T' :=
              htyEv'.mono_origin (fun Δ' hΔ' => LocalOrigin.join_allows_left hΔ')
            have hinstEv : Evidence W G3.locals o (.inst P (sargs[iter.start.val]'hposArgs) T') :=
              fun Δ' hcur hΔ' =>
                hinstBridge G3.locals T' hp3.ghost.locals htyEv'_join Δ' hcur (hjoinRef Δ' hΔ')
            have hg13 : LocalTable.Grows G1.locals G3.locals :=
              (hp2.ghost.trans hp3.ghost hp2.ext).locals
            have htyEv0_3 : TyEvalEv W G3.locals o tc T0 := htyEv0_o.mono_locals hg13
            have hwh0_3 : Evidence W G3.locals o (.whnf T0 P) := Evidence.mono_locals hg13 hwh0_o
            have hdropEq : sargs.drop iter.start.val =
                (sargs[iter.start.val]'hposArgs) :: sargs.drop iter1.start.val := by
              rw [hiter1Start]; exact List.drop_eq_getElem_cons hposArgs
            refine ⟨G3, τ, T0, T1, T2, P2, hp13, hvalR, hscτ, huτ, htyEv0_3, ?_, hpfEv, hwh2, hpi2, hdom2, hpg2⟩
            rw [hdropEq]
            intro Δ' hcur hΔ'
            exact .instManyCons (hwh0_3 Δ' hcur hΔ') hpiR_o.isPi (hinstEv Δ' hcur hΔ') (himEv Δ' hcur hΔ')
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst hnone
    obtain ⟨s9, q1, hinner, hcall⟩ := bind_call_ok hcall
    obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
    have hs9Eq : s9 = out := by
      cases s9 with
      | inl _ => exact Result.ok_injective hcall
      | inr _ => exact Result.ok_injective hcall
    subst hs9Eq
    have hrec := hInner q hq hinv hsR (Nat.zero_le _) rfl htyR
      haBel hABel htcBel hoA hsUs htyUs htyA (atCursor_of hinner)
    have hdropNil : sargs.drop iter.start.val = [] :=
      List.drop_eq_nil_of_le (by rw [hsargsLen, ← hend]; exact hge)
    refine ⟨hrec.1, fun valOut enOut heq => ?_⟩
    obtain ⟨G1, τ, T0, T2, P2, hp1, hvalR, hscτ, huτ, htyEv0, hpfEv, hwh2, hpi2, hdom2, hpg2⟩ :=
      hrec.2 valOut enOut heq
    refine ⟨G1, τ, T0, T0, T2, P2, hp1, hvalR, hscτ, huτ, htyEv0, ?_, ?_, hwh2, hpi2, hdom2, hpg2⟩
    · rw [hdropNil]; exact fun _ _ _ => .instManyNil
    · simpa [UScalar.ofNatCore_val_eq] using hpfEv

end Layered.Nbe.Physical
