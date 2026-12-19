import Layered.Nbe.Physical.SlotShapes
import Layered.Nbe.Physical.PureHelpers
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L015_0
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesB

/-!
# Batch B Group 3: Sort-Level, Type-Level, and Prop-Test Step Theorems (`SortProp`)

Proves the `Proof.Core` step theorems for the 9 sort/level/is_prop_type components:
- `sort_level_step`, `value_sort_level_step`, `source_sort_level_step`
- `type_level_inner_closure_step`, `type_level_closure_step`, `type_level_step`
- `is_prop_type_inner_closure_step`, `is_prop_type_closure_step`, `is_prop_type_step`
  (wiring `Inv.setProps` for both `true` and `false` polarities)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem pi_shape {R v a d env body} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.Pi d env body)) : IsPi a := by
  cases reading <;> first | trivial | simp_all

private theorem lam_type_shape {R v a d env body} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.LamType d env body)) : IsPi a := by
  cases reading <;> first | trivial | simp_all

/-- Batch B step theorem for `nbe.Engine.sort_level` on `Proof.Core`. -/
theorem sort_level_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    SortLevelSpec W (Proof.Core.sort_level (Proof.Core.body fs)) := by
  rw [Proof.Core.sort_level.eq_body]
  intro G Δ en en' t a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.sort_level.body] at h
  obtain ⟨⟨r0, self1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhOut⟩ := hc.whnf hinv hread hbel hallow hwh
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨b, hvalR, _, _, hwhEv⟩ := hwhOut
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | «Sort» l =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨_, rfl, hl⟩ := hvalR.sort_shape hsv
      exact ⟨G1, hp1, _, hl, hwhEv⟩
    | _ =>
      obtain ⟨⟨f, en2⟩, hf, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1.trans (EnginePost.of_fail_str hp1.inv hf), FailureIn.of_plain (fail_str_plain hf)⟩

/-- `take_error_if_msg` leaves the engine as it is or clears its pending failure. -/
private theorem take_error_if_msg_spec {W G Δ} {en en' : nbe.Engine} {msg : Str}
    {o : Option (error_ast.Error error.Diagnostic)}
    (hinv : Inv W G Δ en) (h : nbe.Engine.take_error_if_msg en msg = ok (o, en')) :
    EnginePost W G Δ en en' G ∧ (en' = en ∨ en' = { en with failure := none }) := by
  have hcase : en' = en ∨ en' = { en with failure := none } := by
    unfold nbe.Engine.take_error_if_msg at h
    obtain ⟨o0, ho0, h⟩ := bind_eq_ok h
    unfold core.option.Option.as_ref at ho0
    cases Result.ok_injective ho0
    split at h
    · exact .inl (Prod.mk.inj (Result.ok_injective h)).2.symm
    · split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨b, _, h⟩ := bind_eq_ok h
        split at h
        · unfold core.option.Option.take at h
          simp only [uncurry] at h
          split at h
          · exact .inr (Prod.mk.inj (Result.ok_injective h)).2.symm
          · split at h <;> exact .inr (Prod.mk.inj (Result.ok_injective h)).2.symm
        · exact .inl (Prod.mk.inj (Result.ok_injective h)).2.symm
      · exact .inl (Prod.mk.inj (Result.ok_injective h)).2.symm
  refine ⟨?_, hcase⟩
  rcases hcase with rfl | rfl
  · exact EnginePost.refl hinv
  · exact EnginePost.of_failure hinv

/-- Batch B step theorem for `nbe.Engine.value_sort_level` on `Proof.Core`. -/
theorem value_sort_level_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ValueSortLevelSpec W (Proof.Core.value_sort_level (Proof.Core.body fs)) := by
  rw [Proof.Core.value_sort_level.eq_body]
  intro G Δ en en' ty source a r hinv hread hbel hallow hsrcV h
  core_opaque dsimp only [Proof.Core.value_sort_level.body] at h
  obtain ⟨⟨r0, self1⟩, hsl, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hslOut⟩ := hc.sort_level hinv hread hbel hallow hsl
  cases r0 with
  | Ok l =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hslOut⟩
  | Err f =>
    obtain ⟨⟨o, self2⟩, htk, h⟩ := bind_eq_ok h
    obtain ⟨hp2, hcase⟩ := take_error_if_msg_spec hp1.inv htk
    have hp12 := hp1.trans hp2
    dsimp only [uncurry] at h
    split at h
    · obtain ⟨⟨f1, self3⟩, hvte, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp12.trans (value_type_expected_spec hp12.inv hvte),
        value_type_expected_failureIn W (ValAt.post hp12 hsrcV) hvte⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rcases hcase with rfl | rfl
      · exact ⟨G1, hp12, hslOut⟩
      · exact ⟨G1, hp12, fun _ hf => by cases hf⟩

/-- Batch B step theorem for `nbe.Engine.source_sort_level` on `Proof.Core`. -/
theorem source_sort_level_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    SourceSortLevelSpec W (Proof.Core.source_sort_level (Proof.Core.body fs)) := by
  rw [Proof.Core.source_sort_level.eq_body]
  intro G Δ en en' t env1 source a r hinv hread hbel hallow henvV hnode h
  core_opaque dsimp only [Proof.Core.source_sort_level.body] at h
  obtain ⟨⟨r0, self1⟩, hsl, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hslOut⟩ := hc.sort_level hinv hread hbel hallow hsl
  cases r0 with
  | Ok l =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hslOut⟩
  | Err f =>
    obtain ⟨⟨o, self2⟩, htk, h⟩ := bind_eq_ok h
    obtain ⟨hp2, hcase⟩ := take_error_if_msg_spec hp1.inv htk
    have hp12 := hp1.trans hp2
    dsimp only [uncurry] at h
    split at h
    · obtain ⟨⟨f1, self3⟩, hdiag, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp12.trans (EnginePost.of_diagnostic hp12.inv hdiag), diagnostic_failureOK (by
        simp only [KindAt, ExprAt]
        exact ⟨EnvAt.post hp12 henvV, hnode⟩) hdiag⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rcases hcase with rfl | rfl
      · exact ⟨G1, hp12, hslOut⟩
      · exact ⟨G1, hp12, fun _ hf => by cases hf⟩

/-- Batch B step theorem for `nbe.Engine.type_level.closure.closure'` on `Proof.Core`. -/
theorem type_level_inner_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TypeLevelInnerClosureSpec W
      (Proof.Core.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.eq_body]
  intro G Δ en en' c x P vx r hinv hcR hpi hxR hPBel hxBel hallowC hallowX h
  core_opaque dsimp only [Proof.Core.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.body] at h
  obtain ⟨⟨r0, en1⟩, hinst, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hinstOut⟩ := hc.instantiate hinv hcR hpi hxR hPBel hxBel hallowC hallowX hinst
  cases r0 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨B, hBR, hscB, huB, hevInst⟩ := hinstOut
    have hallowCX : ((G.handles.val c).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowC hallowX).1
    obtain ⟨G2, hp2, htlOut⟩ := hc.type_level hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hPBel, hxBel⟩) (huB Δ hallowCX) h
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok l =>
      obtain ⟨u, hl, hevLv⟩ := htlOut
      exact ⟨B, u, Evidence.mono_locals hp2.ghost.locals hevInst, hl,
        fun Δ' hcur hΔ' => hevLv Δ' hcur (huB Δ' hΔ')⟩

private theorem type_level_pi_branch {W G G1 Δ} {en en1 en' : nbe.Engine}
    {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {ty val : nbe.V} {a P : CVal} {r : core.result.Result U32 nbe.Fail}
    (hp1 : EnginePost W G Δ en en1 G1)
    (hvalR : ReadsVal (EngineRd en1) val P)
    (hpi : IsPi P)
    (hPBel : P.Below en1.d.val)
    (hallowTy : (G.handles.val ty).Allows Δ)
    (huVal : UsableBy (G.handles.val ty) (G1.handles.val val))
    (hwhEv : Evidence W G1.locals (G.handles.val ty) (.whnf a P))
    (h : (do
      let (r1, en2) ← Proof.Core.lam_domain fs en1 val
      match r1 with
      | core.result.Result.Ok val1 =>
        let (r2, en3) ← Proof.Core.type_level fs en2 val1
        match r2 with
        | core.result.Result.Ok val2 =>
          let (r3, en4) ← nbe.Engine.under
            ({ call_once := Proof.Core.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once fs } :
              core.ops.function.FnOnce nbe.Engine.type_level.closure.closure' (nbe.Engine × nbe.V)
                ((core.result.Result U32 nbe.Fail) × nbe.Engine)) en3 val1 val
          match r3 with
          | core.result.Result.Ok val3 =>
            let (i, u) ← term.Universes.imax en4.s.u val2 val3
            ok (core.result.Result.Ok i, { en4 with s := { en4.s with u } })
          | core.result.Result.Err _ => ok (r3, en4)
        | core.result.Result.Err _ => ok (r2, en3)
      | core.result.Result.Err e => ok (core.result.Result.Err e, en2)) = ok (r, en')) :
    TypeLevelResult W G Δ en en' ty a r := by
  obtain ⟨⟨r1, en2⟩, hdom, h⟩ := bind_eq_ok h
  obtain ⟨G2, hp2, hdomOut⟩ := hc.lam_domain hp1.inv hvalR (.inr hpi) hPBel (huVal Δ hallowTy) hdom
  have hp12 := hp1.trans hp2
  cases r1 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G2, hp12, (by receipt)⟩
  | Ok val1 =>
    obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
    have hDBel2 : D.Below en2.d.val := hp2.sameD ▸ hscD en1.d.val hPBel
    have huVal1 : UsableBy (G.handles.val ty) (G2.handles.val val1) := huD.trans huVal
    obtain ⟨⟨r2, en3⟩, htl1, h⟩ := bind_eq_ok h
    obtain ⟨G3, hp3, htl1Out⟩ := hc.type_level hp2.inv hDR hDBel2 (huVal1 Δ hallowTy) htl1
    have hp13 := hp12.trans hp3
    cases r2 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G3, hp13, (by receipt)⟩
    | Ok val2 =>
      obtain ⟨u1, hl1, hevLv1⟩ := htl1Out
      obtain ⟨⟨r3, en4⟩, hunder, h⟩ := bind_eq_ok h
      have hdomV : ValAt G2 Δ (EngineRd en2) en2.d val1 := ⟨D, hDR, hDBel2, huVal1 Δ hallowTy⟩
      obtain ⟨G4, en3', x, d1, r0, en3'', hpU1, hxR, hGx, hd1Val, hinv3d, hcall, hfinish⟩ :=
        under_spec hp3.inv (hDR.mono hp3.ext) hunder
      have hPBel3 : P.Below en3.d.val := hp3.sameD ▸ hp2.sameD ▸ hPBel
      have hDBel3 : D.Below en3.d.val := hp3.sameD ▸ hDBel2
      have hvalR4 : ReadsVal (EngineRd { en3' with d := d1 }) val P :=
        hvalR.mono ((hp2.ext.trans hp3.ext).trans hpU1.ext)
      have hxR4 : ReadsVal (EngineRd { en3' with d := d1 }) x (.rigidVar en3.d.val D) := hxR
      have hvalOrig4 : G4.handles.val val = G1.handles.val val :=
        ((hp2.ghost.trans hp3.ghost hp2.ext).trans hpU1.ghost (hp2.ext.trans hp3.ext)).valOrigin hvalR
      have hval1Orig3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hDR
      have hxOrig4 : G4.handles.val x = G2.handles.val val1 := hGx.trans hval1Orig3
      have hallowVal4 : (G4.handles.val val).Allows Δ := hvalOrig4.symm ▸ huVal Δ hallowTy
      have hallowX4 : (G4.handles.val x).Allows Δ := hxOrig4.symm ▸ huVal1 Δ hallowTy
      obtain ⟨G5, hp5, hccOut⟩ := hc.type_level_cc hinv3d hvalR4 hpi hxR4
        (by change P.Below d1.val; rw [hd1Val]; exact CVal.Below.mono (Nat.le_succ _) hPBel3)
        (by change (CVal.rigidVar en3.d.val D).Below d1.val; rw [hd1Val]; exact CVal.Below.rigidVar hDBel3)
        hallowVal4 hallowX4 hcall
      obtain ⟨hp35, hRdEq, hr0Match⟩ := hfinish G5 hp5
      have hp15 := hp13.trans hp35
      cases r0 with
      | Err e0 =>
        obtain ⟨e', rfl, hbf⟩ := hr0Match
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hdom5 : ValAt G5 Δ (EngineRd en3'') en3.d val1 := by
          have h4 := ValAt.post hpU1 (ValAt.post hp3 hdomV)
          rw [hpU1.sameD] at h4
          exact ValAt.mono hp5.ext hp5.ghost h4
        exact ⟨G5, hp15, binder_failure_failureIn (en := { en3'' with d := en3.d }) (u0 := ())
          (FailureIn.of_rd_failure (en := en3'') (u := ()) (u' := ()) rfl rfl hccOut) hdom5 hbf⟩
      | Ok val3 =>
        subst hr0Match
        obtain ⟨B, u2, hevInst, hl2, hevLv2⟩ := hccOut
        obtain ⟨⟨l', u'⟩, himax, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hl1_5 : (EngineRd en4).LvlReads val2 u1 := hp35.ext.lvl hl1
        have hl2_5 : (EngineRd en4).LvlReads val3 u2 := hRdEq ▸ hl2
        obtain ⟨hpImax, hlImax⟩ := Inv.of_univ_imax hp35.inv hl1_5 hl2_5 himax
        have hjoinRef : ((G4.handles.val val).join (G4.handles.val x)).Refines (G.handles.val ty) := by
          intro Δ' hΔ'
          rw [hvalOrig4, hxOrig4]
          exact (LocalOrigin.join_allows_refines (huVal Δ' hΔ') (huVal1 Δ' hΔ')).1
        have hp25 : GhostExtends G2 G5 (EngineRd en2) := hp3.ghost.trans hp35.ghost hp3.ext
        have hp15g : GhostExtends G1 G5 (EngineRd en1) := hp2.ghost.trans hp25 hp2.ext
        refine ⟨G5, hp15.trans hpImax, u1.imax u2, hlImax, fun Δ' hcur hΔ' => ?_⟩
        exact .levelPi
          (Evidence.mono_locals hp15g.locals hwhEv Δ' hcur hΔ')
          hpi
          (Evidence.mono_locals hp25.locals hevDom Δ' hcur (huVal Δ' hΔ'))
          (Evidence.mono_locals hp35.ghost.locals hevLv1 Δ' hcur (huVal1 Δ' hΔ'))
          hPBel3 hDBel3
          (hevInst Δ' hcur (hjoinRef Δ' hΔ'))
          (hevLv2 Δ' hcur (hjoinRef Δ' hΔ'))

/-- Batch B step theorem for `nbe.Engine.type_level.closure` on `Proof.Core`. -/
theorem type_level_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TypeLevelClosureSpec W
      (Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.eq_body]
  intro G Δ en en' ty a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.body] at h
  obtain ⟨⟨r0, en1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhOut⟩ := hc.whnf hinv hread hbel hallow hwh
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨b, hvalR, hscB, huVal, hwhEv⟩ := hwhOut
    have hBBel1 : b.Below en1.d.val := hp1.sameD ▸ hscB en.d.val hbel
    have hvalV : ValAt G1 Δ (EngineRd en1) en1.d val := ⟨b, hvalR, hBBel1, huVal Δ hallow⟩
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | Neutral _ _ =>
      obtain ⟨_, _, rfl⟩ := hvalR.neutral_shape hsv
      obtain ⟨⟨r1, en2⟩, hvt, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hvtOut⟩ := hc.value_type hp1.inv hvalR hBBel1
        (huVal Δ hallow) hvt
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
        obtain ⟨S, hSR, hscS, huS, hevVt⟩ := hvtOut
        have huVal1 : UsableBy (G.handles.val ty) (G2.handles.val val1) := huS.trans huVal
        obtain ⟨G3, hp3, hvslOut⟩ := hc.value_sort_level hp2.inv hSR
          (hp2.sameD ▸ hscS en1.d.val hBBel1) (huVal1 Δ hallow) (ValAt.post hp2 hvalV) h
        have hp13 := hp12.trans hp3
        refine ⟨G3, hp13, ?_⟩
        cases r with
        | Err _ => receipt
        | Ok l =>
          obtain ⟨u, hl, hevWs⟩ := hvslOut
          have hp13g : GhostExtends G1 G3 (EngineRd en1) := hp2.ghost.trans hp3.ghost hp2.ext
          exact ⟨u, hl, fun Δ' hcur hΔ' =>
            .levelNeutral
              (Evidence.mono_locals hp13g.locals hwhEv Δ' hcur hΔ')
              (Evidence.mono_locals hp3.ghost.locals hevVt Δ' hcur (huVal Δ' hΔ'))
              (hevWs Δ' hcur (huVal1 Δ' hΔ'))⟩
    | Pi _ _ _ =>
      have hpi := pi_shape hvalR hsv
      exact type_level_pi_branch hc hp1 hvalR hpi hBBel1 hallow huVal hwhEv h
    | LamType _ _ _ =>
      have hpi := lam_type_shape hvalR hsv
      exact type_level_pi_branch hc hp1 hvalR hpi hBBel1 hallow huVal hwhEv h
    | «Sort» l =>
      obtain ⟨_, rfl, hl⟩ := hvalR.sort_shape hsv
      obtain ⟨⟨i, u'⟩, hsucc, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hp2, hl'⟩ := Inv.of_univ_succ hp1.inv hl hsucc
      exact ⟨G1, hp1.trans hp2, _, hl', fun Δ' hcur hΔ' => .levelSort (hwhEv Δ' hcur hΔ')⟩
    | _ =>
      obtain ⟨⟨f, en2⟩, hvte, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1.trans (value_type_expected_spec hp1.inv hvte), value_type_expected_failureIn W hvalV hvte⟩

/-- Batch B step theorem for `nbe.Engine.type_level` on `Proof.Core`. -/
theorem type_level_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TypeLevelSpec W (Proof.Core.type_level (Proof.Core.body fs)) := by
  rw [Proof.Core.type_level.eq_body]
  intro G Δ en en' ty a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.type_level.body] at h
  rcases guarded_spec hinv h with ⟨rfl, hp, hfi⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
  · exact ⟨G, hp, hfi⟩
  · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    obtain ⟨G2, hpB, hcallOut⟩ := hc.type_level_c hinv1 hread hbel hallow hcall
    have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
      hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
    refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok l => exact hcallOut

/-- Batch B step theorem for `nbe.Engine.is_prop_type.closure.closure'` on `Proof.Core`. -/
theorem is_prop_type_inner_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    IsPropTypeInnerClosureSpec W
      (Proof.Core.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.eq_body]
  intro G Δ en en' c x P vx r hinv hcR hpi hxR hPBel hxBel hallowC hallowX h
  core_opaque dsimp only [Proof.Core.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.body] at h
  obtain ⟨⟨r0, en1⟩, hinst, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hinstOut⟩ := hc.instantiate hinv hcR hpi hxR hPBel hxBel hallowC hallowX hinst
  cases r0 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨B, hBR, hscB, huB, hevInst⟩ := hinstOut
    have hallowCX : ((G.handles.val c).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowC hallowX).1
    obtain ⟨G2, hp2, hipOut⟩ := hc.is_prop_type hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hPBel, hxBel⟩) (huB Δ hallowCX) h
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok b =>
      exact ⟨B, Evidence.mono_locals hp2.ghost.locals hevInst,
        fun Δ' hcur hΔ' => hipOut Δ' hcur (huB Δ' hΔ')⟩

private theorem is_prop_pi_branch {W G Δ} {en en' : nbe.Engine}
    {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {c : nbe.V} {P : CVal} {r : core.result.Result Bool nbe.Fail}
    (hinv : Inv W G Δ en)
    (hcR : ReadsVal (EngineRd en) c P)
    (hpi : IsPi P)
    (hPBel : P.Below en.d.val)
    (hallowC : (G.handles.val c).Allows Δ)
    (h : (do
      let (r0, en1) ← Proof.Core.lam_domain fs en c
      match r0 with
      | core.result.Result.Ok val =>
        nbe.Engine.under
          ({ call_once := Proof.Core.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once fs } :
            core.ops.function.FnOnce nbe.Engine.is_prop_type.closure.closure' (nbe.Engine × nbe.V)
              ((core.result.Result Bool nbe.Fail) × nbe.Engine)) en1 val c
      | core.result.Result.Err e => ok (core.result.Result.Err e, en1)) = ok (r, en')) :
    IsPropResult W G Δ en en' c P r := by
  obtain ⟨⟨r0, en1⟩, hdom, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hdomOut⟩ := hc.lam_domain hinv hcR (.inr hpi) hPBel hallowC hdom
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
    have hPBel1 : P.Below en1.d.val := hp1.sameD ▸ hPBel
    have hDBel1 : D.Below en1.d.val := hp1.sameD ▸ hscD en.d.val hPBel
    have hdomV : ValAt G1 Δ (EngineRd en1) en1.d val := ⟨D, hDR, hDBel1, huD Δ hallowC⟩
    obtain ⟨G2, en1', x, d1, r1, en1'', hpU1, hxR, hGx, hd1Val, hinv1d, hcall, hfinish⟩ :=
      under_spec hp1.inv hDR h
    have hcR2 : ReadsVal (EngineRd { en1' with d := d1 }) c P := hcR.mono (hp1.ext.trans hpU1.ext)
    have hxR2 : ReadsVal (EngineRd { en1' with d := d1 }) x (.rigidVar en1.d.val D) := hxR
    have hcOrig2 : G2.handles.val c = G.handles.val c :=
      (hp1.ghost.trans hpU1.ghost hp1.ext).valOrigin hcR
    have hallowC2 : (G2.handles.val c).Allows Δ := hcOrig2.symm ▸ hallowC
    have hallowX2 : (G2.handles.val x).Allows Δ := hGx.symm ▸ huD Δ hallowC
    obtain ⟨G3, hp3, hccOut⟩ := hc.is_prop_type_cc hinv1d hcR2 hpi hxR2
      (by change P.Below d1.val; rw [hd1Val]; exact CVal.Below.mono (Nat.le_succ _) hPBel1)
      (by change (CVal.rigidVar en1.d.val D).Below d1.val; rw [hd1Val]; exact CVal.Below.rigidVar hDBel1)
      hallowC2 hallowX2 hcall
    obtain ⟨hp13, _, hr1Match⟩ := hfinish G3 hp3
    have hp03 := hp1.trans hp13
    cases r1 with
    | Err e1 =>
      obtain ⟨e', rfl, hbf⟩ := hr1Match
      have hdom3 : ValAt G3 Δ (EngineRd en1'') en1.d val := by
        have h2 := ValAt.post hpU1 hdomV
        rw [hpU1.sameD] at h2
        exact ValAt.mono hp3.ext hp3.ghost h2
      exact ⟨G3, hp03, binder_failure_failureIn (en := { en1'' with d := en1.d }) (u0 := ())
        (FailureIn.of_rd_failure (en := en1'') (u := ()) (u' := ()) rfl rfl hccOut) hdom3 hbf⟩
    | Ok b =>
      subst hr1Match
      obtain ⟨B, hevInst, hevProp⟩ := hccOut
      have hjoinRef : ((G2.handles.val c).join (G2.handles.val x)).Refines (G.handles.val c) := by
        intro Δ' hΔ'
        rw [hcOrig2, hGx]
        exact (LocalOrigin.join_allows_refines hΔ' (huD Δ' hΔ')).1
      refine ⟨G3, hp03, fun Δ' hcur hΔ' => ?_⟩
      exact .propPi .whnfRefl hpi
        (Evidence.mono_locals hp13.ghost.locals hevDom Δ' hcur hΔ')
        hPBel1 hDBel1
        (hevInst Δ' hcur (hjoinRef Δ' hΔ'))
        (hevProp Δ' hcur (hjoinRef Δ' hΔ'))

/-- Batch B step theorem for `nbe.Engine.is_prop_type.closure` on `Proof.Core`. -/
theorem is_prop_type_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    IsPropTypeClosureSpec W
      (Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.eq_body]
  intro G Δ en en' c a r hinv hcR hbel hallow h
  core_opaque dsimp only [Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.body] at h
  have hcV : ValAt G Δ (EngineRd en) en.d c := ⟨a, hcR, hbel, hallow⟩
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Neutral _ _ =>
    obtain ⟨_, _, rfl⟩ := hcR.neutral_shape hsv
    obtain ⟨⟨r0, en1⟩, hvt, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv hcR hbel hallow hvt
    cases r0 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨S, hSR, hscS, huS, hevVt⟩ := hvtOut
      obtain ⟨⟨r1, en2⟩, hvsl, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hvslOut⟩ := hc.value_sort_level hp1.inv hSR
        (hp1.sameD ▸ hscS en.d.val hbel) (huS Δ hallow) (ValAt.post hp1 hcV) hvsl
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
        obtain ⟨l, hl, hevWs⟩ := hvslOut
        obtain ⟨⟨b, en3⟩, hleq, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hzero : (EngineRd en2).LvlReads 0#u32 Lvl.zero := LvlEval.zero_of_wf hp2.inv.levels
        obtain ⟨hp3, hsound, hzeroComp⟩ := Inv.of_level_eq hp2.inv hl hzero hleq
        refine ⟨G2, hp12.trans hp3, fun Δ' hcur hΔ' => ?_⟩
        cases b with
        | true =>
          exact .propYes .whnfRefl
            (Evidence.mono_locals hp2.ghost.locals hevVt Δ' hcur hΔ')
            (hevWs Δ' hcur (huS Δ' hΔ'))
            (hsound rfl)
        | false =>
          exact .propNo .whnfRefl
            (Evidence.mono_locals hp2.ghost.locals hevVt Δ' hcur hΔ')
            (hevWs Δ' hcur (huS Δ' hΔ'))
            (hzeroComp rfl (.inr rfl))
  | Pi _ _ _ =>
    have hpi := pi_shape hcR hsv
    exact is_prop_pi_branch hc hinv hcR hpi hbel hallow h
  | LamType _ _ _ =>
    have hpi := lam_type_shape hcR hsv
    exact is_prop_pi_branch hc hinv hcR hpi hbel hallow h
  | «Sort» _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨_, rfl, -⟩ := hcR.sort_shape hsv
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .propSort .whnfRefl⟩
  | _ =>
    obtain ⟨⟨f, en1⟩, hvte, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, value_type_expected_spec hinv hvte, value_type_expected_failureIn W hcV hvte⟩

/-- Batch B step theorem for `nbe.Engine.is_prop_type` on `Proof.Core`:
caches both `true` and `false` polarities into `s.props` via `Inv.setProps` and lifts
`isProp` back across the initial `whnf` via `Derives.isProp_of_whnf`. -/
theorem is_prop_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    IsPropTypeSpec W (Proof.Core.is_prop_type (Proof.Core.body fs)) := by
  rw [Proof.Core.is_prop_type.eq_body]
  intro G Δ en en' ty a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.is_prop_type.body] at h
  obtain ⟨⟨r0, self1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhOut⟩ := hc.whnf hinv hread hbel hallow hwh
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨b, hvalR, hscB, huVal, hwhEv⟩ := hwhOut
    have hvalV : ValAt G1 Δ (EngineRd self1) self1.d val := ⟨b, hvalR, hp1.sameD ▸ hscB en.d.val hbel, huVal Δ hallow⟩
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | some r1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨b0, hb0, hevProp⟩ := hp1.inv.cache.props val r1 (hashmap_get_mem_v ho)
      have hbEq : b0 = b := Reads.functional hb0 hvalR
      subst hbEq
      exact ⟨G1, hp1, fun Δ' hcur hΔ' =>
        Derives.isProp_of_whnf (hwhEv Δ' hcur hΔ') (hevProp Δ' hcur (huVal Δ' hΔ'))⟩
    | none =>
      obtain ⟨⟨r1, self2⟩, hguard, h⟩ := bind_eq_ok h
      have hres : IsPropResult W G1 Δ self1 self2 val b r1 := by
        rcases guarded_spec hp1.inv hguard with ⟨rfl, hp, hfi⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
        · exact ⟨G1, hp, hfi⟩
        · have hpA : EnginePost W G1 Δ self1 { self1 with depth := d1 } G1 :=
            hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
          obtain ⟨G2, hpB, hcallOut⟩ := hc.is_prop_type_c hinv1 hvalR
            (hp1.sameD ▸ hscB en.d.val hbel) (huVal Δ hallow) hcall
          have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
            hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
          refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
          cases r1 with
          | Err _ => receipt
          | Ok res => exact hcallOut
      obtain ⟨G2, hp2, hok2⟩ := hres
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hvalOrig2 : G2.handles.val val = G1.handles.val val := hp2.ghost.valOrigin hvalR
        have hp3 := Inv.setProps hp2.inv (hashmap_insert_mem_v hins)
          (hvalR.mono hp2.ext) (hvalOrig2.symm ▸ hok2)
        exact ⟨G2, hp12.trans hp3, fun Δ' hcur hΔ' =>
          Derives.isProp_of_whnf
            (Evidence.mono_locals hp2.ghost.locals hwhEv Δ' hcur hΔ')
            (hok2 Δ' hcur (huVal Δ' hΔ'))⟩


/-! ### Twin replays of all 9 `SortProp` members -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private noncomputable abbrev sortLevelMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.sort_level.member
private noncomputable abbrev valueSortLevelMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.value_sort_level.member
private noncomputable abbrev sourceSortLevelMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.source_sort_level.member
private noncomputable abbrev typeLevelCCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member
private noncomputable abbrev typeLevelCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member
private noncomputable abbrev typeLevelMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.member
private noncomputable abbrev isPropTypeCCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member
private noncomputable abbrev isPropTypeCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member
private noncomputable abbrev isPropTypeMember := Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.member

theorem sort_level_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      SortLevelSpec W (fun en t =>
        atCursor (fun x => (sortLevelMember x).evalWith cc (sortLevelMember x).entry) q (en, t)) := by
  intro q hleg G Δ en en' t a r hinv hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [sortLevelMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.sort_level.member.eq_body] at h
  obtain ⟨⟨r0, self1⟩, _, hwhT, h⟩ := bind_call_ok h
  obtain ⟨G1, hp1, hwhOut⟩ := hWhnf q hleg hinv hread hbel hallow (atCursor_of hwhT)
  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨b, hvalR, _, _, hwhEv⟩ := hwhOut
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    cases v1 with
    | «Sort» l =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨_, rfl, hl⟩ := hvalR.sort_shape hsv
      exact ⟨G1, hp1, _, hl, hwhEv⟩
    | _ =>
      obtain ⟨⟨f, en2⟩, hf, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1.trans (EnginePost.of_fail_str hp1.inv hf), FailureIn.of_plain (fail_str_plain hf)⟩

theorem value_sort_level_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      SortLevelSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.sort_level.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ValueSortLevelSpec W (fun en ty source =>
        atCursor (fun x => (valueSortLevelMember x).evalWith cc (valueSortLevelMember x).entry) q (en, ty, source)) := by
  intro q hleg G Δ en en' ty source a r hinv hread hbel hallow hsrcV h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [valueSortLevelMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.value_sort_level.member.eq_body] at h
  obtain ⟨⟨r0, self1⟩, _, hslT, h⟩ := bind_call_ok h
  obtain ⟨G1, hp1, hslOut⟩ := hSortLevel q hleg hinv hread hbel hallow (atCursor_of hslT)
  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
  cases r0 with
  | Ok l =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hslOut⟩
  | Err f =>
    obtain ⟨⟨o, self2⟩, htk, h⟩ := bind_eq_ok h
    obtain ⟨hp2, hcase⟩ := take_error_if_msg_spec hp1.inv htk
    have hp12 := hp1.trans hp2
    dsimp only [uncurry] at h
    split at h
    · obtain ⟨⟨f1, self3⟩, hvte, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp12.trans (value_type_expected_spec hp12.inv hvte),
        value_type_expected_failureIn W (ValAt.post hp12 hsrcV) hvte⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rcases hcase with rfl | rfl
      · exact ⟨G1, hp12, hslOut⟩
      · exact ⟨G1, hp12, fun _ hf => by cases hf⟩

theorem source_sort_level_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      SortLevelSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.sort_level.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      SourceSortLevelSpec W (fun en t env1 source =>
        atCursor (fun x => (sourceSortLevelMember x).evalWith cc (sourceSortLevelMember x).entry) q (en, t, env1, source)) := by
  intro q hleg G Δ en en' t env1 source a r hinv hread hbel hallow henvV hnode h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [sourceSortLevelMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.source_sort_level.member.eq_body] at h
  obtain ⟨⟨r0, self1⟩, _, hslT, h⟩ := bind_call_ok h
  obtain ⟨G1, hp1, hslOut⟩ := hSortLevel q hleg hinv hread hbel hallow (atCursor_of hslT)
  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
  cases r0 with
  | Ok l =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hslOut⟩
  | Err f =>
    obtain ⟨⟨o, self2⟩, htk, h⟩ := bind_eq_ok h
    obtain ⟨hp2, hcase⟩ := take_error_if_msg_spec hp1.inv htk
    have hp12 := hp1.trans hp2
    dsimp only [uncurry] at h
    split at h
    · obtain ⟨⟨f1, self3⟩, hdiag, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp12.trans (EnginePost.of_diagnostic hp12.inv hdiag), diagnostic_failureOK (by
        simp only [KindAt, ExprAt]
        exact ⟨EnvAt.post hp12 henvV, hnode⟩) hdiag⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rcases hcase with rfl | rfl
      · exact ⟨G1, hp12, hslOut⟩
      · exact ⟨G1, hp12, fun _ hf => by cases hf⟩

theorem type_level_inner_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hInst : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (x1, x2, x3)))
    (hTypeLevel : ∀ q, AllReplies (LegalReply cl own) q →
      TypeLevelSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      TypeLevelInnerClosureSpec W (fun c p =>
        atCursor (fun x => (typeLevelCCMember x).evalWith cc (typeLevelCCMember x).entry) q (c, p.1, p.2)) := by
  intro q hleg G Δ en en' c x P vx r hinv hcR hpi hxR hPBel hxBel hallowC hallowX h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [typeLevelCCMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member.eq_body] at h
  obtain ⟨⟨r0, en1⟩, q1, hinstT, h⟩ := bind_call_ok h
  have hleg1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinstT; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hinstOut⟩ := hInst q hleg hinv hcR hpi hxR hPBel hxBel hallowC hallowX (atCursor_of hinstT)
  cases r0 with
  | Err e1 =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    dsimp only at h
    obtain ⟨B, hBR, hscB, huB, hevInst⟩ := hinstOut
    have hallowCX : ((G.handles.val c).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowC hallowX).1
    obtain ⟨G2, hp2, htlOut⟩ := hTypeLevel q1 hleg1 hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hPBel, hxBel⟩) (huB Δ hallowCX) (atCursor_of (MBody.evalWith_call_ok h))
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok l =>
      obtain ⟨u, hl, hevLv⟩ := htlOut
      exact ⟨B, u, Evidence.mono_locals hp2.ghost.locals hevInst, hl,
        fun Δ' hcur hΔ' => hevLv Δ' hcur (huB Δ' hΔ')⟩

private theorem type_level_pi_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hLamDom : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (x1, x2)))
    (hTypeLevel : ∀ q, AllReplies (LegalReply cl own) q →
      TypeLevelSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.index) q (x1, x2)))
    (hTypeCC : ∀ q, AllReplies (LegalReply cl own) q →
      TypeLevelInnerClosureSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) q (x1, x2.1, x2.2)))
    (hImax : ∀ {G Δ} {en : nbe.Engine} {a b : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).eval
          (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → term.Universes.imax en.s.u a b = ok out) :
    ∀ {G G1 Δ} {en en1 en' : nbe.Engine} {ty val : nbe.V} {a b : CVal} {r : core.result.Result U32 nbe.Fail}
      {q1 rest : Cursor pureSignature}, AllReplies (LegalReply cl own) q1 →
      EnginePost W G Δ en en1 G1 → ReadsVal (EngineRd en1) val b → b.Below en1.d.val →
      (G.handles.val ty).Allows Δ → UsableBy (G.handles.val ty) (G1.handles.val val) →
      Evidence W G1.locals (G.handles.val ty) (.whnf a b) →
      let piBody : MBody pureSignature _
          Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
          Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out _ :=
        (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index (en1, val)).bind fun a =>
            core.result.Result.casesOn a.1
              (fun a_7 => (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.index (a.2, a_7)).bind fun a =>
                core.result.Result.casesOn a.1
                  (fun a_8 =>
                    ((MBody.lift (a.2.fresh a.2.d a_7)).bind fun p =>
                      (MBody.lift (lift (p.2.d.wrapping_add 1#u32))).bind fun d1 =>
                      (MBody.call (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In) (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out) Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index
                        (val, { p.2 with d := d1 }, p.1)).bind fun q0 =>
                      MBody.lift (do
                        let d2 ← lift (q0.2.d.wrapping_sub 1#u32)
                        let b0 ← core.result.Result.is_err q0.1
                        if b0 = true then do
                          let (_, self3) ← nbe.diagnostic.Engine.binder_failure { q0.2 with d := d2 } a_7
                          ok (q0.1, self3)
                        else ok (q0.1, { q0.2 with d := d2 }))).bind fun a =>
                    core.result.Result.casesOn a.1
                      (fun a_9 => (MBody.ofBody (Leap.Host.Twin.Body.Kernel.term.Universes.imax a.2.s.u a_8 a_9)).bind fun a_10 =>
                        MBody.lift (ok (core.result.Result.Ok a_10.1, { a.2 with s := { a.2.s with u := a_10.2 } })))
                      (fun a_9 => MBody.lift (ok (core.result.Result.Err a_9, a.2))))
                  (fun a_8 => MBody.lift (ok (core.result.Result.Err a_8, a.2))))
              (fun a_7 => MBody.lift (ok (core.result.Result.Err a_7, a.2)))
      IsPi b → piBody.evalWith cc piBody.entry q1 = ok ((r, en'), rest) →
      TypeLevelResult W G Δ en en' ty a r := by
  intro G G1 Δ en en1 en' ty val a b r q1 rest hleg1 hp1 hvalR hBBel1 hallow huVal hwhEv piBody hpi hb
  obtain ⟨⟨r1, en2⟩, q2, hdomT, hb⟩ := bind_call_ok hb
  have hleg2 : AllReplies (LegalReply cl own) q2 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hdomT; exact allReplies_suffix hleg1
  obtain ⟨G2, hp2, hdomOut⟩ := hLamDom q1 hleg1 hp1.inv hvalR (.inr hpi) hBBel1 (huVal Δ hallow) (atCursor_of hdomT)
  have hp12 := hp1.trans hp2
  cases r1 with
  | Err e =>
    dsimp only at hb
    obtain ⟨hb, -⟩ := MBody.evalWith_lift_ok hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
    exact ⟨G2, hp12, (by receipt)⟩
  | Ok val1 =>
    dsimp only at hb
    obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
    have hDBel2 : D.Below en2.d.val := hp2.sameD ▸ hscD en1.d.val hBBel1
    have huVal1 : UsableBy (G.handles.val ty) (G2.handles.val val1) := huD.trans huVal
    obtain ⟨⟨r2, en3⟩, q3, htl1T, hb⟩ := bind_call_ok hb
    have hleg3 : AllReplies (LegalReply cl own) q3 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ htl1T; exact allReplies_suffix hleg2
    obtain ⟨G3, hp3, htl1Out⟩ := hTypeLevel q2 hleg2 hp2.inv hDR hDBel2 (huVal1 Δ hallow) (atCursor_of htl1T)
    have hp13 := hp12.trans hp3
    cases r2 with
    | Err e =>
      dsimp only at hb
      obtain ⟨hb, -⟩ := MBody.evalWith_lift_ok hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
      exact ⟨G3, hp13, (by receipt)⟩
    | Ok val2 =>
      dsimp only at hb
      obtain ⟨u1, hl1, hevLv1⟩ := htl1Out
      obtain ⟨⟨r3, en4⟩, q4, hunder, hb⟩ := MBody.evalWith_bind_ok hb
      have hleg4 : AllReplies (LegalReply cl own) q4 := by
        obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hunder; exact allReplies_suffix hleg3
      have hdomV : ValAt G2 Δ (EngineRd en2) en2.d val1 := ⟨D, hDR, hDBel2, huVal1 Δ hallow⟩
      obtain ⟨G4, en3', x, d1, r0', en3'', _, hpU1, hxR, hGx, hd1Val, hinv3d, hcall, hfinish⟩ :=
        under_evalWith_spec (cc := cc) (call := fun e d x => MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index (val, { e with d := d }, x)) hp3.inv (hDR.mono hp3.ext) hunder
      have hPBel3 : b.Below en3.d.val := hp3.sameD ▸ hp2.sameD ▸ hBBel1
      have hDBel3 : D.Below en3.d.val := hp3.sameD ▸ hDBel2
      have hvalR4 : ReadsVal (EngineRd { en3' with d := d1 }) val b :=
        hvalR.mono ((hp2.ext.trans hp3.ext).trans hpU1.ext)
      have hxR4 : ReadsVal (EngineRd { en3' with d := d1 }) x (.rigidVar en3.d.val D) := hxR
      have hvalOrig4 : G4.handles.val val = G1.handles.val val :=
        ((hp2.ghost.trans hp3.ghost hp2.ext).trans hpU1.ghost (hp2.ext.trans hp3.ext)).valOrigin hvalR
      have hval1Orig3 : G3.handles.val val1 = G2.handles.val val1 := hp3.ghost.valOrigin hDR
      have hxOrig4 : G4.handles.val x = G2.handles.val val1 := hGx.trans hval1Orig3
      have hallowVal4 : (G4.handles.val val).Allows Δ := hvalOrig4.symm ▸ huVal Δ hallow
      have hallowX4 : (G4.handles.val x).Allows Δ := hxOrig4.symm ▸ huVal1 Δ hallow
      obtain ⟨G5, hp5, hccOut⟩ := hTypeCC q3 hleg3 hinv3d hvalR4 hpi hxR4
        (by change b.Below d1.val; rw [hd1Val]; exact CVal.Below.mono (Nat.le_succ _) hPBel3)
        (by change (CVal.rigidVar en3.d.val D).Below d1.val; rw [hd1Val]; exact CVal.Below.rigidVar hDBel3)
        hallowVal4 hallowX4 (atCursor_of (MBody.evalWith_call_ok hcall))
      obtain ⟨hp35, hRdEq, hr0Match⟩ := hfinish G5 hp5
      have hp15 := hp13.trans hp35
      cases r0' with
      | Err e0 =>
        obtain ⟨e', rfl, hbf⟩ := hr0Match
        dsimp only at hb
        obtain ⟨hb, -⟩ := MBody.evalWith_lift_ok hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
        have hdom5 : ValAt G5 Δ (EngineRd en3'') en3.d val1 := by
          have h4 := ValAt.post hpU1 (ValAt.post hp3 hdomV)
          rw [hpU1.sameD] at h4
          exact ValAt.mono hp5.ext hp5.ghost h4
        exact ⟨G5, hp15, binder_failure_failureIn (en := { en3'' with d := en3.d }) (u0 := ())
          (FailureIn.of_rd_failure (en := en3'') (u := ()) (u' := ()) rfl rfl hccOut) hdom5 hbf⟩
      | Ok val3 =>
        subst hr0Match
        dsimp only at hb
        obtain ⟨B, u2, hevInst, hl2, hevLv2⟩ := hccOut
        obtain ⟨⟨l', u'⟩, _, himaxT, hb⟩ := bind_body_ok hb
        have himax := hImax hp35.inv himaxT hleg4
        obtain ⟨hb, -⟩ := MBody.evalWith_lift_ok hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
        have hl1_5 : (EngineRd en4).LvlReads val2 u1 := hp35.ext.lvl hl1
        have hl2_5 : (EngineRd en4).LvlReads val3 u2 := hRdEq ▸ hl2
        obtain ⟨hpImax, hlImax⟩ := Inv.of_univ_imax hp35.inv hl1_5 hl2_5 himax
        have hjoinRef : ((G4.handles.val val).join (G4.handles.val x)).Refines (G.handles.val ty) := by
          intro Δ' hΔ'
          rw [hvalOrig4, hxOrig4]
          exact (LocalOrigin.join_allows_refines (huVal Δ' hΔ') (huVal1 Δ' hΔ')).1
        have hp25 : GhostExtends G2 G5 (EngineRd en2) := hp3.ghost.trans hp35.ghost hp3.ext
        have hp15g : GhostExtends G1 G5 (EngineRd en1) := hp2.ghost.trans hp25 hp2.ext
        refine ⟨G5, hp15.trans hpImax, u1.imax u2, hlImax, fun Δ' hcur hΔ' => ?_⟩
        exact .levelPi
          (Evidence.mono_locals hp15g.locals hwhEv Δ' hcur hΔ')
          hpi
          (Evidence.mono_locals hp25.locals hevDom Δ' hcur (huVal Δ' hΔ'))
          (Evidence.mono_locals hp35.ghost.locals hevLv1 Δ' hcur (huVal1 Δ' hΔ'))
          hPBel3 hDBel3
          (hevInst Δ' hcur (hjoinRef Δ' hΔ'))
          (hevLv2 Δ' hcur (hjoinRef Δ' hΔ'))

theorem type_level_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2)))
    (hValueType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (x1, x2)))
    (hValSort : ∀ q, AllReplies (LegalReply cl own) q →
      ValueSortLevelSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_sort_level.index) q (x1, x2, x3)))
    (hLamDom : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (x1, x2)))
    (hTypeLevel : ∀ q, AllReplies (LegalReply cl own) q →
      TypeLevelSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.index) q (x1, x2)))
    (hTypeCC : ∀ q, AllReplies (LegalReply cl own) q →
      TypeLevelInnerClosureSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) q (x1, x2.1, x2.2)))
    (hSucc : ∀ {G Δ} {en : nbe.Engine} {l : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.term.Universes.succ en.s.u l).eval
          (Leap.Host.Twin.Body.Kernel.term.Universes.succ en.s.u l).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → term.Universes.succ en.s.u l = ok out)
    (hImax : ∀ {G Δ} {en : nbe.Engine} {a b : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).eval
          (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u a b).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → term.Universes.imax en.s.u a b = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      TypeLevelClosureSpec W (fun c en =>
        atCursor (fun x => (typeLevelCMember x).evalWith cc (typeLevelCMember x).entry) q (c, en)) := by
  intro q hleg G Δ en en' ty a r hinv hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [typeLevelCMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member.eq_body] at h
  obtain ⟨⟨r0, en1⟩, q1, hwhT, h⟩ := bind_call_ok h
  have hleg1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhT; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hwhOut⟩ := hWhnf q hleg hinv hread hbel hallow (atCursor_of hwhT)
  cases r0 with
  | Err e =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    dsimp only at h
    obtain ⟨b, hvalR, hscB, huVal, hwhEv⟩ := hwhOut
    have hBBel1 : b.Below en1.d.val := hp1.sameD ▸ hscB en.d.val hbel
    have hvalV : ValAt G1 Δ (EngineRd en1) en1.d val := ⟨b, hvalR, hBBel1, huVal Δ hallow⟩
    obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
    obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    have hpiBranch := type_level_pi_stepP hpre hLamDom hTypeLevel hTypeCC hImax
      (en' := en') (r := r) (rest := rest) hleg1 hp1 hvalR hBBel1 hallow huVal hwhEv
    cases v1 with
    | Neutral _ _ =>
      dsimp only at h
      obtain ⟨_, _, rfl⟩ := hvalR.neutral_shape hsv
      obtain ⟨⟨r1, en2⟩, q2, hvtT, h⟩ := bind_call_ok h
      have hleg2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvtT; exact allReplies_suffix hleg1
      obtain ⟨G2, hp2, hvtOut⟩ := hValueType q1 hleg1 hp1.inv hvalR hBBel1
        (huVal Δ hallow) (atCursor_of hvtT)
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
        dsimp only at h
        obtain ⟨S, hSR, hscS, huS, hevVt⟩ := hvtOut
        have huVal1 : UsableBy (G.handles.val ty) (G2.handles.val val1) := huS.trans huVal
        obtain ⟨G3, hp3, hvslOut⟩ := hValSort q2 hleg2 hp2.inv hSR
          (hp2.sameD ▸ hscS en1.d.val hBBel1) (huVal1 Δ hallow) (ValAt.post hp2 hvalV)
          (atCursor_of (MBody.evalWith_call_ok h))
        have hp13 := hp12.trans hp3
        refine ⟨G3, hp13, ?_⟩
        cases r with
        | Err _ => receipt
        | Ok l =>
          obtain ⟨u, hl, hevWs⟩ := hvslOut
          have hp13g : GhostExtends G1 G3 (EngineRd en1) := hp2.ghost.trans hp3.ghost hp2.ext
          exact ⟨u, hl, fun Δ' hcur hΔ' =>
            .levelNeutral
              (Evidence.mono_locals hp13g.locals hwhEv Δ' hcur hΔ')
              (Evidence.mono_locals hp3.ghost.locals hevVt Δ' hcur (huVal Δ' hΔ'))
              (hevWs Δ' hcur (huVal1 Δ' hΔ'))⟩
    | Pi _ _ _ =>
      dsimp only at h
      have hpi := pi_shape hvalR hsv
      exact hpiBranch hpi h
    | LamType _ _ _ =>
      dsimp only at h
      have hpi := lam_type_shape hvalR hsv
      exact hpiBranch hpi h
    | «Sort» l =>
      dsimp only at h
      obtain ⟨_, rfl, hl⟩ := hvalR.sort_shape hsv
      obtain ⟨⟨i, u'⟩, _, hsuccT, h⟩ := bind_body_ok h
      have hsucc := hSucc hp1.inv hsuccT hleg1
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hp2, hl'⟩ := Inv.of_univ_succ hp1.inv hl hsucc
      exact ⟨G1, hp1.trans hp2, _, hl', fun Δ' hcur hΔ' => .levelSort (hwhEv Δ' hcur hΔ')⟩
    | _ =>
      dsimp only at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨⟨f, en2⟩, hvte, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1.trans (value_type_expected_spec hp1.inv hvte), value_type_expected_failureIn W hvalV hvte⟩

theorem type_level_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hTypeC : ∀ q, AllReplies (LegalReply cl own) q →
      TypeLevelClosureSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      TypeLevelSpec W (fun en ty =>
        atCursor (fun x => (typeLevelMember x).evalWith cc (typeLevelMember x).entry) q (en, ty)) := by
  intro q hleg G Δ en en' ty a r hinv hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [typeLevelMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.type_level.member.eq_body] at h
  rcases guarded_evalWith_spec hinv h with ⟨f, rfl, hp, hfi⟩ | ⟨d1, d2, en2, _, hcall, rfl, hinv1⟩
  · exact ⟨G, hp, hfi⟩
  · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    obtain ⟨G2, hpB, hcallOut⟩ := hTypeC q hleg hinv1 hread hbel hallow (atCursor_of (MBody.evalWith_call_ok hcall))
    have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
      hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
    refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok _ => exact hcallOut

theorem is_prop_type_inner_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hInst : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (x1, x2, x3)))
    (hIsProp : ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeInnerClosureSpec W (fun c p =>
        atCursor (fun x => (isPropTypeCCMember x).evalWith cc (isPropTypeCCMember x).entry) q (c, p.1, p.2)) := by
  intro q hleg G Δ en en' c x P vx r hinv hcR hpi hxR hPBel hxBel hallowC hallowX h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [isPropTypeCCMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.member.eq_body] at h
  obtain ⟨⟨r0, en1⟩, q1, hinstT, h⟩ := bind_call_ok h
  have hleg1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinstT; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hinstOut⟩ := hInst q hleg hinv hcR hpi hxR hPBel hxBel hallowC hallowX (atCursor_of hinstT)
  cases r0 with
  | Err e1 =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    dsimp only at h
    obtain ⟨B, hBR, hscB, huB, hevInst⟩ := hinstOut
    have hallowCX : ((G.handles.val c).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowC hallowX).1
    obtain ⟨G2, hp2, hipOut⟩ := hIsProp q1 hleg1 hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hPBel, hxBel⟩) (huB Δ hallowCX) (atCursor_of (MBody.evalWith_call_ok h))
    have hp12 := hp1.trans hp2
    refine ⟨G2, hp12, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok b =>
      exact ⟨B, Evidence.mono_locals hp2.ghost.locals hevInst,
        fun Δ' hcur hΔ' => hipOut Δ' hcur (huB Δ' hΔ')⟩

theorem is_prop_type_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hValueType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (x1, x2)))
    (hValSort : ∀ q, AllReplies (LegalReply cl own) q →
      ValueSortLevelSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_sort_level.index) q (x1, x2, x3)))
    (hLamDom : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (x1, x2)))
    (hIsPropCC : ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeInnerClosureSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index) q (x1, x2.1, x2.2)))
    (hLevelEq : ∀ {G Δ} {en : nbe.Engine} {a b : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.level_eq en a b = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeClosureSpec W (fun c en =>
        atCursor (fun x => (isPropTypeCMember x).evalWith cc (isPropTypeCMember x).entry) q (c, en)) := by
  intro q hleg G Δ en en' c a r hinv hcR hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [isPropTypeCMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.member.eq_body] at h
  have hcV : ValAt G Δ (EngineRd en) en.d c := ⟨a, hcR, hbel, hallow⟩
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  let piBody : MBody pureSignature _
      Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
      Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out _ :=
    (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index (en, c)).bind fun a =>
        core.result.Result.casesOn a.1
          (fun val =>
            (MBody.lift (a.2.fresh a.2.d val)).bind fun p =>
            (MBody.lift (lift (p.2.d.wrapping_add 1#u32))).bind fun d1 =>
            (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index
              (c, { p.2 with d := d1 }, p.1)).bind fun q0 =>
            MBody.lift (do
              let d2 ← lift (q0.2.d.wrapping_sub 1#u32)
              let b0 ← core.result.Result.is_err q0.1
              if b0 = true then do
                let (_, self3) ← nbe.diagnostic.Engine.binder_failure { q0.2 with d := d2 } val
                ok (q0.1, self3)
              else ok (q0.1, { q0.2 with d := d2 })))
          (fun e => MBody.lift (ok (core.result.Result.Err e, a.2)))
  have hpiBranch : ∀ (hpi : IsPi a),
      piBody.evalWith cc piBody.entry q = ok ((r, en'), rest) →
      IsPropResult W G Δ en en' c a r := by
    intro hpi hb
    obtain ⟨⟨r0, en1⟩, q1, hdomT, hb⟩ := bind_call_ok hb
    have hleg1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hdomT; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hdomOut⟩ := hLamDom q hleg hinv hcR (.inr hpi) hbel hallow (atCursor_of hdomT)
    cases r0 with
    | Err e =>
      dsimp only at hb
      obtain ⟨hb, -⟩ := MBody.evalWith_lift_ok hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      dsimp only at hb
      obtain ⟨D, hDR, hscD, huD, hevDom⟩ := hdomOut
      have hPBel1 : a.Below en1.d.val := hp1.sameD ▸ hbel
      have hDBel1 : D.Below en1.d.val := hp1.sameD ▸ hscD en.d.val hbel
      have hdomV : ValAt G1 Δ (EngineRd en1) en1.d val := ⟨D, hDR, hDBel1, huD Δ hallow⟩
      obtain ⟨G2, en1', x, d1, r1, en1'', _, hpU1, hxR, hGx, hd1Val, hinv1d, hcall, hfinish⟩ :=
        under_evalWith_spec (cc := cc) (call := fun e d x => MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFail.call_once.index (c, { e with d := d }, x)) hp1.inv hDR hb
      have hcR2 : ReadsVal (EngineRd { en1' with d := d1 }) c a := hcR.mono (hp1.ext.trans hpU1.ext)
      have hxR2 : ReadsVal (EngineRd { en1' with d := d1 }) x (.rigidVar en1.d.val D) := hxR
      have hcOrig2 : G2.handles.val c = G.handles.val c :=
        (hp1.ghost.trans hpU1.ghost hp1.ext).valOrigin hcR
      have hallowC2 : (G2.handles.val c).Allows Δ := hcOrig2.symm ▸ hallow
      have hallowX2 : (G2.handles.val x).Allows Δ := hGx.symm ▸ huD Δ hallow
      obtain ⟨G3, hp3, hccOut⟩ := hIsPropCC q1 hleg1 hinv1d hcR2 hpi hxR2
        (by change a.Below d1.val; rw [hd1Val]; exact CVal.Below.mono (Nat.le_succ _) hPBel1)
        (by change (CVal.rigidVar en1.d.val D).Below d1.val; rw [hd1Val]; exact CVal.Below.rigidVar hDBel1)
        hallowC2 hallowX2 (atCursor_of (MBody.evalWith_call_ok hcall))
      obtain ⟨hp13, _, hr1Match⟩ := hfinish G3 hp3
      have hp03 := hp1.trans hp13
      cases r1 with
      | Err e1 =>
        obtain ⟨e', rfl, hbf⟩ := hr1Match
        have hdom3 : ValAt G3 Δ (EngineRd en1'') en1.d val := by
          have h2 := ValAt.post hpU1 hdomV
          rw [hpU1.sameD] at h2
          exact ValAt.mono hp3.ext hp3.ghost h2
        exact ⟨G3, hp03, binder_failure_failureIn (en := { en1'' with d := en1.d }) (u0 := ())
          (FailureIn.of_rd_failure (en := en1'') (u := ()) (u' := ()) rfl rfl hccOut) hdom3 hbf⟩
      | Ok b =>
        subst hr1Match
        obtain ⟨B, hevInst, hevProp⟩ := hccOut
        have hjoinRef : ((G2.handles.val c).join (G2.handles.val x)).Refines (G.handles.val c) := by
          intro Δ' hΔ'
          rw [hcOrig2, hGx]
          exact (LocalOrigin.join_allows_refines hΔ' (huD Δ' hΔ')).1
        refine ⟨G3, hp03, fun Δ' hcur hΔ' => ?_⟩
        exact .propPi .whnfRefl hpi
          (Evidence.mono_locals hp13.ghost.locals hevDom Δ' hcur hΔ')
          hPBel1 hDBel1
          (hevInst Δ' hcur (hjoinRef Δ' hΔ'))
          (hevProp Δ' hcur (hjoinRef Δ' hΔ'))
  cases v1 with
  | Neutral _ _ =>
    dsimp only at h
    obtain ⟨_, _, rfl⟩ := hcR.neutral_shape hsv
    obtain ⟨⟨r0, en1⟩, q1, hvtT, h⟩ := bind_call_ok h
    have hleg1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvtT; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hvtOut⟩ := hValueType q hleg hinv hcR hbel hallow (atCursor_of hvtT)
    cases r0 with
    | Err e =>
      dsimp only at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      dsimp only at h
      obtain ⟨S, hSR, hscS, huS, hevVt⟩ := hvtOut
      obtain ⟨⟨r1, en2⟩, q2, hvslT, h⟩ := bind_call_ok h
      have hleg2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvslT; exact allReplies_suffix hleg1
      obtain ⟨G2, hp2, hvslOut⟩ := hValSort q1 hleg1 hp1.inv hSR
        (hp1.sameD ▸ hscS en.d.val hbel) (huS Δ hallow) (ValAt.post hp1 hcV) (atCursor_of hvslT)
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
        dsimp only at h
        obtain ⟨l, hl, hevWs⟩ := hvslOut
        obtain ⟨⟨b, en3⟩, _, hleqT, h⟩ := bind_body_ok h
        have hleq := hLevelEq hp2.inv hleqT hleg2
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hzero : (EngineRd en2).LvlReads 0#u32 Lvl.zero := LvlEval.zero_of_wf hp2.inv.levels
        obtain ⟨hp3, hsound, hzeroComp⟩ := Inv.of_level_eq hp2.inv hl hzero hleq
        refine ⟨G2, hp12.trans hp3, fun Δ' hcur hΔ' => ?_⟩
        cases b with
        | true =>
          exact .propYes .whnfRefl
            (Evidence.mono_locals hp2.ghost.locals hevVt Δ' hcur hΔ')
            (hevWs Δ' hcur (huS Δ' hΔ'))
            (hsound rfl)
        | false =>
          exact .propNo .whnfRefl
            (Evidence.mono_locals hp2.ghost.locals hevVt Δ' hcur hΔ')
            (hevWs Δ' hcur (huS Δ' hΔ'))
            (hzeroComp rfl (.inr rfl))
  | Pi _ _ _ =>
    dsimp only at h
    have hpi := pi_shape hcR hsv
    exact hpiBranch hpi h
  | LamType _ _ _ =>
    dsimp only at h
    have hpi := lam_type_shape hcR hsv
    exact hpiBranch hpi h
  | «Sort» _ =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨_, rfl, -⟩ := hcR.sort_shape hsv
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ => .propSort .whnfRefl⟩
  | _ =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨⟨f, en1⟩, hvte, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, value_type_expected_spec hinv hvte, value_type_expected_failureIn W hcV hvte⟩

theorem is_prop_type_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (x1, x2)))
    (hIsPropC : ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeClosureSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFail.call_once.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      IsPropTypeSpec W (fun en ty =>
        atCursor (fun x => (isPropTypeMember x).evalWith cc (isPropTypeMember x).entry) q (en, ty)) := by
  intro q hleg G Δ en en' ty a r hinv hread hbel hallow h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [isPropTypeMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.is_prop_type.member.eq_body] at h
  obtain ⟨⟨r0, self1⟩, q1, hwhT, h⟩ := bind_call_ok h
  have hleg1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhT; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hwhOut⟩ := hWhnf q hleg hinv hread hbel hallow (atCursor_of hwhT)
  cases r0 with
  | Err e =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    dsimp only at h
    obtain ⟨b, hvalR, hscB, huVal, hwhEv⟩ := hwhOut
    obtain ⟨o, ho, h⟩ := bind_lift_ok h
    cases o with
    | some r1 =>
      dsimp only at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨b0, hb0, hevProp⟩ := hp1.inv.cache.props val r1 (hashmap_get_mem_v ho)
      have hbEq : b0 = b := Reads.functional hb0 hvalR
      subst hbEq
      exact ⟨G1, hp1, fun Δ' hcur hΔ' =>
        Derives.isProp_of_whnf (hwhEv Δ' hcur hΔ') (hevProp Δ' hcur (huVal Δ' hΔ'))⟩
    | none =>
      dsimp only at h
      obtain ⟨⟨r1, self2⟩, _, hguard, h⟩ := MBody.evalWith_bind_ok h
      have hres : IsPropResult W G1 Δ self1 self2 val b r1 := by
        rcases guarded_evalWith_spec hp1.inv hguard with ⟨f, rfl, hp, hfi⟩ | ⟨d1, d2, en2, _, hcall, rfl, hinv1⟩
        · exact ⟨G1, hp, hfi⟩
        · have hpA : EnginePost W G1 Δ self1 { self1 with depth := d1 } G1 :=
            hp1.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp1.inv.trialEvals
          obtain ⟨G2, hpB, hcallOut⟩ := hIsPropC q1 hleg1 hinv1 hvalR
            (hp1.sameD ▸ hscB en.d.val hbel) (huVal Δ hallow) (atCursor_of (MBody.evalWith_call_ok hcall))
          have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
            hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
          refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
          cases r1 with
          | Err _ => receipt
          | Ok res => exact hcallOut
      obtain ⟨G2, hp2, hok2⟩ := hres
      have hp12 := hp1.trans hp2
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by receipt)⟩
      | Ok val1 =>
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hvalOrig2 : G2.handles.val val = G1.handles.val val := hp2.ghost.valOrigin hvalR
        have hp3 := Inv.setProps hp2.inv (hashmap_insert_mem_v hins)
          (hvalR.mono hp2.ext) (hvalOrig2.symm ▸ hok2)
        exact ⟨G2, hp12.trans hp3, fun Δ' hcur hΔ' =>
          Derives.isProp_of_whnf
            (Evidence.mono_locals hp2.ghost.locals hwhEv Δ' hcur hΔ')
            (hok2 Δ' hcur (huVal Δ' hΔ'))⟩

end Layered.Nbe.Physical
