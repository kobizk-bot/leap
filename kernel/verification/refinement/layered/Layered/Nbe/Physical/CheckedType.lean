import LeapRefinement.Host.Twin.Bodies.L015_0
import LeapRefinement.Host.PureRun
import Layered.Nbe.Physical.PureHelpers
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesD

/-!
# Batch D: `checked_head_type`, `checked_type`, and Its Four Closures

Proves step preservation on `Proof.Core` for all 6 `checked_type` components:
- `nbe.Engine.checked_head_type` (`CheckedHeadTypeSpec`),
- `nbe.Engine.checked_type.closure.closure'` (`UnderInferFullClosureSpec`),
- `nbe.Engine.checked_type.closure.closure_1` (`CheckedTypeClosure1Spec`),
- `nbe.Engine.checked_type.closure.closure_2` (`CheckedTypeClosure2Spec`),
- `nbe.Engine.checked_type.closure` (`CheckedTypeClosureSpec`),
- `nbe.Engine.checked_type` (`CheckedTypeSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem headTy_const_inv {W Δ g n us c T}
    (h : Derives W Δ (.headTy g (.const n us c) T)) :
    Derives W Δ (.constType n us T) ∧
      ∃ d, W.decl n = some d ∧ d.params.length = us.length ∧
        (g = .full → (Δ.unsafe_ = false → d.Safe) ∧ ∀ u ∈ us, Δ.Allows u) := by
  cases h with
  | headConst hd hlen hfull hct => exact ⟨hct, _, hd, hlen, hfull⟩

private theorem vtype_sort_inv {W Δ g u τ}
    (h : Derives W Δ (.vtype g (.sort u) τ)) : τ = .sort u.succ := by
  generalize hJ : Form.vtype g (.sort u) τ = J at h
  induction h generalizing g u τ with
  | vSortIO => cases hJ; rfl
  | vSortFull => cases hJ; rfl
  | vPiIO hpi _ => cases hJ; cases hpi
  | vtypeVariant hv _ ih =>
    cases hJ
    cases hv
    exact ih rfl
  | vtypeIOOfFull _ ih =>
    cases hJ
    exact ih rfl
  | _ => cases hJ

private theorem vtype_sort_full {W Δ u τ}
    (h : Derives W Δ (.vtype .io (.sort u) τ)) (hall : Δ.Allows u) :
    Derives W Δ (.vtype .full (.sort u) τ) := by
  rw [vtype_sort_inv h]
  exact .vSortFull hall

private theorem vtype_nat_inv {W Δ g k τ}
    (h : Derives W Δ (.vtype g (.nat k) τ)) :
    ∃ n, W.ReservedSafe W.known.nat n ∧ W.Named n [] τ := by
  generalize hJ : Form.vtype g (.nat k) τ = J at h
  induction h generalizing g k τ with
  | vNat hrs hnm => cases hJ; exact ⟨_, hrs, hnm⟩
  | vPiIO hpi _ => cases hJ; cases hpi
  | vtypeVariant hv _ ih =>
    cases hJ
    cases hv
    exact ih rfl
  | vtypeIOOfFull _ ih =>
    cases hJ
    exact ih rfl
  | _ => cases hJ

private theorem vtype_nat_full {W Δ k τ}
    (h : Derives W Δ (.vtype .io (.nat k) τ)) :
    Derives W Δ (.vtype .full (.nat k) τ) := by
  obtain ⟨n, hrs, hnm⟩ := vtype_nat_inv h
  exact .vNat hrs hnm

/-- Batch D step theorem for `nbe.Engine.checked_head_type` on `Proof.Core`. -/
theorem checked_head_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckedHeadTypeSpec W (Proof.Core.checked_head_type (Proof.Core.body fs)) := by
  rw [Proof.Core.checked_head_type.eq_body]
  intro G Δ en en' h ch r hinv hh hbel hallow hheadCh hcall
  core_opaque dsimp only [Proof.Core.checked_head_type.body] at hcall
  cases h with
  | Proj n i s =>
    cases hh with
    | proj hsR =>
      rename_i vs
      have hsBel : vs.Below en.d.val := by
        cases hbel with | neutral h1 _ => cases h1 with | proj h2 => exact h2
      obtain ⟨⟨r0, self1⟩, hct, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G1, hp1, hctOut⟩ := hc.checked_type hinv hsR hsBel hallow hct
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G1, hp1, hctOut⟩
      | Ok val =>
        obtain ⟨st, hstR, hscSt, huSt, hevSt⟩ := hctOut
        have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.valOrigin hsR
        have hallowS1 : (G1.handles.val s).Allows Δ := hsOrig1.symm ▸ hallow
        obtain ⟨G2, hp2, hptOut⟩ := hc.projection_type hp1.inv (hsR.mono hp1.ext) hstR
          (hp1.sameD ▸ hsBel) (hp1.sameD ▸ hscSt en.d.val hsBel)
          hallowS1 (huSt Δ hallow) hcall
        have hp12 := hp1.trans hp2
        refine ⟨G2, hp12, ?_⟩
        cases r with
        | Err _ => exact hptOut
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hptOut
          simp only [↓reduceIte] at hevτ
          have hjoinRef : ((G1.handles.val s).join (G1.handles.val val)).Refines (G.handles.val s) := by
            intro Δ' hΔ'
            rw [hsOrig1]
            exact (LocalOrigin.join_allows_refines hΔ' (huSt Δ' hΔ')).1
          obtain ⟨info, hinfo, hderSt⟩ := hevSt.mono hp2.ghost.locals hp2.ghost.scopes
          obtain ⟨info2, hinfo2, hderPt⟩ := hevτ
          have hinfoEq : info2 = info := Option.some.inj (hinfo2.symm.trans hinfo)
          subst hinfoEq
          refine ⟨τ, htR, ?_, huτ.trans hjoinRef, info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
            .headProj (hderSt Δ' hcur hp' hsc' hu' hpa' hΔ')
              (hderPt Δ' hcur hp' hsc' hu' hpa' (hjoinRef Δ' hΔ'))⟩
          intro k hk
          have hsk : vs.Below k := by
            cases hk with | neutral h1 _ => cases h1 with | proj h2 => exact h2
          exact hscτ k ⟨hsk, hscSt k hsk⟩
  | Stuck f =>
    cases hh with
    | stuck hfR _ =>
      rename_i vf _
      have hfBel : vf.Below en.d.val := by
        cases hbel with | neutral h1 _ => cases h1 with | stuck h2 => exact h2
      obtain ⟨G1, hp1, hctOut⟩ := hc.checked_type hinv hfR hfBel hallow hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hctOut
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, info, hinfo, hder⟩ := hctOut
        refine ⟨τ, htR, ?_, huτ, info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
          .headStuck (hder Δ' hcur hp' hsc' hu' hpa' hΔ')⟩
        intro k hk
        have hfk : vf.Below k := by
          cases hk with | neutral h1 _ => cases h1 with | stuck h2 => exact h2
        exact hscτ k hfk
  | Const n levels cls =>
    cases hh with
    | const hl =>
      rename_i us
      obtain ⟨⟨r0, self1⟩, hchk, hcall⟩ := bind_eq_ok hcall
      obtain ⟨hpC, hself1, hchkOk⟩ := Inv.of_check_constant hinv hl hchk
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, hpC, (by receipt)⟩
      | Ok u0 =>
        cases hself1 rfl
        obtain ⟨d, hd, hlen, hsafe, hallows, _⟩ := hchkOk rfl
        obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv (.const hl) hbel hallow trivial hcall
        refine ⟨G1, hp1, ?_⟩
        cases r with
        | Err _ => exact hhtOut
        | Ok t =>
          obtain ⟨T, htR, hscT, huT, hevT⟩ := hhtOut
          refine ⟨T, htR, hscT, huT, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
            fun Δ' hcur hp' _ hu' _ hΔ' => ?_⟩
          have hct := (headTy_const_inv (hevT Δ' hcur hΔ')).1
          exact .headConst hd hlen (fun _ => ⟨fun huF => hsafe (by simpa [hu'] using huF),
            fun u huMem => by simpa [Ctx.Allows, hp'] using hallows u huMem⟩) hct
  | Var lv ty =>
    cases hh with
    | rigid htyR =>
      obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv (.rigid htyR) hbel hallow trivial hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hhtOut
      | Ok t =>
        obtain ⟨T, htR, hscT, huT, hevT⟩ := hhtOut
        refine ⟨T, htR, hscT, huT, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' => ?_⟩
        cases hevT Δ' hcur hΔ' with
        | headRigid => exact .headRigid
  | Local lid =>
    cases hh with
    | loc hinfo htyR =>
      obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv (.loc hinfo htyR) hbel hallow trivial hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hhtOut
      | Ok t =>
        obtain ⟨T, htR, hscT, huT, hevT⟩ := hhtOut
        refine ⟨T, htR, hscT, huT, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' => ?_⟩
        cases hevT Δ' hcur hΔ' with
        | headLoc => exact .headLoc
  | Let v tv =>
    cases hh with
    | letVal hvR htvR =>
      obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv (.letVal hvR htvR) hbel hallow hheadCh hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hhtOut
      | Ok t =>
        obtain ⟨T, htR, hscT, huT, hevT⟩ := hhtOut
        refine ⟨T, htR, hscT, huT, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' => ?_⟩
        cases hevT Δ' hcur hΔ' with
        | headLet => exact .headLet

/-- Batch D step theorem for `checked_type.closure.closure'` on `Proof.Core`. -/
theorem checked_type_cc0_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    UnderInferFullClosureSpec W
      (Proof.Core.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.eq_body]
  intro G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerR, huInner⟩ := hinv.of_extend hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hjoinRef : ((G.handles.env env1).join (G.handles.val x)).Refines o := by
    intro Δ' hΔ'
    exact (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1
  have huInnerO : UsableBy o (G1.handles.env inner) := huInner.trans hjoinRef
  have hallowInner : (G1.handles.env inner).Allows Δ := huInnerO Δ hoA
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerR
    (hp1.sameD ▸ CEnv.Below.push hσBel hxBel) hallowInner hcall
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => exact hinfOut
  | Ok t =>
    obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hinfOut
    simp only [↓reduceIte] at hevτ
    have hevOrigRef : (evalOrigin W Δ G1.handles inner body).Refines o := by
      intro Δ' hΔ'
      unfold evalOrigin
      split
      · rename_i hfb
        obtain ⟨c0, rfl⟩ := hFreeB hfb
        have hEq : Δ'.context = Δ.context := by
          have hc0 : Δ.context = c0 := hoA
          have hc' : Δ'.context = c0 := hΔ'
          omega
        exact hEq
      · exact huInnerO Δ' hΔ'
    obtain ⟨info, hinfo, hder⟩ := hevτ
    refine ⟨τ, htR, fun k ⟨h1, h2⟩ => hscτ k (CEnv.Below.push h1 h2), huτ.trans hevOrigRef,
      info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
        hder Δ' hcur hp' hsc' hu' hpa' (hevOrigRef Δ' hΔ')⟩

/-- Batch D step theorem for `checked_type.closure.closure_1` on `Proof.Core`. -/
theorem checked_type_cc1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckedTypeClosure1Spec W
      (Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.eq_body]
  intro G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hxBel hoA hEnvUs hxUs hFreeB hcall
  core_opaque dsimp only [Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinnerR, huInner⟩ := hinv.of_extend hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hjoinRef : ((G.handles.env env1).join (G.handles.val x)).Refines o := by
    intro Δ' hΔ'
    exact (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1
  have huInnerO : UsableBy o (G1.handles.env inner) := huInner.trans hjoinRef
  have hallowInner : (G1.handles.env inner).Allows Δ := huInnerO Δ hoA
  obtain ⟨⟨r1, en2⟩, hinf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G2, hp2, hinfOut⟩ := hc.infer hp1.inv hinnerR
    (hp1.sameD ▸ CEnv.Below.push hσBel hxBel) hallowInner hinf
  have hp12 := hp1.trans hp2
  cases r1 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G2, hp12, hinfOut⟩
  | Ok val =>
    obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hinfOut
    simp only [↓reduceIte] at hevBt
    have hevOrigRef : (evalOrigin W Δ G1.handles inner body).Refines o := by
      intro Δ' hΔ'
      unfold evalOrigin
      split
      · rename_i hfb
        obtain ⟨c0, rfl⟩ := hFreeB hfb
        have hc0 : Δ.context = c0 := hoA
        have hc' : Δ'.context = c0 := hΔ'
        change Δ'.context = Δ.context; omega
      · exact huInnerO Δ' hΔ'
    have huValO : UsableBy o (G2.handles.val val) := huBt.trans hevOrigRef
    obtain ⟨G3, hp3, hsslOut⟩ := hc.source_sort_level hp2.inv hbtR
      (hp12.sameD ▸ hscBt en.d.val (CEnv.Below.push hσBel hxBel)) (huValO Δ hoA)
      (EnvAt.post hp2 ⟨_, hinnerR, hp1.sameD ▸ CEnv.Below.push hσBel hxBel, hallowInner⟩)
      (infer_out_node (check := true) (hevOrigRef Δ hoA) hevBt) hcall
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r with
    | Err _ => exact hsslOut
    | Ok l =>
      obtain ⟨u, hl, hwh⟩ := hsslOut
      obtain ⟨info, hinfo, hderBt⟩ := hevBt.mono hp3.ghost.locals hp3.ghost.scopes
      exact ⟨u, bt, hl,
        ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
          hderBt Δ' hcur hp' hsc' hu' hpa' (hevOrigRef Δ' hΔ')⟩,
        fun Δ' hcur hΔ' => hwh Δ' hcur (huValO Δ' hΔ')⟩

/-- Batch D step theorem for `checked_type.closure.closure_2` on `Proof.Core`. -/
theorem checked_type_cc2_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckedTypeClosure2Spec W
      (Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.eq_body]
  intro G Δ en en' p x vp vx r hinv hpR hpi hxR hpBel hxBel hallowP hallowX hcall
  core_opaque dsimp only [Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.body] at hcall
  obtain ⟨⟨r0, en1⟩, hinst, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hinstOut⟩ := hc.instantiate hinv hpR hpi hxR hpBel hxBel hallowP hallowX hinst
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, hinstOut⟩
  | Ok valB =>
    obtain ⟨B, hBR, hscB, huB, hevB⟩ := hinstOut
    have hjoinA : ((G.handles.val p).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowP hallowX).1
    obtain ⟨⟨r1, en2⟩, hct, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, hp2, hctOut⟩ := hc.checked_type hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hpBel, hxBel⟩) (huB Δ hjoinA) hct
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e1 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp12, hctOut⟩
    | Ok valBt =>
      obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hctOut
      have huBtJoin : UsableBy ((G.handles.val p).join (G.handles.val x)) (G2.handles.val valBt) :=
        huBt.trans huB
      obtain ⟨G3, hp3, hvslOut⟩ := hc.value_sort_level hp2.inv hbtR
        (hp12.sameD ▸ hscBt en.d.val (hscB en.d.val ⟨hpBel, hxBel⟩)) (huBtJoin Δ hjoinA)
        (ValAt.post hp2 ⟨B, hBR, hp1.sameD ▸ hscB en.d.val ⟨hpBel, hxBel⟩, huB Δ hjoinA⟩) hcall
      refine ⟨G3, hp12.trans hp3, ?_⟩
      cases r with
      | Err _ => exact hvslOut
      | Ok l =>
        obtain ⟨u, hl, hwh⟩ := hvslOut
        obtain ⟨info, hinfo, hderBt⟩ := hevBt.mono hp3.ghost.locals hp3.ghost.scopes
        exact ⟨u, B, bt, hl,
          Evidence.mono_locals (hp2.ghost.trans hp3.ghost hp2.ext).locals hevB,
          ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
            hderBt Δ' hcur hp' hsc' hu' hpa' (huB Δ' hΔ')⟩,
          fun Δ' hcur hΔ' => hwh Δ' hcur (huBtJoin Δ' hΔ')⟩

/-- The `Lam` case of `checked_type.closure`. -/
private theorem checked_type_closure_step_lam {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Fail} {dom env1 body}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) v a) (hbel : a.Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (hcall : Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once
      (Proof.Core.body fs) v en = ok (r, en'))
    (hslot : (EngineRd en).slotVal v = some (.Lam dom env1 body)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ) := by
  rw [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.eq_body] at hcall
  core_opaque dsimp only [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  rw [hslot] at hsv
  cases hsv
  have hsv := hslot
  cases hread with
  | lam hsv' hrep =>
    rw [hsv] at hsv'; cases hsv'
    rename_i σ
    have hσBel : σ.Below en.d.val := by cases hbel with | lam h1 => exact h1
    obtain ⟨hEnvUs, hFreeD, hFreeB⟩ := hinv.closureOrigin.1 v dom env1 body (.inl hsv)
    have hdomOrigRef : (evalOrigin W Δ G.handles env1 dom).Refines (G.handles.val v) := by
      intro Δ' hΔ'
      unfold evalOrigin
      split
      · rename_i hfd
        obtain ⟨c0, hvc⟩ := hFreeD hfd
        rw [hvc] at hallow hΔ'
        change Δ.context = c0 at hallow
        change Δ'.context = c0 at hΔ'
        change Δ'.context = Δ.context; omega
      · exact hEnvUs Δ' hΔ'
    obtain ⟨⟨r0, en1⟩, hinfD, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hinfDOut⟩ := hc.infer hinv hrep hσBel (hEnvUs Δ hallow) hinfD
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, hinfDOut⟩
    | Ok valDt =>
      obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDOut
      simp only [↓reduceIte] at hevDt
      have huDtV : UsableBy (G.handles.val v) (G1.handles.val valDt) := huDt.trans hdomOrigRef
      obtain ⟨⟨r1, en2⟩, hssl, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
        (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtV Δ hallow)
        (EnvAt.post hp1 ⟨σ, hrep, hσBel, hEnvUs Δ hallow⟩)
        (infer_out_node (check := true) (hdomOrigRef Δ hallow) hevDt) hssl
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp12, hsslOut⟩
      | Ok l1 =>
        obtain ⟨u1, _, hwhDt⟩ := hsslOut
        obtain ⟨⟨r2, en3⟩, hldom, hcall⟩ := bind_eq_ok hcall
        have hvOrig2 : G2.handles.val v = G.handles.val v := hp12.ghost.valOrigin (.lam hsv hrep)
        obtain ⟨G3, hp3, hldomOut⟩ := hc.lam_domain hp2.inv ((Reads.lam hsv hrep).mono hp12.ext)
          (.inl ⟨dom, σ, body, rfl⟩) (hp12.sameD ▸ hbel) (hvOrig2.symm ▸ hallow) hldom
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err e2 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G3, hp13, hldomOut⟩
        | Ok valD =>
          obtain ⟨D, hDR, hscD, huD, hevD⟩ := hldomOut
          have huDV : UsableBy (G.handles.val v) (G3.handles.val valD) := hvOrig2 ▸ huD
          have hDBel3 : D.Below en3.d.val := hp13.sameD ▸ hscD en.d.val hbel
          have hdomV : ValAt G3 Δ (EngineRd en3) en3.d valD := ⟨D, hDR, hDBel3, huDV Δ hallow⟩
          obtain ⟨⟨r3, en4⟩, hund, hcall⟩ := bind_eq_ok hcall
          obtain ⟨G4, en3', x, d1, r3', en4', hp4, hxR, hGx, hd1Val, hinvD1, hcc, hfin⟩ :=
            under_spec hp3.inv hDR hund
          have hp14 := hp13.trans hp4
          have hEnvUs4 : UsableBy (G.handles.val v) (G4.handles.env env1) := by
            rw [hp14.ghost.envOrigin hrep]; exact hEnvUs
          have hxUs4 : UsableBy (G.handles.val v) (G4.handles.val x) := hGx.symm ▸ huDV
          have hσBelD1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
          have hxBelD1 : (CVal.rigidVar en3.d.val D).Below d1.val :=
            .neutral (.rigid (by rw [hd1Val]; omega) (CVal.Below.mono (by rw [hd1Val]; omega) hDBel3))
              (fun _ hm => nomatch hm)
          obtain ⟨G5, hp5, hccOut⟩ := hc.checked_type_cc0 hinvD1 (hrep.mono hp14.ext) hxR
            hσBelD1 hxBelD1 hallow hEnvUs4 hxUs4 hFreeB hcc
          obtain ⟨hpUnd, hrdEq, hr3Spec⟩ := hfin G5 hp5
          have hp15 := hp13.trans hpUnd
          cases r3' with
          | Err e3 =>
            obtain ⟨e3', rfl, hbf⟩ := hr3Spec
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            have hdom5 : ValAt G5 Δ (EngineRd en4') en3.d valD := by
              have h4 := ValAt.post hp4 hdomV
              rw [hp4.sameD] at h4
              exact ValAt.mono hp5.ext hp5.ghost h4
            exact ⟨G5, hp15, binder_failure_failureIn (en := { en4' with d := en3.d }) (u0 := ())
              (FailureIn.of_rd_failure (en := en4') (u := ()) (u' := ()) rfl rfl hccOut) hdom5 hbf⟩
          | Ok valBt =>
            subst hr3Spec
            obtain ⟨bt, _, _, _, hevBt⟩ := hccOut
            obtain ⟨⟨v2, en5⟩, hpush, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            have hDR5 : ReadsVal (EngineRd en4) valD D := hDR.mono (hpUnd.ext)
            have hrep5 : EnvRep (EngineRd en4) env1 σ := hrep.mono hp15.ext
            have huD5 : UsableBy (G.handles.val v) (G5.handles.val valD) := by
              rw [hpUnd.ghost.valOrigin hDR]; exact huDV
            have huEnv5 : UsableBy (G.handles.val v) (G5.handles.env env1) := by
              rw [hp15.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G6, hp6, hv2R, hGv2⟩ := Inv.of_push_lamType hpUnd.inv hDR5 hrep5 hpush huD5 huEnv5 hFreeB
              (hinv.closureOrigin.2.2.1 v dom env1 body (.inl hsv)).2
            have hp16 := hp15.trans hp6
            have hg16 := ((hp2.ghost.trans hp3.ghost hp2.ext).trans hpUnd.ghost (hp2.ext.trans hp3.ext)).trans
              hp6.ghost (hp2.ext.trans hp3.ext |>.trans hpUnd.ext)
            have hg26 := (hp3.ghost.trans hpUnd.ghost hp3.ext).trans hp6.ghost (hp3.ext.trans hpUnd.ext)
            have hg36 := hpUnd.ghost.trans hp6.ghost hpUnd.ext
            obtain ⟨info1, hinfo1, hderDt⟩ := hevDt.mono hg16.locals hg16.scopes
            obtain ⟨info2, hinfo2, hderBt⟩ := hevBt.mono hp6.ghost.locals hp6.ghost.scopes
            have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
            subst info1
            have hwhDt6 := Evidence.mono_locals hg26.locals hwhDt
            have hdom6 := Evidence.mono_locals hg36.locals hevD
            refine ⟨G6, hp16, .lamType D σ body, hv2R,
              fun k hk => .lamType (hscD k hk) (by cases hk with | lam h1 => exact h1),
              by rw [hGv2]; exact LocalOrigin.Refines.refl _,
              info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
            exact .vLamFull (hderDt Δ' hcur hp' hsc' hu' hpa' (hdomOrigRef Δ' hΔ'))
              (hwhDt6 Δ' hcur (huDtV Δ' hΔ'))
              (hdom6 Δ' hcur (hvOrig2.symm ▸ hΔ'))
              (hp13.sameD.symm ▸ hσBel) hDBel3
              (hderBt Δ' hcur hp' hsc' hu' hpa' hΔ')
  | neutral hsv' _ _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
    rw [hsv] at hsv'; cases hsv'

/-- The `Pi` case of `checked_type.closure`. -/
private theorem checked_type_closure_step_pi {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Fail} {dom env1 body}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) v a) (hbel : a.Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (hcall : Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once
      (Proof.Core.body fs) v en = ok (r, en'))
    (hslot : (EngineRd en).slotVal v = some (.Pi dom env1 body)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ) := by
  rw [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.eq_body] at hcall
  core_opaque dsimp only [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  rw [hslot] at hsv
  cases hsv
  have hsv := hslot
  cases hread with
  | pi hsv' hrep =>
    rw [hsv] at hsv'; cases hsv'
    rename_i σ
    have hσBel : σ.Below en.d.val := by cases hbel with | pi h1 => exact h1
    obtain ⟨hEnvUs, hFreeD, hFreeB⟩ := hinv.closureOrigin.1 v dom env1 body (.inr hsv)
    have hdomOrigRef : (evalOrigin W Δ G.handles env1 dom).Refines (G.handles.val v) := by
      intro Δ' hΔ'
      unfold evalOrigin
      split
      · rename_i hfd
        obtain ⟨c0, hvc⟩ := hFreeD hfd
        rw [hvc] at hallow hΔ'
        change Δ.context = c0 at hallow
        change Δ'.context = c0 at hΔ'
        change Δ'.context = Δ.context; omega
      · exact hEnvUs Δ' hΔ'
    obtain ⟨⟨r0, en1⟩, hinfD, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hinfDOut⟩ := hc.infer hinv hrep hσBel (hEnvUs Δ hallow) hinfD
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, hinfDOut⟩
    | Ok valDt =>
      obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDOut
      simp only [↓reduceIte] at hevDt
      have huDtV : UsableBy (G.handles.val v) (G1.handles.val valDt) := huDt.trans hdomOrigRef
      obtain ⟨⟨r1, en2⟩, hssl, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G2, hp2, hsslOut⟩ := hc.source_sort_level hp1.inv hdtR
        (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtV Δ hallow)
        (EnvAt.post hp1 ⟨σ, hrep, hσBel, hEnvUs Δ hallow⟩)
        (infer_out_node (check := true) (hdomOrigRef Δ hallow) hevDt) hssl
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp12, hsslOut⟩
      | Ok l1 =>
        obtain ⟨u1, hl1, hwhDt⟩ := hsslOut
        obtain ⟨⟨r2, en3⟩, hldom, hcall⟩ := bind_eq_ok hcall
        have hvOrig2 : G2.handles.val v = G.handles.val v := hp12.ghost.valOrigin (.pi hsv hrep)
        obtain ⟨G3, hp3, hldomOut⟩ := hc.lam_domain hp2.inv ((Reads.pi hsv hrep).mono hp12.ext)
          (.inr trivial) (hp12.sameD ▸ hbel) (hvOrig2.symm ▸ hallow) hldom
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err e2 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G3, hp13, hldomOut⟩
        | Ok valD =>
          obtain ⟨D, hDR, hscD, huD, hevD⟩ := hldomOut
          have huDV : UsableBy (G.handles.val v) (G3.handles.val valD) := hvOrig2 ▸ huD
          have hDBel3 : D.Below en3.d.val := hp13.sameD ▸ hscD en.d.val hbel
          have hdomV : ValAt G3 Δ (EngineRd en3) en3.d valD := ⟨D, hDR, hDBel3, huDV Δ hallow⟩
          obtain ⟨⟨r3, en4⟩, hund, hcall⟩ := bind_eq_ok hcall
          obtain ⟨G4, en3', x, d1, r3', en4', hp4, hxR, hGx, hd1Val, hinvD1, hcc, hfin⟩ :=
            under_spec hp3.inv hDR hund
          have hp14 := hp13.trans hp4
          have hEnvUs4 : UsableBy (G.handles.val v) (G4.handles.env env1) := by
            rw [hp14.ghost.envOrigin hrep]; exact hEnvUs
          have hxUs4 : UsableBy (G.handles.val v) (G4.handles.val x) := hGx.symm ▸ huDV
          have hσBelD1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
          have hxBelD1 : (CVal.rigidVar en3.d.val D).Below d1.val :=
            .neutral (.rigid (by rw [hd1Val]; omega) (CVal.Below.mono (by rw [hd1Val]; omega) hDBel3))
              (fun _ hm => nomatch hm)
          obtain ⟨G5, hp5, hccOut⟩ := hc.checked_type_cc1 hinvD1 (hrep.mono hp14.ext) hxR
            hσBelD1 hxBelD1 hallow hEnvUs4 hxUs4 hFreeB hcc
          obtain ⟨hpUnd, hrdEq, hr3Spec⟩ := hfin G5 hp5
          have hp15 := hp13.trans hpUnd
          cases r3' with
          | Err e3 =>
            obtain ⟨e3', rfl, hbf⟩ := hr3Spec
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            have hdom5 : ValAt G5 Δ (EngineRd en4') en3.d valD := by
              have h4 := ValAt.post hp4 hdomV
              rw [hp4.sameD] at h4
              exact ValAt.mono hp5.ext hp5.ghost h4
            exact ⟨G5, hp15, binder_failure_failureIn (en := { en4' with d := en3.d }) (u0 := ())
              (FailureIn.of_rd_failure (en := en4') (u := ()) (u' := ()) rfl rfl hccOut) hdom5 hbf⟩
          | Ok l2 =>
            subst hr3Spec
            obtain ⟨u2, bt, hl2, hevBt, hwhBt⟩ := hccOut
            obtain ⟨⟨lImax, uImax⟩, himax, hcall⟩ := bind_eq_ok hcall
            obtain ⟨⟨v2, en5⟩, hsort, hcall⟩ := bind_eq_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            have hl2' : (EngineRd en4).LvlReads l2 u2 := hrdEq ▸ hl2
            obtain ⟨hpImax, hlImax⟩ := Inv.of_univ_imax hpUnd.inv
              ((hp3.ext.trans hpUnd.ext).lvl hl1) hl2' himax
            obtain ⟨G6, hpSort, hv2R, hGv2⟩ := Inv.of_sort hpImax.inv hlImax hsort
            have hp56 := hpImax.trans hpSort
            have hp16 := hp15.trans hp56
            have hg16 := ((hp2.ghost.trans hp3.ghost hp2.ext).trans hpUnd.ghost (hp2.ext.trans hp3.ext)).trans
              hp56.ghost ((hp2.ext.trans hp3.ext).trans hpUnd.ext)
            have hg26 := (hp3.ghost.trans hpUnd.ghost hp3.ext).trans hp56.ghost (hp3.ext.trans hpUnd.ext)
            have hg36 := hpUnd.ghost.trans hp56.ghost hpUnd.ext
            obtain ⟨info1, hinfo1, hderDt⟩ := hevDt.mono hg16.locals hg16.scopes
            obtain ⟨info2, hinfo2, hderBt⟩ := hevBt.mono hp56.ghost.locals hp56.ghost.scopes
            have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
            subst info1
            have hwhDt6 := Evidence.mono_locals hg26.locals hwhDt
            have hdom6 := Evidence.mono_locals hg36.locals hevD
            have hwhBt6 := Evidence.mono_locals hp56.ghost.locals hwhBt
            refine ⟨G6, hp16, .sort (u1.imax u2), hv2R, fun _ _ => .sort,
              by rw [hGv2]; exact LocalOrigin.Refines.independent _,
              info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
            exact .vPiFull (hderDt Δ' hcur hp' hsc' hu' hpa' (hdomOrigRef Δ' hΔ'))
              (hwhDt6 Δ' hcur (huDtV Δ' hΔ'))
              (hdom6 Δ' hcur (hvOrig2.symm ▸ hΔ'))
              (hp13.sameD.symm ▸ hσBel) hDBel3
              (hderBt Δ' hcur hp' hsc' hu' hpa' hΔ')
              (hwhBt6 Δ' hcur hΔ')
  | neutral hsv' _ _ | lam hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
    rw [hsv] at hsv'; cases hsv'

/-- The `LamType` case of `checked_type.closure`. -/
private theorem checked_type_closure_step_lamtype {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result nbe.V nbe.Fail} {dom env1 body}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) v a) (hbel : a.Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (hcall : Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once
      (Proof.Core.body fs) v en = ok (r, en'))
    (hslot : (EngineRd en).slotVal v = some (.LamType dom env1 body)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ) := by
  rw [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.eq_body] at hcall
  core_opaque dsimp only [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  rw [hslot] at hsv
  cases hsv
  have hsv := hslot
  cases hread with
  | lamType hsv' hDR hrep =>
    rw [hsv] at hsv'; cases hsv'
    rename_i D σ
    have hDBel : D.Below en.d.val := by cases hbel with | lamType h1 _ => exact h1
    have hσBel : σ.Below en.d.val := by cases hbel with | lamType _ h2 => exact h2
    obtain ⟨hDomUs, _, _⟩ := hinv.closureOrigin.2.1 v dom env1 body hsv
    obtain ⟨⟨r0, en1⟩, hctD, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hctDOut⟩ := hc.checked_type hinv hDR hDBel (hDomUs Δ hallow) hctD
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, hctDOut⟩
    | Ok valDt =>
      obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hctDOut
      have huDtV : UsableBy (G.handles.val v) (G1.handles.val valDt) := huDt.trans hDomUs
      obtain ⟨⟨r1, en2⟩, hvsl, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G2, hp2, hvslOut⟩ := hc.value_sort_level hp1.inv hdtR
        (hp1.sameD ▸ hscDt en.d.val hDBel) (huDtV Δ hallow)
        (ValAt.post hp1 ⟨D, hDR, hDBel, hDomUs Δ hallow⟩) hvsl
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp12, hvslOut⟩
      | Ok l1 =>
        obtain ⟨u1, hl1, hwhDt⟩ := hvslOut
        have hDomUs2 : UsableBy (G.handles.val v) (G2.handles.val dom) := by
          rw [hp12.ghost.valOrigin hDR]; exact hDomUs
        have hvOrig2 : G2.handles.val v = G.handles.val v := hp12.ghost.valOrigin (.lamType hsv hDR hrep)
        have hdomV : ValAt G2 Δ (EngineRd en2) en2.d dom :=
          ⟨D, hDR.mono hp12.ext, hp12.sameD ▸ hDBel, hDomUs2 Δ hallow⟩
        obtain ⟨⟨r2, en3⟩, hund, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G3, en2', x, d1, r2', en3', hp3, hxR, hGx, hd1Val, hinvD1, hcc, hfin⟩ :=
          under_spec hp2.inv (hDR.mono hp12.ext) hund
        have hp13 := hp12.trans hp3
        have hvOrig3 : G3.handles.val v = G.handles.val v := hp13.ghost.valOrigin (.lamType hsv hDR hrep)
        have hxUs3 : UsableBy (G.handles.val v) (G3.handles.val x) := hGx.symm ▸ hDomUs2
        have hltBelD1 : (CVal.lamType D σ body).Below d1.val :=
          CVal.Below.mono (by rw [hd1Val, hp12.sameD]; omega) hbel
        have hxBelD1 : (CVal.rigidVar en2.d.val D).Below d1.val :=
          .neutral (.rigid (by rw [hd1Val]; omega) (CVal.Below.mono (by rw [hd1Val, hp12.sameD]; omega) hDBel))
            (fun _ hm => nomatch hm)
        obtain ⟨G4, hp4, hccOut⟩ := hc.checked_type_cc2 hinvD1
          ((Reads.lamType hsv hDR hrep).mono hp13.ext) trivial hxR
          hltBelD1 hxBelD1 (hvOrig3.symm ▸ hallow) (hxUs3 Δ hallow) hcc
        obtain ⟨hpUnd, hrdEq, hr2Spec⟩ := hfin G4 hp4
        have hp14 := hp12.trans hpUnd
        cases r2' with
        | Err e2 =>
          obtain ⟨e2', rfl, hbf⟩ := hr2Spec
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          have hdom4 : ValAt G4 Δ (EngineRd en3') en2.d dom := by
            have h3 := ValAt.post hp3 hdomV
            rw [hp3.sameD] at h3
            exact ValAt.mono hp4.ext hp4.ghost h3
          exact ⟨G4, hp14, binder_failure_failureIn (en := { en3' with d := en2.d }) (u0 := ())
            (FailureIn.of_rd_failure (en := en3') (u := ()) (u' := ()) rfl rfl hccOut) hdom4 hbf⟩
        | Ok l2 =>
          subst hr2Spec
          obtain ⟨u2, B, bt, hl2, hevInst, hevBt, hwhBt⟩ := hccOut
          obtain ⟨⟨lImax, uImax⟩, himax, hcall⟩ := bind_eq_ok hcall
          obtain ⟨⟨v2, en4⟩, hsort, hcall⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          have hl2' : (EngineRd en3).LvlReads l2 u2 := hrdEq ▸ hl2
          obtain ⟨hpImax, hlImax⟩ := Inv.of_univ_imax hpUnd.inv (hpUnd.ext.lvl hl1) hl2' himax
          obtain ⟨G5, hpSort, hv2R, hGv2⟩ := Inv.of_sort hpImax.inv hlImax hsort
          have hp45 := hpImax.trans hpSort
          have hp15 := hp14.trans hp45
          have hjoinRef : ((G3.handles.val v).join (G3.handles.val x)).Refines (G.handles.val v) := by
            intro Δ' hΔ'
            rw [hvOrig3]
            exact (LocalOrigin.join_allows_refines hΔ' (hxUs3 Δ' hΔ')).1
          have hg15 := (hp2.ghost.trans hpUnd.ghost hp2.ext).trans hp45.ghost (hp2.ext.trans hpUnd.ext)
          have hg25 := hpUnd.ghost.trans hp45.ghost hpUnd.ext
          obtain ⟨info1, hinfo1, hderDt⟩ := hevDt.mono hg15.locals hg15.scopes
          obtain ⟨info2, hinfo2, hderBt⟩ := hevBt.mono hp45.ghost.locals hp45.ghost.scopes
          have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
          subst info1
          have hwhDt5 := Evidence.mono_locals hg25.locals hwhDt
          have hinst5 := Evidence.mono_locals hp45.ghost.locals hevInst
          have hwhBt5 := Evidence.mono_locals hp45.ghost.locals hwhBt
          refine ⟨G5, hp15, .sort (u1.imax u2), hv2R, fun _ _ => .sort,
            by rw [hGv2]; exact LocalOrigin.Refines.independent _,
            info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
          exact .vLamTypeFull (hderDt Δ' hcur hp' hsc' hu' hpa' (hDomUs Δ' hΔ'))
            (hwhDt5 Δ' hcur (huDtV Δ' hΔ'))
            (hp12.sameD.symm ▸ hDBel) (hp12.sameD.symm ▸ hσBel)
            (hinst5 Δ' hcur (hjoinRef Δ' hΔ'))
            (hderBt Δ' hcur hp' hsc' hu' hpa' (hjoinRef Δ' hΔ'))
            (hwhBt5 Δ' hcur (hjoinRef Δ' hΔ'))
  | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
    rw [hsv] at hsv'; cases hsv'

/-- Batch D step theorem for `nbe.Engine.checked_type.closure` on `Proof.Core`. -/
theorem checked_type_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckedTypeClosureSpec W
      (Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  intro G Δ en en' v a r hinv hread hbel hallow hcall
  have hcall0 := hcall
  rw [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.eq_body] at hcall
  core_opaque dsimp only [Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Neutral hd sp =>
    cases hread with
    | neutral hsv' hh hsp =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨vs, hbvs⟩ : ∃ vs, SpineHandles (EngineRd en) sp vs := by
        cases hsp with
        | spine hnd hvs _ hall _ => exact ⟨_, _, hnd, hvs, hall⟩
      have hheadUs := hinv.neuOrigin.head_usable hsv hbvs
      have hheadCh := hinv.neuOrigin.head_children_usable hsv hbvs
      have hargUs := (hinv.neuOrigin v hd sp vs hsv hbvs).2.1
      obtain ⟨G1, hp1, hspOut⟩ := hc.spine_type hinv hh
        (fun n ls cls heq => hinv.valsClass v hd sp n ls cls hsv heq)
        hsp hbvs hbel hallow hheadUs hheadCh hargUs hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hspOut
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hspOut
        simp only [↓reduceIte] at hevτ
        exact ⟨τ, htR, hscτ, huτ, hevτ⟩
    | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Lam dom env1 body =>
    exact checked_type_closure_step_lam hc hinv hread hbel hallow hcall0 hsv
  | Pi dom env1 body =>
    exact checked_type_closure_step_pi hc hinv hread hbel hallow hcall0 hsv
  | LamType dom env1 body =>
    exact checked_type_closure_step_lamtype hc hinv hread hbel hallow hcall0 hsv
  | «Sort» l =>
    cases hread with
    | sort hsv' hl =>
      rw [hsv] at hsv'; cases hsv'
      rename_i u
      obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨⟨f1, self1⟩, hdiag, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G, EnginePost.of_fail hinv hdiag, (by receipt)⟩
      | true =>
        simp only [↓reduceIte] at hcall
        have hallowU := (Inv.of_level_allowed hinv hl hb).1
        obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv (.sort hsv hl) hbel hallow hcall
        refine ⟨G1, hp1, ?_⟩
        cases r with
        | Err _ => exact hvtOut
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
          refine ⟨τ, htR, hscτ, huτ, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
            fun Δ' hcur hp' _ _ _ hΔ' => ?_⟩
          exact vtype_sort_full (hevτ Δ' hcur hΔ') (by simpa [Ctx.Allows, hp'] using hallowU)
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | nat hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Nat idx =>
    cases hread with
    | nat hsv' hnat =>
      rw [hsv] at hsv'; cases hsv'
      rename_i k
      obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv (.nat hsv hnat) hbel hallow hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hvtOut
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
        refine ⟨τ, htR, hscτ, huτ, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' => ?_⟩
        exact vtype_nat_full (hevτ Δ' hcur hΔ')
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | str hsv' | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Str e =>
    cases hread with
    | str hsv' =>
      rw [hsv] at hsv'; cases hsv'
      obtain ⟨G1, hp1, hstOut⟩ := string_type_step hinv hcall
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hstOut
      | Ok t =>
        obtain ⟨n, τ, known, named, read, closed, origin, schema⟩ := hstOut
        obtain ⟨text, cell⟩ := hinv.extra.valsStr _ _ hsv
        exact ⟨τ, read, closed.scopedBy, by rw [origin]; exact LocalOrigin.Refines.independent _,
          ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun _ _ _ _ _ _ _ => .vStr (.stringFullSchema known named (schema _ text cell))⟩
    | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | unused hsv' =>
      rw [hsv] at hsv'; cases hsv'
  | Unused =>
    obtain ⟨⟨f1, self1⟩, hdiag, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, EnginePost.of_fail_str hinv hdiag, (by receipt)⟩

/-- Batch D step theorem for `nbe.Engine.checked_type` on `Proof.Core`. -/
theorem checked_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    CheckedTypeSpec W (Proof.Core.checked_type (Proof.Core.body fs)) := by
  rw [Proof.Core.checked_type.eq_body]
  intro G Δ en en' v a r hinv hread hbel hallow hcall
  core_opaque dsimp only [Proof.Core.checked_type.body] at hcall
  obtain ⟨key, hpack, hcall⟩ := bind_eq_ok hcall
  obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
  cases o with
  | some t =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨sc, v', a', τ, hkVal, hv'R, htR, hsc, hu, hev⟩ := hinv.lookupChecked ho
    have hpackVal := pack_val hpack
    rw [hpackVal] at hkVal
    have hvEq : v' = v := UScalar.eq_of_val_eq (by
      have hvLt : v.val < 2 ^ 32 := v.hBounds
      have hv'Lt : v'.val < 2 ^ 32 := v'.hBounds
      have hscLt : sc.val < 2 ^ 32 := sc.hBounds
      have hescLt : en.scope.val < 2 ^ 32 := en.scope.hBounds
      omega)
    have hscEq : sc.val = Δ.scope := by
      have hscLt : sc.val < 2 ^ 32 := sc.hBounds
      have hescLt : en.scope.val < 2 ^ 32 := en.scope.hBounds
      rw [← hinv.frame.scope]
      omega
    subst hvEq
    have haEq : a' = a := Reads.functional hv'R hread
    subst haEq
    exact ⟨G, EnginePost.refl hinv, τ, htR, hsc, hu, hscEq ▸ hev⟩
  | none =>
    obtain ⟨⟨r0, self1⟩, hguard, hcall⟩ := bind_eq_ok hcall
    have hres : ∃ G1, EnginePost W G Δ en self1 G1 ∧
        match r0 with
        | .Err f => FailureIn W G1 Δ self1 f
        | .Ok val =>
          ∃ τ, ReadsVal (EngineRd self1) val τ ∧ ScopedBy a.Below τ ∧
            UsableBy (G.handles.val v) (G1.handles.val val) ∧
            ScopedEvidence W G1 (G.handles.val v) Δ.scope (.vtype .full a τ) := by
      rcases guarded_spec hinv hguard with ⟨rfl, hp, hfG⟩ | ⟨d1, d2, en2, hcc, rfl, hinv1⟩
      · exact ⟨G, hp, hfG⟩
      · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        obtain ⟨G2, hpB, hccOut⟩ := hc.checked_type_c hinv1 hread hbel hallow hcc
        have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
          hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
        refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
        cases r0 with
        | Err _ => exact hccOut
        | Ok val => exact hccOut
    obtain ⟨G1, hp1, hok1⟩ := hres
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨key1, hpack1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨t', ht', hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hok1
      have hvOrig1 : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hread
      have hp2 := hp1.inv.insertChecked ht' ⟨_, v, a, τ, pack_val hpack1,
        hread.mono hp1.ext, hvalR, hscτ, hvOrig1.symm ▸ huτ,
        by rw [hp1.inv.frame.scope, hvOrig1]; exact hevτ⟩
      exact ⟨G1, hp1.trans hp2, τ, hvalR.mono hp2.ext, hscτ, huτ, hevτ⟩


/-! ### Twin replay of `CheckedType` (6 members) -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private noncomputable abbrev checkedHeadTypeMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_head_type.member

/-- `checked_head_type_step` over the twin's pure member. -/
theorem checked_head_type_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hProjType : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun en s st n i check1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.projection_type.index) q (en, s, st, n, i, check1)))
    (hHeadType : ∀ q, AllReplies (LegalReply cl own) q →
      HeadTypeSpec W (fun en h =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.head_type.index) q (en, h)))
    (hCheckConstSrc : ∀ {G Δ en n levels q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant en n levels) q = ok out →
      nbe.Engine.check_constant en n levels = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      CheckedHeadTypeSpec W (fun en h =>
        atCursor (fun arg => (checkedHeadTypeMember arg).evalWith cc (checkedHeadTypeMember arg).entry)
          q (en, h)) := by
  intro q hleg G Δ en en' h ch r hinv hh hbel hallow hheadCh hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedHeadTypeMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_head_type.member.eq_body] at hcall
  cases h with
  | Proj n i s =>
    cases hh with
    | proj hsR =>
      rename_i vs
      have hsBel : vs.Below en.d.val := by
        cases hbel with | neutral h1 _ => cases h1 with | proj h2 => exact h2
      obtain ⟨⟨r0, self1⟩, q1, hct, hcall⟩ := bind_call_ok hcall
      have hq1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hct; exact allReplies_suffix hleg
      obtain ⟨G1, hp1, hctOut⟩ := hCheckedType q hleg hinv hsR hsBel hallow (atCursor_of hct)
      cases r0 with
      | Err e0 =>
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G1, hp1, hctOut⟩
      | Ok val =>
        obtain ⟨st, hstR, hscSt, huSt, hevSt⟩ := hctOut
        have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.valOrigin hsR
        have hallowS1 : (G1.handles.val s).Allows Δ := hsOrig1.symm ▸ hallow
        obtain ⟨G2, hp2, hptOut⟩ := hProjType q1 hq1 hp1.inv (hsR.mono hp1.ext) hstR
          (hp1.sameD ▸ hsBel) (hp1.sameD ▸ hscSt en.d.val hsBel)
          hallowS1 (huSt Δ hallow) (atCursor_of (MBody.evalWith_call_ok hcall))
        have hp12 := hp1.trans hp2
        refine ⟨G2, hp12, ?_⟩
        cases r with
        | Err _ => exact hptOut
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hptOut
          simp only [↓reduceIte] at hevτ
          have hjoinRef : ((G1.handles.val s).join (G1.handles.val val)).Refines (G.handles.val s) := by
            intro Δ' hΔ'
            rw [hsOrig1]
            exact (LocalOrigin.join_allows_refines hΔ' (huSt Δ' hΔ')).1
          obtain ⟨info, hinfo, hderSt⟩ := hevSt.mono hp2.ghost.locals hp2.ghost.scopes
          obtain ⟨info2, hinfo2, hderPt⟩ := hevτ
          have hinfoEq : info2 = info := Option.some.inj (hinfo2.symm.trans hinfo)
          subst hinfoEq
          refine ⟨τ, htR, ?_, huτ.trans hjoinRef, info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
            .headProj (hderSt Δ' hcur hp' hsc' hu' hpa' hΔ')
              (hderPt Δ' hcur hp' hsc' hu' hpa' (hjoinRef Δ' hΔ'))⟩
          intro k hk
          have hsk : vs.Below k := by
            cases hk with | neutral h1 _ => cases h1 with | proj h2 => exact h2
          exact hscτ k ⟨hsk, hscSt k hsk⟩
  | Stuck f =>
    cases hh with
    | stuck hfR _ =>
      rename_i vf _
      have hfBel : vf.Below en.d.val := by
        cases hbel with | neutral h1 _ => cases h1 with | stuck h2 => exact h2
      obtain ⟨G1, hp1, hctOut⟩ := hCheckedType q hleg hinv hfR hfBel hallow (atCursor_of (MBody.evalWith_call_ok hcall))
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hctOut
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, info, hinfo, hder⟩ := hctOut
        refine ⟨τ, htR, ?_, huτ, info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
          .headStuck (hder Δ' hcur hp' hsc' hu' hpa' hΔ')⟩
        intro k hk
        have hfk : vf.Below k := by
          cases hk with | neutral h1 _ => cases h1 with | stuck h2 => exact h2
        exact hscτ k hfk
  | Const n levels cls =>
    cases hh with
    | const hl =>
      rename_i us
      obtain ⟨⟨r0, self1⟩, q1, hchkT, hcall⟩ := bind_body_ok hcall
      have hq1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hchkT; exact allReplies_suffix hleg
      have hchk := hCheckConstSrc hinv hleg (bodyAt_of hchkT)
      obtain ⟨hpC, hself1, hchkOk⟩ := Inv.of_check_constant hinv hl hchk
      cases r0 with
      | Err e0 =>
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G, hpC, (by receipt)⟩
      | Ok u0 =>
        cases hself1 rfl
        obtain ⟨d, hd, hlen, hsafe, hallows, _⟩ := hchkOk rfl
        obtain ⟨G1, hp1, hhtOut⟩ := hHeadType q1 hq1 hinv (.const hl) hbel hallow trivial
          (atCursor_of (MBody.evalWith_call_ok hcall))
        refine ⟨G1, hp1, ?_⟩
        cases r with
        | Err _ => exact hhtOut
        | Ok t =>
          obtain ⟨T, htR, hscT, huT, hevT⟩ := hhtOut
          refine ⟨T, htR, hscT, huT, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
            fun Δ' hcur hp' _ hu' _ hΔ' => ?_⟩
          have hct := (headTy_const_inv (hevT Δ' hcur hΔ')).1
          exact .headConst hd hlen (fun _ => ⟨fun huF => hsafe (by simpa [hu'] using huF),
            fun u huMem => by simpa [Ctx.Allows, hp'] using hallows u huMem⟩) hct
  | Var lv ty =>
    cases hh with
    | rigid htyR =>
      obtain ⟨G1, hp1, hhtOut⟩ := hHeadType q hleg hinv (.rigid htyR) hbel hallow trivial
        (atCursor_of (MBody.evalWith_call_ok hcall))
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hhtOut
      | Ok t =>
        obtain ⟨T, htR, hscT, huT, hevT⟩ := hhtOut
        refine ⟨T, htR, hscT, huT, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' => ?_⟩
        cases hevT Δ' hcur hΔ' with
        | headRigid => exact .headRigid
  | Local lid =>
    cases hh with
    | loc hinfo htyR =>
      obtain ⟨G1, hp1, hhtOut⟩ := hHeadType q hleg hinv (.loc hinfo htyR) hbel hallow trivial
        (atCursor_of (MBody.evalWith_call_ok hcall))
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hhtOut
      | Ok t =>
        obtain ⟨T, htR, hscT, huT, hevT⟩ := hhtOut
        refine ⟨T, htR, hscT, huT, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' => ?_⟩
        cases hevT Δ' hcur hΔ' with
        | headLoc => exact .headLoc
  | Let v tv =>
    cases hh with
    | letVal hvR htvR =>
      obtain ⟨G1, hp1, hhtOut⟩ := hHeadType q hleg hinv (.letVal hvR htvR) hbel hallow hheadCh
        (atCursor_of (MBody.evalWith_call_ok hcall))
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hhtOut
      | Ok t =>
        obtain ⟨T, htR, hscT, huT, hevT⟩ := hhtOut
        refine ⟨T, htR, hscT, huT, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun Δ' hcur _ _ _ _ hΔ' => ?_⟩
        cases hevT Δ' hcur hΔ' with
        | headLet => exact .headLet

private noncomputable abbrev checkedTypeCC0Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member

/-- `checked_type_cc0_step` over the twin's pure member. -/
theorem checked_type_cc0_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en env e check1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, env, e, check1))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      UnderInferFullClosureSpec W (fun c p =>
        atCursor (fun arg => (checkedTypeCC0Member arg).evalWith cc (checkedTypeCC0Member arg).entry)
          q (c, p)) := by
  intro q hleg G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hxBel hoA hEnvUs hxUs hFreeB hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeCC0Member] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.member.eq_body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_lift_ok hcall
  obtain ⟨G1, hp1, hinnerR, huInner⟩ := hinv.of_extend hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hjoinRef : ((G.handles.env env1).join (G.handles.val x)).Refines o := by
    intro Δ' hΔ'
    exact (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1
  have huInnerO : UsableBy o (G1.handles.env inner) := huInner.trans hjoinRef
  have hallowInner : (G1.handles.env inner).Allows Δ := huInnerO Δ hoA
  obtain ⟨G2, hp2, hinfOut⟩ := hInfer q hleg hp1.inv hinnerR
    (hp1.sameD ▸ CEnv.Below.push hσBel hxBel) hallowInner
    (atCursor_of (MBody.evalWith_call_ok hcall))
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r with
  | Err _ => exact hinfOut
  | Ok t =>
    obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hinfOut
    simp only [↓reduceIte] at hevτ
    have hevOrigRef : (evalOrigin W Δ G1.handles inner body).Refines o := by
      intro Δ' hΔ'
      unfold evalOrigin
      split
      · rename_i hfb
        obtain ⟨c0, rfl⟩ := hFreeB hfb
        have hEq : Δ'.context = Δ.context := by
          have hc0 : Δ.context = c0 := hoA
          have hc' : Δ'.context = c0 := hΔ'
          omega
        exact hEq
      · exact huInnerO Δ' hΔ'
    obtain ⟨info, hinfo, hder⟩ := hevτ
    refine ⟨τ, htR, fun k ⟨h1, h2⟩ => hscτ k (CEnv.Below.push h1 h2), huτ.trans hevOrigRef,
      info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
        hder Δ' hcur hp' hsc' hu' hpa' (hevOrigRef Δ' hΔ')⟩

private noncomputable abbrev checkedTypeCC1Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member

/-- `checked_type_cc1_step` over the twin's pure member. -/
theorem checked_type_cc1_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en env e check1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, env, e, check1)))
    (hSourceSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      SourceSortLevelSpec W (fun en v env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.source_sort_level.index) q (en, v, env, e))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeClosure1Spec W (fun c p =>
        atCursor (fun arg => (checkedTypeCC1Member arg).evalWith cc (checkedTypeCC1Member arg).entry)
          q (c, p)) := by
  intro q hleg G Δ en en' env1 body x σ vx o r hinv hrep hxR hσBel hxBel hoA hEnvUs hxUs hFreeB hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeCC1Member] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.member.eq_body] at hcall
  obtain ⟨⟨inner, en1⟩, hext, hcall⟩ := bind_lift_ok hcall
  obtain ⟨G1, hp1, hinnerR, huInner⟩ := hinv.of_extend hrep hxR (hEnvUs Δ hoA) (hxUs Δ hoA) hext
  have hjoinRef : ((G.handles.env env1).join (G.handles.val x)).Refines o := by
    intro Δ' hΔ'
    exact (LocalOrigin.join_allows_refines (hEnvUs Δ' hΔ') (hxUs Δ' hΔ')).1
  have huInnerO : UsableBy o (G1.handles.env inner) := huInner.trans hjoinRef
  have hallowInner : (G1.handles.env inner).Allows Δ := huInnerO Δ hoA
  obtain ⟨⟨r1, en2⟩, q1, hinf, hcall⟩ := bind_call_ok hcall
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinf; exact allReplies_suffix hleg
  obtain ⟨G2, hp2, hinfOut⟩ := hInfer q hleg hp1.inv hinnerR
    (hp1.sameD ▸ CEnv.Below.push hσBel hxBel) hallowInner (atCursor_of hinf)
  have hp12 := hp1.trans hp2
  cases r1 with
  | Err e1 =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G2, hp12, hinfOut⟩
  | Ok val =>
    obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hinfOut
    simp only [↓reduceIte] at hevBt
    have hevOrigRef : (evalOrigin W Δ G1.handles inner body).Refines o := by
      intro Δ' hΔ'
      unfold evalOrigin
      split
      · rename_i hfb
        obtain ⟨c0, rfl⟩ := hFreeB hfb
        have hc0 : Δ.context = c0 := hoA
        have hc' : Δ'.context = c0 := hΔ'
        change Δ'.context = Δ.context; omega
      · exact huInnerO Δ' hΔ'
    have huValO : UsableBy o (G2.handles.val val) := huBt.trans hevOrigRef
    obtain ⟨G3, hp3, hsslOut⟩ := hSourceSortLevel q1 hq1 hp2.inv hbtR
      (hp12.sameD ▸ hscBt en.d.val (CEnv.Below.push hσBel hxBel)) (huValO Δ hoA)
      (EnvAt.post hp2 ⟨σ.push vx, hinnerR, hp1.sameD ▸ CEnv.Below.push hσBel hxBel, hallowInner⟩)
      (infer_out_node (check := true) (hevOrigRef Δ hoA) hevBt)
      (atCursor_of (MBody.evalWith_call_ok hcall))
    refine ⟨G3, hp12.trans hp3, ?_⟩
    cases r with
    | Err _ => exact hsslOut
    | Ok l =>
      obtain ⟨u, hl, hwh⟩ := hsslOut
      obtain ⟨info, hinfo, hderBt⟩ := hevBt.mono hp3.ghost.locals hp3.ghost.scopes
      exact ⟨u, bt, hl,
        ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
          hderBt Δ' hcur hp' hsc' hu' hpa' (hevOrigRef Δ' hΔ')⟩,
        fun Δ' hcur hΔ' => hwh Δ' hcur (huValO Δ' hΔ')⟩

private noncomputable abbrev checkedTypeCC2Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member

/-- `checked_type_cc2_step` over the twin's pure member. -/
theorem checked_type_cc2_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hInstantiate : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun en p a =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (en, p, a)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hValueSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      ValueSortLevelSpec W (fun en v orig =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_sort_level.index) q (en, v, orig))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeClosure2Spec W (fun c p =>
        atCursor (fun arg => (checkedTypeCC2Member arg).evalWith cc (checkedTypeCC2Member arg).entry)
          q (c, p)) := by
  intro q hleg G Δ en en' p x vp vx r hinv hpR hpi hxR hpBel hxBel hallowP hallowX hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeCC2Member] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.member.eq_body] at hcall
  obtain ⟨⟨r0, en1⟩, q1, hinst, hcall⟩ := bind_call_ok hcall
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinst; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hinstOut⟩ := hInstantiate q hleg hinv hpR hpi hxR hpBel hxBel hallowP hallowX (atCursor_of hinst)
  cases r0 with
  | Err e0 =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G1, hp1, hinstOut⟩
  | Ok valB =>
    obtain ⟨B, hBR, hscB, huB, hevB⟩ := hinstOut
    have hjoinA : ((G.handles.val p).join (G.handles.val x)).Allows Δ :=
      (LocalOrigin.join_allows_refines hallowP hallowX).1
    obtain ⟨⟨r1, en2⟩, q2, hct, hcall⟩ := bind_call_ok hcall
    have hq2 : AllReplies (LegalReply cl own) q2 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hct; exact allReplies_suffix hq1
    obtain ⟨G2, hp2, hctOut⟩ := hCheckedType q1 hq1 hp1.inv hBR
      (hp1.sameD ▸ hscB en.d.val ⟨hpBel, hxBel⟩) (huB Δ hjoinA) (atCursor_of hct)
    have hp12 := hp1.trans hp2
    cases r1 with
    | Err e1 =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G2, hp12, hctOut⟩
    | Ok valBt =>
      obtain ⟨bt, hbtR, hscBt, huBt, hevBt⟩ := hctOut
      have huBtJoin : UsableBy ((G.handles.val p).join (G.handles.val x)) (G2.handles.val valBt) :=
        huBt.trans huB
      obtain ⟨G3, hp3, hvslOut⟩ := hValueSortLevel q2 hq2 hp2.inv hbtR
        (hp12.sameD ▸ hscBt en.d.val (hscB en.d.val ⟨hpBel, hxBel⟩)) (huBtJoin Δ hjoinA)
        (ValAt.post hp2 ⟨B, hBR, hp1.sameD ▸ hscB en.d.val ⟨hpBel, hxBel⟩, huB Δ hjoinA⟩)
        (atCursor_of (MBody.evalWith_call_ok hcall))
      refine ⟨G3, hp12.trans hp3, ?_⟩
      cases r with
      | Err _ => exact hvslOut
      | Ok l =>
        obtain ⟨u, hl, hwh⟩ := hvslOut
        obtain ⟨info, hinfo, hderBt⟩ := hevBt.mono hp3.ghost.locals hp3.ghost.scopes
        exact ⟨u, B, bt, hl,
          Evidence.mono_locals (hp2.ghost.trans hp3.ghost hp2.ext).locals hevB,
          ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
            hderBt Δ' hcur hp' hsc' hu' hpa' (huB Δ' hΔ')⟩,
          fun Δ' hcur hΔ' => hwh Δ' hcur (huBtJoin Δ' hΔ')⟩

private noncomputable abbrev checkedTypeClosureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member

/-- The `Neutral` case of the Twin `checked_type.closure` replay. -/
private theorem checked_type_closure_stepP_neutral {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hSpineType : ∀ q, AllReplies (LegalReply cl own) q →
      SpineTypeSpec W (fun en h sp check1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.spine_type.index) q (en, h, sp, check1)))
    (q : Cursor pureSignature) (hleg : AllReplies (LegalReply cl own) q)
    {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {r : core.result.Result nbe.V nbe.Fail} {hd sp}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) v a) (hbel : a.Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (hcall0 : atCursor (fun arg => (checkedTypeClosureMember arg).evalWith cc (checkedTypeClosureMember arg).entry)
        q (v, en) = ok (r, en'))
    (hslot : (EngineRd en).slotVal v = some (.Neutral hd sp)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ) := by
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeClosureMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member.eq_body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  rw [hslot] at hsv
  cases hsv
  have hsv := hslot
  cases hread with
  | neutral hsv' hh hsp =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨vs, hbvs⟩ : ∃ vs, SpineHandles (EngineRd en) sp vs := by
      cases hsp with
      | spine hnd hvs _ hall _ => exact ⟨_, _, hnd, hvs, hall⟩
    have hheadUs := hinv.neuOrigin.head_usable hsv hbvs
    have hheadCh := hinv.neuOrigin.head_children_usable hsv hbvs
    have hargUs := (hinv.neuOrigin v hd sp vs hsv hbvs).2.1
    obtain ⟨G1, hp1, hspOut⟩ := hSpineType q hleg hinv hh
      (fun n ls cls heq => hinv.valsClass v hd sp n ls cls hsv heq)
      hsp hbvs hbel hallow hheadUs hheadCh hargUs (atCursor_of (MBody.evalWith_call_ok hcall))
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => exact hspOut
    | Ok t =>
      obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hspOut
      simp only [↓reduceIte] at hevτ
      exact ⟨τ, htR, hscτ, huτ, hevτ⟩
  | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
    clear hcall; rw [hsv] at hsv'; cases hsv'

/-- The `Lam` case of the Twin `checked_type.closure` replay. -/
private theorem checked_type_closure_stepP_lam {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en env e check1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, env, e, check1)))
    (hSourceSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      SourceSortLevelSpec W (fun en v env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.source_sort_level.index) q (en, v, env, e)))
    (hLamDomain : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hCC0 : ∀ q, AllReplies (LegalReply cl own) q →
      UnderInferFullClosureSpec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) q (c, p)))
    (q : Cursor pureSignature) (hleg : AllReplies (LegalReply cl own) q)
    {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {r : core.result.Result nbe.V nbe.Fail} {dom env1 body}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) v a) (hbel : a.Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (hcall0 : atCursor (fun arg => (checkedTypeClosureMember arg).evalWith cc (checkedTypeClosureMember arg).entry)
        q (v, en) = ok (r, en'))
    (hslot : (EngineRd en).slotVal v = some (.Lam dom env1 body)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ) := by
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeClosureMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member.eq_body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  rw [hslot] at hsv
  cases hsv
  have hsv := hslot
  cases hread with
  | lam hsv' hrep =>
    rw [hsv] at hsv'; cases hsv'
    rename_i σ
    have hσBel : σ.Below en.d.val := by cases hbel with | lam h1 => exact h1
    obtain ⟨hEnvUs, hFreeD, hFreeB⟩ := hinv.closureOrigin.1 v dom env1 body (.inl hsv)
    have hdomOrigRef : (evalOrigin W Δ G.handles env1 dom).Refines (G.handles.val v) := by
      intro Δ' hΔ'
      unfold evalOrigin
      split
      · rename_i hfd
        obtain ⟨c0, hvc⟩ := hFreeD hfd
        rw [hvc] at hallow hΔ'
        change Δ.context = c0 at hallow
        change Δ'.context = c0 at hΔ'
        change Δ'.context = Δ.context; omega
      · exact hEnvUs Δ' hΔ'
    obtain ⟨⟨r0, en1⟩, q1, hinfD, hcall⟩ := bind_call_ok hcall
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfD; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hinfDOut⟩ := hInfer q hleg hinv hrep hσBel (hEnvUs Δ hallow) (atCursor_of hinfD)
    cases r0 with
    | Err e0 =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G1, hp1, hinfDOut⟩
    | Ok valDt =>
      obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDOut
      simp only [↓reduceIte] at hevDt
      have huDtV : UsableBy (G.handles.val v) (G1.handles.val valDt) := huDt.trans hdomOrigRef
      obtain ⟨⟨r1, en2⟩, q2, hssl, hcall⟩ := bind_call_ok hcall
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hssl; exact allReplies_suffix hq1
      obtain ⟨G2, hp2, hsslOut⟩ := hSourceSortLevel q1 hq1 hp1.inv hdtR
        (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtV Δ hallow)
        (EnvAt.post hp1 ⟨σ, hrep, hσBel, hEnvUs Δ hallow⟩)
        (infer_out_node (check := true) (hdomOrigRef Δ hallow) hevDt) (atCursor_of hssl)
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G2, hp12, hsslOut⟩
      | Ok l1 =>
        obtain ⟨u1, _, hwhDt⟩ := hsslOut
        obtain ⟨⟨r2, en3⟩, q3, hldom, hcall⟩ := bind_call_ok hcall
        have hq3 : AllReplies (LegalReply cl own) q3 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hldom; exact allReplies_suffix hq2
        have hvOrig2 : G2.handles.val v = G.handles.val v := hp12.ghost.valOrigin (.lam hsv hrep)
        obtain ⟨G3, hp3, hldomOut⟩ := hLamDomain q2 hq2 hp2.inv ((Reads.lam hsv hrep).mono hp12.ext)
          (.inl ⟨dom, σ, body, rfl⟩) (hp12.sameD ▸ hbel) (hvOrig2.symm ▸ hallow) (atCursor_of hldom)
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err e2 =>
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          exact ⟨G3, hp13, hldomOut⟩
        | Ok valD =>
          obtain ⟨D, hDR, hscD, huD, hevD⟩ := hldomOut
          have huDV : UsableBy (G.handles.val v) (G3.handles.val valD) := hvOrig2 ▸ huD
          have hDBel3 : D.Below en3.d.val := hp13.sameD ▸ hscD en.d.val hbel
          have hdomV : ValAt G3 Δ (EngineRd en3) en3.d valD := ⟨D, hDR, hDBel3, huDV Δ hallow⟩
          obtain ⟨⟨r3, en4⟩, q4, hund, hcall⟩ := MBody.evalWith_bind_ok hcall
          obtain ⟨G4, en3', x, d1, r3', en4', qMid, hp4, hxR, hGx, hd1Val, hinvD1, hcc, hfin⟩ :=
            under_evalWith_spec (cc := cc)
              (call := fun e d xv => MBody.call
                (I := Fin 149)
                (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
                (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
                Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index
                ((env1, body), { e with d := d }, xv))
              hp3.inv hDR hund
          have hp14 := hp13.trans hp4
          have hEnvUs4 : UsableBy (G.handles.val v) (G4.handles.env env1) := by
            rw [hp14.ghost.envOrigin hrep]; exact hEnvUs
          have hxUs4 : UsableBy (G.handles.val v) (G4.handles.val x) := hGx.symm ▸ huDV
          have hσBelD1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
          have hxBelD1 : (CVal.rigidVar en3.d.val D).Below d1.val :=
            .neutral (.rigid (by rw [hd1Val]; omega) (CVal.Below.mono (by rw [hd1Val]; omega) hDBel3))
              (fun _ hm => nomatch hm)
          obtain ⟨G5, hp5, hccOut⟩ := hCC0 q3 hq3 hinvD1 (hrep.mono hp14.ext) hxR
            hσBelD1 hxBelD1 hallow hEnvUs4 hxUs4 hFreeB (atCursor_of (MBody.evalWith_call_ok hcc))
          obtain ⟨hpUnd, hrdEq, hr3Spec⟩ := hfin G5 hp5
          have hp15 := hp13.trans hpUnd
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          cases r3' with
          | Err e3 =>
            obtain ⟨e3', rfl, hbf⟩ := hr3Spec
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
            have hdom5 : ValAt G5 Δ (EngineRd en4') en3.d valD := by
              have h4 := ValAt.post hp4 hdomV
              rw [hp4.sameD] at h4
              exact ValAt.mono hp5.ext hp5.ghost h4
            exact ⟨G5, hp15, binder_failure_failureIn (en := { en4' with d := en3.d }) (u0 := ())
              (FailureIn.of_rd_failure (en := en4') (u := ()) (u' := ()) rfl rfl hccOut) hdom5 hbf⟩
          | Ok valBt =>
            subst hr3Spec
            obtain ⟨bt, _, _, _, hevBt⟩ := hccOut
            obtain ⟨⟨v2, en5⟩, hpush, hcall'⟩ := bind_eq_ok hcall'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
            have hDR5 : ReadsVal (EngineRd en4) valD D := hDR.mono (hpUnd.ext)
            have hrep5 : EnvRep (EngineRd en4) env1 σ := hrep.mono hp15.ext
            have huD5 : UsableBy (G.handles.val v) (G5.handles.val valD) := by
              rw [hpUnd.ghost.valOrigin hDR]; exact huDV
            have huEnv5 : UsableBy (G.handles.val v) (G5.handles.env env1) := by
              rw [hp15.ghost.envOrigin hrep]; exact hEnvUs
            obtain ⟨G6, hp6, hv2R, hGv2⟩ := Inv.of_push_lamType hpUnd.inv hDR5 hrep5 hpush huD5 huEnv5 hFreeB
              (hinv.closureOrigin.2.2.1 v dom env1 body (.inl hsv)).2
            have hp16 := hp15.trans hp6
            have hg16 := ((hp2.ghost.trans hp3.ghost hp2.ext).trans hpUnd.ghost (hp2.ext.trans hp3.ext)).trans
              hp6.ghost (hp2.ext.trans hp3.ext |>.trans hpUnd.ext)
            have hg26 := (hp3.ghost.trans hpUnd.ghost hp3.ext).trans hp6.ghost (hp3.ext.trans hpUnd.ext)
            have hg36 := hpUnd.ghost.trans hp6.ghost hpUnd.ext
            obtain ⟨info1, hinfo1, hderDt⟩ := hevDt.mono hg16.locals hg16.scopes
            obtain ⟨info2, hinfo2, hderBt⟩ := hevBt.mono hp6.ghost.locals hp6.ghost.scopes
            have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
            subst info1
            have hwhDt6 := Evidence.mono_locals hg26.locals hwhDt
            have hdom6 := Evidence.mono_locals hg36.locals hevD
            refine ⟨G6, hp16, .lamType D σ body, hv2R,
              fun k hk => .lamType (hscD k hk) (by cases hk with | lam h1 => exact h1),
              by rw [hGv2]; exact LocalOrigin.Refines.refl _,
              info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
            exact .vLamFull (hderDt Δ' hcur hp' hsc' hu' hpa' (hdomOrigRef Δ' hΔ'))
              (hwhDt6 Δ' hcur (huDtV Δ' hΔ'))
              (hdom6 Δ' hcur (hvOrig2.symm ▸ hΔ'))
              (hp13.sameD.symm ▸ hσBel) hDBel3
              (hderBt Δ' hcur hp' hsc' hu' hpa' hΔ')
  | neutral hsv' _ _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
    clear hcall; rw [hsv] at hsv'; cases hsv'

/-- The `Pi` case of the Twin `checked_type.closure` replay. -/
private theorem checked_type_closure_stepP_pi {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en env e check1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, env, e, check1)))
    (hSourceSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      SourceSortLevelSpec W (fun en v env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.source_sort_level.index) q (en, v, env, e)))
    (hLamDomain : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hCC1 : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeClosure1Spec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index) q (c, p)))
    (hImaxSrc : ∀ {G Δ en l1 l2 q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u l1 l2) q = ok out →
      term.Universes.imax en.s.u l1 l2 = ok out)
    (q : Cursor pureSignature) (hleg : AllReplies (LegalReply cl own) q)
    {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {r : core.result.Result nbe.V nbe.Fail} {dom env1 body}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) v a) (hbel : a.Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (hcall0 : atCursor (fun arg => (checkedTypeClosureMember arg).evalWith cc (checkedTypeClosureMember arg).entry)
        q (v, en) = ok (r, en'))
    (hslot : (EngineRd en).slotVal v = some (.Pi dom env1 body)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ) := by
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeClosureMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member.eq_body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  rw [hslot] at hsv
  cases hsv
  have hsv := hslot
  cases hread with
  | pi hsv' hrep =>
    rw [hsv] at hsv'; cases hsv'
    rename_i σ
    have hσBel : σ.Below en.d.val := by cases hbel with | pi h1 => exact h1
    obtain ⟨hEnvUs, hFreeD, hFreeB⟩ := hinv.closureOrigin.1 v dom env1 body (.inr hsv)
    have hdomOrigRef : (evalOrigin W Δ G.handles env1 dom).Refines (G.handles.val v) := by
      intro Δ' hΔ'
      unfold evalOrigin
      split
      · rename_i hfd
        obtain ⟨c0, hvc⟩ := hFreeD hfd
        rw [hvc] at hallow hΔ'
        change Δ.context = c0 at hallow
        change Δ'.context = c0 at hΔ'
        change Δ'.context = Δ.context; omega
      · exact hEnvUs Δ' hΔ'
    obtain ⟨⟨r0, en1⟩, q1, hinfD, hcall⟩ := bind_call_ok hcall
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinfD; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hinfDOut⟩ := hInfer q hleg hinv hrep hσBel (hEnvUs Δ hallow) (atCursor_of hinfD)
    cases r0 with
    | Err e0 =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G1, hp1, hinfDOut⟩
    | Ok valDt =>
      obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hinfDOut
      simp only [↓reduceIte] at hevDt
      have huDtV : UsableBy (G.handles.val v) (G1.handles.val valDt) := huDt.trans hdomOrigRef
      obtain ⟨⟨r1, en2⟩, q2, hssl, hcall⟩ := bind_call_ok hcall
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hssl; exact allReplies_suffix hq1
      obtain ⟨G2, hp2, hsslOut⟩ := hSourceSortLevel q1 hq1 hp1.inv hdtR
        (hp1.sameD ▸ hscDt en.d.val hσBel) (huDtV Δ hallow)
        (EnvAt.post hp1 ⟨σ, hrep, hσBel, hEnvUs Δ hallow⟩)
        (infer_out_node (check := true) (hdomOrigRef Δ hallow) hevDt) (atCursor_of hssl)
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G2, hp12, hsslOut⟩
      | Ok l1 =>
        obtain ⟨u1, hl1, hwhDt⟩ := hsslOut
        obtain ⟨⟨r2, en3⟩, q3, hldom, hcall⟩ := bind_call_ok hcall
        have hq3 : AllReplies (LegalReply cl own) q3 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hldom; exact allReplies_suffix hq2
        have hvOrig2 : G2.handles.val v = G.handles.val v := hp12.ghost.valOrigin (.pi hsv hrep)
        obtain ⟨G3, hp3, hldomOut⟩ := hLamDomain q2 hq2 hp2.inv ((Reads.pi hsv hrep).mono hp12.ext)
          (.inr trivial) (hp12.sameD ▸ hbel) (hvOrig2.symm ▸ hallow) (atCursor_of hldom)
        have hp13 := hp12.trans hp3
        cases r2 with
        | Err e2 =>
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          exact ⟨G3, hp13, hldomOut⟩
        | Ok valD =>
          obtain ⟨D, hDR, hscD, huD, hevD⟩ := hldomOut
          have huDV : UsableBy (G.handles.val v) (G3.handles.val valD) := hvOrig2 ▸ huD
          have hDBel3 : D.Below en3.d.val := hp13.sameD ▸ hscD en.d.val hbel
          have hdomV : ValAt G3 Δ (EngineRd en3) en3.d valD := ⟨D, hDR, hDBel3, huDV Δ hallow⟩
          obtain ⟨⟨r3, en4⟩, q4, hund, hcall⟩ := MBody.evalWith_bind_ok hcall
          obtain ⟨G4, en3', x, d1, r3', en4', qMid, hp4, hxR, hGx, hd1Val, hinvD1, hcc, hfin⟩ :=
            under_evalWith_spec (cc := cc)
              (call := fun e d xv => MBody.call
                (I := Fin 149)
                (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
                (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
                Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index
                ((env1, body), { e with d := d }, xv))
              hp3.inv hDR hund
          have hp14 := hp13.trans hp4
          have hEnvUs4 : UsableBy (G.handles.val v) (G4.handles.env env1) := by
            rw [hp14.ghost.envOrigin hrep]; exact hEnvUs
          have hxUs4 : UsableBy (G.handles.val v) (G4.handles.val x) := hGx.symm ▸ huDV
          have hσBelD1 : σ.Below d1.val := CEnv.Below.mono (by rw [hd1Val, hp13.sameD]; omega) hσBel
          have hxBelD1 : (CVal.rigidVar en3.d.val D).Below d1.val :=
            .neutral (.rigid (by rw [hd1Val]; omega) (CVal.Below.mono (by rw [hd1Val]; omega) hDBel3))
              (fun _ hm => nomatch hm)
          obtain ⟨G5, hp5, hccOut⟩ := hCC1 q3 hq3 hinvD1 (hrep.mono hp14.ext) hxR
            hσBelD1 hxBelD1 hallow hEnvUs4 hxUs4 hFreeB (atCursor_of (MBody.evalWith_call_ok hcc))
          obtain ⟨hpUnd, hrdEq, hr3Spec⟩ := hfin G5 hp5
          have hp15 := hp13.trans hpUnd
          have hq4 : AllReplies (LegalReply cl own) q4 := by
            obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hund; exact allReplies_suffix hq3
          cases r3' with
          | Err e3 =>
            obtain ⟨e3', rfl, hbf⟩ := hr3Spec
            obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
            have hdom5 : ValAt G5 Δ (EngineRd en4') en3.d valD := by
              have h4 := ValAt.post hp4 hdomV
              rw [hp4.sameD] at h4
              exact ValAt.mono hp5.ext hp5.ghost h4
            exact ⟨G5, hp15, binder_failure_failureIn (en := { en4' with d := en3.d }) (u0 := ())
              (FailureIn.of_rd_failure (en := en4') (u := ()) (u' := ()) rfl rfl hccOut) hdom5 hbf⟩
          | Ok l2 =>
            subst hr3Spec
            obtain ⟨u2, bt, hl2, hevBt, hwhBt⟩ := hccOut
            obtain ⟨⟨lImax, uImax⟩, q5, himaxT, hcall⟩ := bind_body_ok hcall
            have himax := hImaxSrc hpUnd.inv hq4 (bodyAt_of himaxT)
            obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
            obtain ⟨⟨v2, en5⟩, hsort, hcall'⟩ := bind_eq_ok hcall'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
            have hl2' : (EngineRd en4).LvlReads l2 u2 := hrdEq ▸ hl2
            obtain ⟨hpImax, hlImax⟩ := Inv.of_univ_imax hpUnd.inv
              ((hp3.ext.trans hpUnd.ext).lvl hl1) hl2' himax
            obtain ⟨G6, hpSort, hv2R, hGv2⟩ := Inv.of_sort hpImax.inv hlImax hsort
            have hp56 := hpImax.trans hpSort
            have hp16 := hp15.trans hp56
            have hg16 := ((hp2.ghost.trans hp3.ghost hp2.ext).trans hpUnd.ghost (hp2.ext.trans hp3.ext)).trans
              hp56.ghost ((hp2.ext.trans hp3.ext).trans hpUnd.ext)
            have hg26 := (hp3.ghost.trans hpUnd.ghost hp3.ext).trans hp56.ghost (hp3.ext.trans hpUnd.ext)
            have hg36 := hpUnd.ghost.trans hp56.ghost hpUnd.ext
            obtain ⟨info1, hinfo1, hderDt⟩ := hevDt.mono hg16.locals hg16.scopes
            obtain ⟨info2, hinfo2, hderBt⟩ := hevBt.mono hp56.ghost.locals hp56.ghost.scopes
            have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
            subst info1
            have hwhDt6 := Evidence.mono_locals hg26.locals hwhDt
            have hdom6 := Evidence.mono_locals hg36.locals hevD
            have hwhBt6 := Evidence.mono_locals hp56.ghost.locals hwhBt
            refine ⟨G6, hp16, .sort (u1.imax u2), hv2R, fun _ _ => .sort,
              by rw [hGv2]; exact LocalOrigin.Refines.independent _,
              info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
            exact .vPiFull (hderDt Δ' hcur hp' hsc' hu' hpa' (hdomOrigRef Δ' hΔ'))
              (hwhDt6 Δ' hcur (huDtV Δ' hΔ'))
              (hdom6 Δ' hcur (hvOrig2.symm ▸ hΔ'))
              (hp13.sameD.symm ▸ hσBel) hDBel3
              (hderBt Δ' hcur hp' hsc' hu' hpa' hΔ')
              (hwhBt6 Δ' hcur hΔ')
  | neutral hsv' _ _ | lam hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
    clear hcall; rw [hsv] at hsv'; cases hsv'

/-- The `LamType` case of the Twin `checked_type.closure` replay. -/
private theorem checked_type_closure_stepP_lamtype {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hValueSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      ValueSortLevelSpec W (fun en v orig =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_sort_level.index) q (en, v, orig)))
    (hCC2 : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeClosure2Spec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) q (c, p)))
    (hImaxSrc : ∀ {G Δ en l1 l2 q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u l1 l2) q = ok out →
      term.Universes.imax en.s.u l1 l2 = ok out)
    (q : Cursor pureSignature) (hleg : AllReplies (LegalReply cl own) q)
    {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {r : core.result.Result nbe.V nbe.Fail} {dom env1 body}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) v a) (hbel : a.Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (hcall0 : atCursor (fun arg => (checkedTypeClosureMember arg).evalWith cc (checkedTypeClosureMember arg).entry)
        q (v, en) = ok (r, en'))
    (hslot : (EngineRd en).slotVal v = some (.LamType dom env1 body)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ) := by
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeClosureMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member.eq_body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  rw [hslot] at hsv
  cases hsv
  have hsv := hslot
  cases hread with
  | lamType hsv' hDR hrep =>
    rw [hsv] at hsv'; cases hsv'
    rename_i D σ
    have hDBel : D.Below en.d.val := by cases hbel with | lamType h1 _ => exact h1
    have hσBel : σ.Below en.d.val := by cases hbel with | lamType _ h2 => exact h2
    obtain ⟨hDomUs, _, _⟩ := hinv.closureOrigin.2.1 v dom env1 body hsv
    obtain ⟨⟨r0, en1⟩, q1, hctD, hcall⟩ := bind_call_ok hcall
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hctD; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hctDOut⟩ := hCheckedType q hleg hinv hDR hDBel (hDomUs Δ hallow) (atCursor_of hctD)
    cases r0 with
    | Err e0 =>
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G1, hp1, hctDOut⟩
    | Ok valDt =>
      obtain ⟨dt, hdtR, hscDt, huDt, hevDt⟩ := hctDOut
      have huDtV : UsableBy (G.handles.val v) (G1.handles.val valDt) := huDt.trans hDomUs
      obtain ⟨⟨r1, en2⟩, q2, hvsl, hcall⟩ := bind_call_ok hcall
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvsl; exact allReplies_suffix hq1
      obtain ⟨G2, hp2, hvslOut⟩ := hValueSortLevel q1 hq1 hp1.inv hdtR
        (hp1.sameD ▸ hscDt en.d.val hDBel) (huDtV Δ hallow)
        (ValAt.post hp1 ⟨D, hDR, hDBel, hDomUs Δ hallow⟩) (atCursor_of hvsl)
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e1 =>
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        exact ⟨G2, hp12, hvslOut⟩
      | Ok l1 =>
        obtain ⟨u1, hl1, hwhDt⟩ := hvslOut
        have hDomUs2 : UsableBy (G.handles.val v) (G2.handles.val dom) := by
          rw [hp12.ghost.valOrigin hDR]; exact hDomUs
        have hvOrig2 : G2.handles.val v = G.handles.val v := hp12.ghost.valOrigin (.lamType hsv hDR hrep)
        have hdomV : ValAt G2 Δ (EngineRd en2) en2.d dom :=
          ⟨D, hDR.mono hp12.ext, hp12.sameD ▸ hDBel, hDomUs2 Δ hallow⟩
        obtain ⟨⟨r2, en3⟩, q3, hund, hcall⟩ := MBody.evalWith_bind_ok hcall
        obtain ⟨G3, en2', x, d1, r2', en3', qMid, hp3, hxR, hGx, hd1Val, hinvD1, hcc, hfin⟩ :=
          under_evalWith_spec (cc := cc)
            (call := fun e d xv => MBody.call
              (I := Fin 149)
              (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
              (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
              Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index
              (v, { e with d := d }, xv))
            hp2.inv (hDR.mono hp12.ext) hund
        have hp13 := hp12.trans hp3
        have hvOrig3 : G3.handles.val v = G.handles.val v := hp13.ghost.valOrigin (.lamType hsv hDR hrep)
        have hxUs3 : UsableBy (G.handles.val v) (G3.handles.val x) := hGx.symm ▸ hDomUs2
        have hltBelD1 : (CVal.lamType D σ body).Below d1.val :=
          CVal.Below.mono (by rw [hd1Val, hp12.sameD]; omega) hbel
        have hxBelD1 : (CVal.rigidVar en2.d.val D).Below d1.val :=
          .neutral (.rigid (by rw [hd1Val]; omega) (CVal.Below.mono (by rw [hd1Val, hp12.sameD]; omega) hDBel))
            (fun _ hm => nomatch hm)
        obtain ⟨G4, hp4, hccOut⟩ := hCC2 q2 hq2 hinvD1
          ((Reads.lamType hsv hDR hrep).mono hp13.ext) trivial hxR
          hltBelD1 hxBelD1 (hvOrig3.symm ▸ hallow) (hxUs3 Δ hallow)
          (atCursor_of (MBody.evalWith_call_ok hcc))
        obtain ⟨hpUnd, hrdEq, hr2Spec⟩ := hfin G4 hp4
        have hp14 := hp12.trans hpUnd
        have hq3 : AllReplies (LegalReply cl own) q3 := by
          obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hund; exact allReplies_suffix hq2
        cases r2' with
        | Err e2 =>
          obtain ⟨e2', rfl, hbf⟩ := hr2Spec
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          have hdom4 : ValAt G4 Δ (EngineRd en3') en2.d dom := by
            have h3 := ValAt.post hp3 hdomV
            rw [hp3.sameD] at h3
            exact ValAt.mono hp4.ext hp4.ghost h3
          exact ⟨G4, hp14, binder_failure_failureIn (en := { en3' with d := en2.d }) (u0 := ())
            (FailureIn.of_rd_failure (en := en3') (u := ()) (u' := ()) rfl rfl hccOut) hdom4 hbf⟩
        | Ok l2 =>
          subst hr2Spec
          obtain ⟨u2, B, bt, hl2, hevInst, hevBt, hwhBt⟩ := hccOut
          obtain ⟨⟨lImax, uImax⟩, q4, himaxT, hcall⟩ := bind_body_ok hcall
          have himax := hImaxSrc hpUnd.inv hq3 (bodyAt_of himaxT)
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          obtain ⟨⟨v2, en4⟩, hsort, hcall'⟩ := bind_eq_ok hcall'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
          have hl2' : (EngineRd en3).LvlReads l2 u2 := hrdEq ▸ hl2
          obtain ⟨hpImax, hlImax⟩ := Inv.of_univ_imax hpUnd.inv (hpUnd.ext.lvl hl1) hl2' himax
          obtain ⟨G5, hpSort, hv2R, hGv2⟩ := Inv.of_sort hpImax.inv hlImax hsort
          have hp45 := hpImax.trans hpSort
          have hp15 := hp14.trans hp45
          have hjoinRef : ((G3.handles.val v).join (G3.handles.val x)).Refines (G.handles.val v) := by
            intro Δ' hΔ'
            rw [hvOrig3]
            exact (LocalOrigin.join_allows_refines hΔ' (hxUs3 Δ' hΔ')).1
          have hg15 := (hp2.ghost.trans hpUnd.ghost hp2.ext).trans hp45.ghost (hp2.ext.trans hpUnd.ext)
          have hg25 := hpUnd.ghost.trans hp45.ghost hpUnd.ext
          obtain ⟨info1, hinfo1, hderDt⟩ := hevDt.mono hg15.locals hg15.scopes
          obtain ⟨info2, hinfo2, hderBt⟩ := hevBt.mono hp45.ghost.locals hp45.ghost.scopes
          have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
          subst info1
          have hwhDt5 := Evidence.mono_locals hg25.locals hwhDt
          have hinst5 := Evidence.mono_locals hp45.ghost.locals hevInst
          have hwhBt5 := Evidence.mono_locals hp45.ghost.locals hwhBt
          refine ⟨G5, hp15, .sort (u1.imax u2), hv2R, fun _ _ => .sort,
            by rw [hGv2]; exact LocalOrigin.Refines.independent _,
            info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
          exact .vLamTypeFull (hderDt Δ' hcur hp' hsc' hu' hpa' (hDomUs Δ' hΔ'))
            (hwhDt5 Δ' hcur (huDtV Δ' hΔ'))
            (hp12.sameD.symm ▸ hDBel) (hp12.sameD.symm ▸ hσBel)
            (hinst5 Δ' hcur (hjoinRef Δ' hΔ'))
            (hderBt Δ' hcur hp' hsc' hu' hpa' (hjoinRef Δ' hΔ'))
            (hwhBt5 Δ' hcur (hjoinRef Δ' hΔ'))
  | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | sort hsv' _ | nat hsv' _ | str hsv' | unused hsv' =>
    clear hcall; rw [hsv] at hsv'; cases hsv'

/-- The `Sort` case of the Twin `checked_type.closure` replay. -/
private theorem checked_type_closure_stepP_sort {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hValueType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hLevelAllowedSrc : ∀ {G Δ en l p q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed en.s.u l p) q = ok out →
      term.Universes.level_allowed en.s.u l p = ok out)
    (q : Cursor pureSignature) (hleg : AllReplies (LegalReply cl own) q)
    {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {r : core.result.Result nbe.V nbe.Fail} {l}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) v a) (hbel : a.Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (hcall0 : atCursor (fun arg => (checkedTypeClosureMember arg).evalWith cc (checkedTypeClosureMember arg).entry)
        q (v, en) = ok (r, en'))
    (hslot : (EngineRd en).slotVal v = some (.«Sort» l)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ) := by
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeClosureMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member.eq_body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  rw [hslot] at hsv
  cases hsv
  have hsv := hslot
  cases hread with
  | sort hsv' hl =>
    rw [hsv] at hsv'; cases hsv'
    rename_i u
    obtain ⟨b, q1, hbT, hcall⟩ := bind_body_ok hcall
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u', rfl⟩ := body_prefix _ _ hbT; exact allReplies_suffix hleg
    have hb := hLevelAllowedSrc hinv hleg (bodyAt_of hbT)
    cases b with
    | false =>
      dsimp only [Bool.false_eq_true, ↓reduceDIte] at hcall
      obtain ⟨_, _, _, hcall⟩ := bind_body_ok hcall
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨⟨f1, self1⟩, hdiag, hcall'⟩ := bind_eq_ok hcall'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G, EnginePost.of_fail hinv hdiag, (by receipt)⟩
    | true =>
      dsimp only [↓reduceDIte] at hcall
      have hallowU := (Inv.of_level_allowed hinv hl hb).1
      obtain ⟨G1, hp1, hvtOut⟩ := hValueType q1 hq1 hinv (.sort hsv hl) hbel hallow
        (atCursor_of (MBody.evalWith_call_ok hcall))
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => exact hvtOut
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
        refine ⟨τ, htR, hscτ, huτ, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
          fun Δ' hcur hp' _ _ _ hΔ' => ?_⟩
        exact vtype_sort_full (hevτ Δ' hcur hΔ') (by simpa [Ctx.Allows, hp'] using hallowU)
  | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | nat hsv' _ | str hsv' | unused hsv' =>
    clear hcall; rw [hsv] at hsv'; cases hsv'

/-- The `Nat` case of the Twin `checked_type.closure` replay. -/
private theorem checked_type_closure_stepP_nat {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hValueType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (q : Cursor pureSignature) (hleg : AllReplies (LegalReply cl own) q)
    {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {r : core.result.Result nbe.V nbe.Fail} {idx}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) v a) (hbel : a.Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (hcall0 : atCursor (fun arg => (checkedTypeClosureMember arg).evalWith cc (checkedTypeClosureMember arg).entry)
        q (v, en) = ok (r, en'))
    (hslot : (EngineRd en).slotVal v = some (.Nat idx)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ) := by
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeClosureMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member.eq_body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  rw [hslot] at hsv
  cases hsv
  have hsv := hslot
  cases hread with
  | nat hsv' hnat =>
    rw [hsv] at hsv'; cases hsv'
    rename_i k
    obtain ⟨G1, hp1, hvtOut⟩ := hValueType q hleg hinv (.nat hsv hnat) hbel hallow
      (atCursor_of (MBody.evalWith_call_ok hcall))
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => exact hvtOut
    | Ok t =>
      obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
      refine ⟨τ, htR, hscτ, huτ, ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
        fun Δ' hcur _ _ _ _ hΔ' => ?_⟩
      exact vtype_nat_full (hevτ Δ' hcur hΔ')
  | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | str hsv' | unused hsv' =>
    clear hcall; rw [hsv] at hsv'; cases hsv'

/-- The `Str` case of the Twin `checked_type.closure` replay. -/
private theorem checked_type_closure_stepP_str {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hStringTypeSrc : ∀ {G Δ en q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type en) q = ok out →
      nbe.Engine.string_type en = ok out)
    (q : Cursor pureSignature) (hleg : AllReplies (LegalReply cl own) q)
    {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {r : core.result.Result nbe.V nbe.Fail} {e}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) v a) (hbel : a.Below en.d.val)
    (hcall0 : atCursor (fun arg => (checkedTypeClosureMember arg).evalWith cc (checkedTypeClosureMember arg).entry)
        q (v, en) = ok (r, en'))
    (hslot : (EngineRd en).slotVal v = some (.Str e)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ) := by
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeClosureMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member.eq_body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  rw [hslot] at hsv
  cases hsv
  have hsv := hslot
  cases hread with
  | str hsv' =>
    rw [hsv] at hsv'; cases hsv'
    have hstSrc := hStringTypeSrc hinv hleg (bodyAt_of (MBody.evalWith_ofBody_ok hcall))
    obtain ⟨G1, hp1, hstOut⟩ := string_type_step hinv hstSrc
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => exact hstOut
    | Ok t =>
      obtain ⟨n, τ, known, named, read, closed, origin, schema⟩ := hstOut
      obtain ⟨text, cell⟩ := hinv.extra.valsStr _ _ hsv
      exact ⟨τ, read, closed.scopedBy, by rw [origin]; exact LocalOrigin.Refines.independent _,
        ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry,
        fun _ _ _ _ _ _ _ => .vStr (.stringFullSchema known named (schema _ text cell))⟩
  | neutral hsv' _ _ | lam hsv' _ | pi hsv' _ | lamType hsv' _ _ | sort hsv' _ | nat hsv' _ | unused hsv' =>
    clear hcall; rw [hsv] at hsv'; cases hsv'

/-- The `Unused` case of the Twin `checked_type.closure` replay. -/
private theorem checked_type_closure_stepP_unused {W : World}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (q : Cursor pureSignature)
    {G Δ} {en en' : nbe.Engine} {v : nbe.V} {a : CVal} {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (hcall0 : atCursor (fun arg => (checkedTypeClosureMember arg).evalWith cc (checkedTypeClosureMember arg).entry)
        q (v, en) = ok (r, en'))
    (hslot : (EngineRd en).slotVal v = some (.Unused)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          ScopedEvidence W G' (G.handles.val v) Δ.scope (.vtype .full a τ) := by
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeClosureMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.member.eq_body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_lift_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  rw [hslot] at hsv
  cases hsv
  have hsv := hslot
  obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
  obtain ⟨⟨f1, self1⟩, hdiag, hcall'⟩ := bind_eq_ok hcall'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
  exact ⟨G, EnginePost.of_fail_str hinv hdiag, (by receipt)⟩

private noncomputable abbrev checkedTypeMember :=
Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.member

/-- `checked_type_closure_step` over the twin's pure member. -/
theorem checked_type_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hSpineType : ∀ q, AllReplies (LegalReply cl own) q →
      SpineTypeSpec W (fun en h sp check1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.spine_type.index) q (en, h, sp, check1)))
    (hInfer : ∀ q, AllReplies (LegalReply cl own) q →
      InferSpec W (fun en env e check1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.infer.index) q (en, env, e, check1)))
    (hSourceSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      SourceSortLevelSpec W (fun en v env e =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.source_sort_level.index) q (en, v, env, e)))
    (hLamDomain : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hValueSortLevel : ∀ q, AllReplies (LegalReply cl own) q →
      ValueSortLevelSpec W (fun en v orig =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_sort_level.index) q (en, v, orig)))
    (hValueType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (en, v)))
    (hCC0 : ∀ q, AllReplies (LegalReply cl own) q →
      UnderInferFullClosureSpec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFail.call_once.index) q (c, p)))
    (hCC1 : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeClosure1Spec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.index) q (c, p)))
    (hCC2 : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeClosure2Spec W (fun c p =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Fail.call_once.index) q (c, p)))
    (hLevelAllowedSrc : ∀ {G Δ en l p q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.term.Universes.level_allowed en.s.u l p) q = ok out →
      term.Universes.level_allowed en.s.u l p = ok out)
    (hImaxSrc : ∀ {G Δ en l1 l2 q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.term.Universes.imax en.s.u l1 l2) q = ok out →
      term.Universes.imax en.s.u l1 l2 = ok out)
    (hStringTypeSrc : ∀ {G Δ en q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type en) q = ok out →
      nbe.Engine.string_type en = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeClosureSpec W (fun c en =>
        atCursor (fun arg => (checkedTypeClosureMember arg).evalWith cc (checkedTypeClosureMember arg).entry)
          q (c, en)) := by
  intro q hleg G Δ en en' v a r hinv hread hbel hallow hcall0
  have hread0 := hread
  cases hread with
  | neutral hsv _ _ =>
    exact checked_type_closure_stepP_neutral hSpineType q hleg hinv hread0 hbel hallow hcall0 hsv
  | lam hsv _ =>
    exact checked_type_closure_stepP_lam hpre hInfer hSourceSortLevel hLamDomain hCC0 q hleg hinv hread0 hbel hallow hcall0 hsv
  | pi hsv _ =>
    exact checked_type_closure_stepP_pi hpre hInfer hSourceSortLevel hLamDomain hCC1 hImaxSrc q hleg hinv hread0 hbel hallow hcall0 hsv
  | lamType hsv _ _ =>
    exact checked_type_closure_stepP_lamtype hpre hCheckedType hValueSortLevel hCC2 hImaxSrc q hleg hinv hread0 hbel hallow hcall0 hsv
  | sort hsv _ =>
    exact checked_type_closure_stepP_sort hValueType hLevelAllowedSrc q hleg hinv hread0 hbel hallow hcall0 hsv
  | nat hsv _ =>
    exact checked_type_closure_stepP_nat hValueType q hleg hinv hread0 hbel hallow hcall0 hsv
  | str hsv =>
    exact checked_type_closure_stepP_str hStringTypeSrc q hleg hinv hread0 hbel hcall0 hsv
  | unused hsv =>
    exact checked_type_closure_stepP_unused q hinv hcall0 hsv

/-- `checked_type_step` over the twin's pure member. -/
theorem checked_type_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hClosure : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeClosureSpec W (fun c en =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index) q (c, en))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (fun arg => (checkedTypeMember arg).evalWith cc (checkedTypeMember arg).entry)
          q (en, v)) := by
  intro q hleg G Δ en en' v a r hinv hread hbel hallow hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [checkedTypeMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨key, hpack, hcall⟩ := bind_lift_ok hcall
  obtain ⟨o, ho, hcall⟩ := bind_lift_ok hcall
  cases o with
  | some t =>
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    obtain ⟨sc, v', a', τ, hkVal, hv'R, htR, hsc, hu, hev⟩ := hinv.lookupChecked ho
    have hpackVal := pack_val hpack
    rw [hpackVal] at hkVal
    have hvEq : v' = v := UScalar.eq_of_val_eq (by
      have hvLt : v.val < 2 ^ 32 := v.hBounds
      have hv'Lt : v'.val < 2 ^ 32 := v'.hBounds
      have hscLt : sc.val < 2 ^ 32 := sc.hBounds
      have hescLt : en.scope.val < 2 ^ 32 := en.scope.hBounds
      omega)
    have hscEq : sc.val = Δ.scope := by
      have hscLt : sc.val < 2 ^ 32 := sc.hBounds
      have hescLt : en.scope.val < 2 ^ 32 := en.scope.hBounds
      rw [← hinv.frame.scope]
      omega
    subst hvEq
    have haEq : a' = a := Reads.functional hv'R hread
    subst haEq
    exact ⟨G, EnginePost.refl hinv, τ, htR, hsc, hu, hscEq ▸ hev⟩
  | none =>
    obtain ⟨⟨r0, self1⟩, q1, hguard, hcall⟩ := MBody.evalWith_bind_ok hcall
    have hres : ∃ G1, EnginePost W G Δ en self1 G1 ∧
        match r0 with
        | .Err f => FailureIn W G1 Δ self1 f
        | .Ok val =>
          ∃ τ, ReadsVal (EngineRd self1) val τ ∧ ScopedBy a.Below τ ∧
            UsableBy (G.handles.val v) (G1.handles.val val) ∧
            ScopedEvidence W G1 (G.handles.val v) Δ.scope (.vtype .full a τ) := by
      rcases guarded_evalWith_spec (cc := cc)
          (call := fun d => MBody.call
            (I := Fin 149)
            (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
            (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
            Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFail.call_once.index
            (v, { en with depth := d }))
          hinv hguard with ⟨err, rfl, hp, hfG⟩ | ⟨d1, d2, en2, qMid, hcc, rfl, hinv1⟩
      · exact ⟨G, hp, hfG⟩
      · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        obtain ⟨G2, hpB, hccOut⟩ := hClosure q hleg hinv1 hread hbel hallow
          (atCursor_of (MBody.evalWith_call_ok hcc))
        have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
          hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
        refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
        cases r0 with
        | Err _ => exact hccOut
        | Ok val => exact hccOut
    obtain ⟨G1, hp1, hok1⟩ := hres
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨key1, hpack1, hcall'⟩ := bind_eq_ok hcall'
      obtain ⟨t', ht', hcall'⟩ := bind_eq_ok hcall'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
      obtain ⟨τ, hvalR, hscτ, huτ, hevτ⟩ := hok1
      have hvOrig1 : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hread
      have hp2 := hp1.inv.insertChecked ht' ⟨_, v, a, τ, pack_val hpack1,
        hread.mono hp1.ext, hvalR, hscτ, hvOrig1.symm ▸ huτ,
        by rw [hp1.inv.frame.scope, hvOrig1]; exact hevτ⟩
      exact ⟨G1, hp1.trans hp2, τ, hvalR.mono hp2.ext, hscτ, huτ, hevτ⟩

end Layered.Nbe.Physical
