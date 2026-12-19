import Layered.Nbe.Physical.SlotShapes
import Layered.Nbe.Physical.Contracts
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0
import Layered.Nbe.Physical.CoreBodiesE
import Layered.Nbe.Physical.InvBatchE

/-!
# Batch E (1/4): Structural Congruence (`Congruence.lean`)

Proves step preservation on `Proof.Core` for the 6 congruence components:
- `nbe.Engine.under01Boolcongruent_stepclosure` (`UnderCongruentStepSpec`),
- `nbe.Engine.congruent_step.closure.call_once` (`CongruentStepClosureSpec`),
- `nbe.Engine.congruent_step_loop` (`CongruentStepLoopSpec`),
- `nbe.Engine.congruent_step` (`CongruentBodySpec`),
- `nbe.Engine.congruent_body` (`CongruentBodySpec`),
- `nbe.Engine.congruent` (`CongruentSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### Local Helpers -/

private theorem origin_join_refines_cg {o o₁ o₂ : LocalOrigin}
    (h1 : UsableBy o o₁) (h2 : UsableBy o o₂) : (o₁.join o₂).Refines o := fun Δ' hΔ =>
  (LocalOrigin.join_allows_refines (h1 Δ' hΔ) (h2 Δ' hΔ)).1

private theorem usize_cast_u32_val_cg (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  change (BitVec.setWidth System.Platform.numBits x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have h1 : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have h2 : 32 ≤ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> omega
  have h3 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) h2
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h3)

private theorem range_next_usize_cg {iter iter1 : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter1)) :
    (o = none ∧ iter.start.val ≥ iter.«end».val) ∨
    (o = some iter.start ∧ iter.start.val < iter.«end».val ∧
      iter1.start.val = iter.start.val + 1 ∧ iter1.«end» = iter.«end») := by
  have hs := Leap.Refinement.Models.range_next_usize_spec h
  by_cases hlt : iter.start.val < iter.«end».val
  · obtain ⟨ho, hs', he'⟩ := hs.1 hlt
    exact .inr ⟨ho, hlt, hs', he'⟩
  · have hge : iter.«end».val ≤ iter.start.val := Nat.le_of_not_lt hlt
    obtain ⟨ho, _⟩ := hs.2 hge
    exact .inl ⟨ho, hge⟩

private theorem vec_index_usize_cg {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i hget
    cases Result.ok_injective h
    simpa [alloc.vec.Vec.getElem?_Nat_eq] using hget

private theorem spine_handles_get_cg {R : Rd} {sp : U32} {nd : nbe.Spine} {vs : List nbe.V}
    (hsp : R.s.spines.val[sp.val]? = some nd) (hH : SpineHandles R sp vs) :
    vs.length = nd.len.val ∧ ∀ j < nd.len.val, R.s.spine_args.val[nd.start.val + j]? = vs[j]? := by
  obtain ⟨nd', hsp', hlen, hget⟩ := hH
  rw [hsp] at hsp'; cases hsp'
  exact ⟨hlen, fun j hj => by
    have hj' : j < vs.length := hlen.symm ▸ hj
    rw [List.getElem?_eq_getElem hj']; exact hget j hj'⟩

private theorem forall₂_mem_reads_cg {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) : ∀ {u}, u ∈ xs → ∃ a, P u a := by
  induction h with
  | nil => intro u hu; cases hu
  | cons h1 _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨_, h1⟩
    · exact ih hu'

private theorem forall₂_get_cg {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) {i : Nat} (hi : i < xs.length) :
    P (xs[i]'hi) (ys[i]'(h.length_eq ▸ hi)) := by
  induction h generalizing i with
  | nil => cases hi
  | cons h1 _ ih =>
    cases i with
    | zero => exact h1
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem drop_cons_cg {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) :
    xs.drop i = (xs[i]'hi) :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem neu_proj_usable_cg {W G Δ en x n i rV sp rx xs}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal x = some (.Neutral (.Proj n i rV) sp))
    (hr : ReadsVal (EngineRd en) x (.neutral (.proj n i.val rx) xs)) :
    ReadsVal (EngineRd en) rV rx ∧ UsableBy (G.handles.val x) (G.handles.val rV) ∧
    (∀ k, (CVal.neutral (.proj n i.val rx) xs).Below k → rx.Below k ∧ ∀ a ∈ xs, a.Below k) := by
  cases hr with
  | neutral hsv' hhd hsp =>
    rw [hsv] at hsv'; cases hsv'
    cases hhd with
    | proj hrV =>
      obtain ⟨vs, hvsH, _⟩ := SpineHandles.of_reads hsp
      obtain ⟨hGx, _⟩ := hinv.neuOrigin x (.Proj n i rV) sp vs hsv hvsH
      have huR : UsableBy (G.handles.val x) (G.handles.val rV) := by
        intro Δ' hΔ'
        rw [hGx] at hΔ'
        exact LocalOrigin.join_allows_left hΔ'
      refine ⟨hrV, huR, fun k hbel => ?_⟩
      cases hbel with
      | neutral hh hargs =>
        cases hh with
        | proj hrx => exact ⟨hrx, hargs⟩

private theorem neu_spine_info_cg {W G Δ en x hx sp ch xs}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal x = some (.Neutral hx sp))
    (hr : ReadsVal (EngineRd en) x (.neutral ch xs)) :
    ∃ vs, SpineHandles (EngineRd en) sp vs ∧
      List.Forall₂ (ReadsVal (EngineRd en)) vs xs ∧
      (∀ u ∈ vs, UsableBy (G.handles.val x) (G.handles.val u)) ∧
      (∀ k, (CVal.neutral ch xs).Below k → ∀ a ∈ xs, a.Below k) := by
  cases hr with
  | neutral hsv' _ hsp =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨vs, hvsH, hfor⟩ := SpineHandles.of_reads hsp
    obtain ⟨_, huVs⟩ := hinv.neuOrigin x hx sp vs hsv hvsH
    refine ⟨vs, hvsH, hfor, huVs, fun k hbel => ?_⟩
    cases hbel with
    | neutral _ hargs => exact hargs

private theorem rigidVar_below_succ_cg {k : Nat} {D : CVal} (hD : D.Below k) :
    (CVal.rigidVar k D).Below (k + 1) :=
  .neutral (.rigid (Nat.lt_succ_self k) (CVal.Below.mono (Nat.le_succ k) hD)) (fun _ h => by cases h)

/-! ### 1. `under01Boolcongruent_stepclosure` -/

theorem under01Boolcongruent_stepclosure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    UnderCongruentStepSpec W (Proof.Core.under01Boolcongruent_stepclosure (Proof.Core.body fs)) := by
  unfold UnderCongruentStepSpec
  intro G Δ en en' dom x y isLam budget c' D ax ay o r
    hinv hDR hxR hyR hpi hDB haxB hayB hoA huD huX huY h
  have hdomV : ValAt G Δ (EngineRd en) en.d dom := ⟨D, hDR, hDB, huD Δ hoA⟩
  rw [Proof.Core.under01Boolcongruent_stepclosure.eq_body] at h
  core_opaque dsimp only [Proof.Core.under01Boolcongruent_stepclosure.body] at h
  obtain ⟨⟨xv, self1⟩, hfresh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hxvR, hG1xv⟩ := Inv.of_fresh hinv hDR hfresh
  obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
  have hd1Val : d1.val = en.d.val + 1 := by
    rw [← Result.ok_injective hd1]
    change (self1.d.wrapping_add 1#u32).val = _
    rw [hp1.sameD]
    exact Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits hfresh)
  have hinv1d : Inv W G1 Δ { self1 with d := d1 } := Inv.withD hp1.inv d1
  have huX1 : UsableBy o (G1.handles.val x) := by rw [hp1.ghost.valOrigin hxR]; exact huX
  have huY1 : UsableBy o (G1.handles.val y) := by rw [hp1.ghost.valOrigin hyR]; exact huY
  have huXv1 : UsableBy o (G1.handles.val xv) := by rw [hG1xv]; exact huD
  have haxB1 : ax.Below d1.val := hd1Val ▸ CVal.Below.mono (Nat.le_succ _) haxB
  have hayB1 : ay.Below d1.val := hd1Val ▸ CVal.Below.mono (Nat.le_succ _) hayB
  have hxvB1 : (CVal.rigidVar en.d.val D).Below d1.val := by
    rw [hd1Val]; exact rigidVar_below_succ_cg hDB
  obtain ⟨⟨r1, self2, c1⟩, hcall, h⟩ := bind_eq_ok h
  obtain ⟨G2, hp2, hcallPost⟩ := ih.congruent_step_c hinv1d
    (hxR.mono hp1.ext) (hyR.mono hp1.ext) (hp1.sameD ▸ hxvR) hpi
    haxB1 hayB1 hxvB1 hoA huX1 huY1 huXv1 hcall
  obtain ⟨d2, hd2, h⟩ := bind_eq_ok h
  have hd2Eq : d2 = en.d := by
    have hge : (1#u32 : U32).val ≤ self2.d.val := by
      change 1 ≤ self2.d.val
      rw [hp2.sameD, hd1Val]
      omega
    rw [← Result.ok_injective hd2]
    apply UScalar.eq_of_val_eq
    change (self2.d.wrapping_sub 1#u32).val = en.d.val
    have hsub := Leap.Refinement.Models.uscalar_wrapping_sub_val self2.d 1#u32 hge
    calc
      _ = self2.d.val - 1 := hsub
      _ = en.d.val := by rw [hp2.sameD, hd1Val]; omega
  have hp2d : EnginePost W G1 Δ self1 { self2 with d := d2 } G2 :=
    { inv := Inv.withD hp2.inv d2
      ext := hp2.ext
      ghost := hp2.ghost
      sameEnv := hp2.sameEnv
      sameT := hp2.sameT
      samePacked := hp2.samePacked
      sameExtra := hp2.sameExtra
      sameDeclMeta := hp2.sameDeclMeta
      sameKnown := hp2.sameKnown
      sameLocalsVec := hp2.sameLocalsVec
      sameContext := hp2.sameContext
      sameGeneration := hp2.sameGeneration
      sameParams := hp2.sameParams
      sameScope := hp2.sameScope
      sameUnsafe := hp2.sameUnsafe
      sameSynContext := hp2.sameSynContext
      sameD := hd2Eq.trans hp1.sameD.symm
      sameNative := hp2.sameNative
      sameVerdictKnown := hp2.sameVerdictKnown }
  have hp12 := hp1.trans hp2d
  obtain ⟨bErr, hbErr, h⟩ := bind_eq_ok h
  cases r1 with
  | Ok b =>
    unfold core.result.Result.is_err at hbErr
    cases Result.ok_injective hbErr
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G2, hp12, hcallPost⟩
  | Err failure =>
    unfold core.result.Result.is_err at hbErr
    cases Result.ok_injective hbErr
    simp only [↓reduceIte] at h
    obtain ⟨⟨f1, en3⟩, hbf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G2, hp12.trans (EnginePost.of_binder_failure hp12.inv hbf),
      binder_failure_failureOK (en := { self2 with d := d2 }) hcallPost (ValAt.post hp12 hdomV) hbf⟩

/-! ### 2. `congruent_step.closure` -/

theorem congruent_step_closure_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    CongruentStepClosureSpec W
      (Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once
        (Proof.Core.body fs)) := by
  unfold CongruentStepClosureSpec
  intro G Δ isLam x y xv budget en en' c' ax ay vx o r
    hinv hxR hyR hxvR hpi haxB hayB hvxB hoA huX huY huXv h
  rw [Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.eq_body] at h
  core_opaque dsimp only [Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.body] at h
  cases isLam with
  | true =>
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
    simp only [↓reduceIte] at hs0
    obtain ⟨⟨r1, en1⟩, happ1, hs0⟩ := bind_eq_ok hs0
    obtain ⟨G1, hp1, happ1Post⟩ := ih.apply hinv hxR hxvR haxB hvxB (huX Δ hoA) (huXv Δ hoA) happ1
    cases r1 with
    | Err e1 =>
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by assumption)⟩
    | Ok bxV =>
      obtain ⟨bx, hbxR, hbxSc, hbxU, hbxEv⟩ := happ1Post
      have huY1 : UsableBy o (G1.handles.val y) := by rw [hp1.ghost.valOrigin hyR]; exact huY
      have huXv1 : UsableBy o (G1.handles.val xv) := by rw [hp1.ghost.valOrigin hxvR]; exact huXv
      obtain ⟨⟨r2, en2⟩, happ2, hs0⟩ := bind_eq_ok hs0
      obtain ⟨G2, hp2, happ2Post⟩ := ih.apply hp1.inv (hyR.mono hp1.ext) (hxvR.mono hp1.ext)
        (hp1.sameD.symm ▸ hayB) (hp1.sameD.symm ▸ hvxB) (huY1 Δ hoA) (huXv1 Δ hoA) happ2
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err e2 =>
        cases Result.ok_injective hs0
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by assumption)⟩
      | Ok byV =>
        cases Result.ok_injective hs0
        obtain ⟨by', hbyR, hbySc, hbyU, hbyEv⟩ := happ2Post
        have hjoin1 : ((G.handles.val x).join (G.handles.val xv)).Refines o :=
          origin_join_refines_cg huX huXv
        have hjoin2 : ((G1.handles.val y).join (G1.handles.val xv)).Refines o :=
          origin_join_refines_cg huY1 huXv1
        have huBx2 : UsableBy o (G2.handles.val bxV) := by
          rw [hp2.ghost.valOrigin hbxR]; exact hbxU.trans hjoin1
        have huBy2 : UsableBy o (G2.handles.val byV) := hbyU.trans hjoin2
        have hbxB2 : bx.Below en2.d.val := hp12.sameD.symm ▸ hbxSc en.d.val ⟨haxB, hvxB⟩
        have hbyB2 : by'.Below en2.d.val := hp2.sameD.symm ▸ hbySc en1.d.val
          ⟨hp1.sameD.symm ▸ hayB, hp1.sameD.symm ▸ hvxB⟩
        obtain ⟨⟨r3, en3, bud3⟩, hcb, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G3, hp3, hcbPost⟩ := ih.congruent_body hp2.inv (hbxR.mono hp2.ext) hbyR
          hbxB2 hbyB2 (huBx2 Δ hoA) (huBy2 Δ hoA) hcb
        have hp13 := hp12.trans hp3
        refine ⟨G3, hp13, ?_⟩
        cases r3 with
        | Err _ => assumption
        | Ok bRes =>
          intro hbRes
          have hjoinB : ((G2.handles.val bxV).join (G2.handles.val byV)).Refines o :=
            origin_join_refines_cg huBx2 huBy2
          refine ⟨bx, by', ?_, ?_, fun Δ' hcur hal => hcbPost hbRes Δ' hcur (hjoinB Δ' hal)⟩
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals (hp2.trans hp3).ghost.locals hbxEv) Δ' hcur (hjoin1 Δ' hal)
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals hp3.ghost.locals hbyEv) Δ' hcur (hjoin2 Δ' hal)
  | false =>
    obtain ⟨hpiX, hpiY⟩ := hpi rfl
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
    simp only [Bool.false_eq_true, ↓reduceIte] at hs0
    obtain ⟨⟨r1, en1⟩, hinst1, hs0⟩ := bind_eq_ok hs0
    obtain ⟨G1, hp1, hinst1Post⟩ := ih.instantiate hinv hxR hpiX hxvR haxB hvxB
      (huX Δ hoA) (huXv Δ hoA) hinst1
    cases r1 with
    | Err e1 =>
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by assumption)⟩
    | Ok bxV =>
      obtain ⟨bx, hbxR, hbxSc, hbxU, hbxEv⟩ := hinst1Post
      have huY1 : UsableBy o (G1.handles.val y) := by rw [hp1.ghost.valOrigin hyR]; exact huY
      have huXv1 : UsableBy o (G1.handles.val xv) := by rw [hp1.ghost.valOrigin hxvR]; exact huXv
      obtain ⟨⟨r2, en2⟩, hinst2, hs0⟩ := bind_eq_ok hs0
      obtain ⟨G2, hp2, hinst2Post⟩ := ih.instantiate hp1.inv (hyR.mono hp1.ext) hpiY (hxvR.mono hp1.ext)
        (hp1.sameD.symm ▸ hayB) (hp1.sameD.symm ▸ hvxB) (huY1 Δ hoA) (huXv1 Δ hoA) hinst2
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err e2 =>
        cases Result.ok_injective hs0
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by assumption)⟩
      | Ok byV =>
        cases Result.ok_injective hs0
        obtain ⟨by', hbyR, hbySc, hbyU, hbyEv⟩ := hinst2Post
        have hjoin1 : ((G.handles.val x).join (G.handles.val xv)).Refines o :=
          origin_join_refines_cg huX huXv
        have hjoin2 : ((G1.handles.val y).join (G1.handles.val xv)).Refines o :=
          origin_join_refines_cg huY1 huXv1
        have huBx2 : UsableBy o (G2.handles.val bxV) := by
          rw [hp2.ghost.valOrigin hbxR]; exact hbxU.trans hjoin1
        have huBy2 : UsableBy o (G2.handles.val byV) := hbyU.trans hjoin2
        have hbxB2 : bx.Below en2.d.val := hp12.sameD.symm ▸ hbxSc en.d.val ⟨haxB, hvxB⟩
        have hbyB2 : by'.Below en2.d.val := hp2.sameD.symm ▸ hbySc en1.d.val
          ⟨hp1.sameD.symm ▸ hayB, hp1.sameD.symm ▸ hvxB⟩
        obtain ⟨⟨r3, en3, bud3⟩, hcg, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G3, hp3, hcgPost⟩ := ih.congruent hp2.inv (hbxR.mono hp2.ext) hbyR
          hbxB2 hbyB2 (huBx2 Δ hoA) (huBy2 Δ hoA) hcg
        have hp13 := hp12.trans hp3
        refine ⟨G3, hp13, ?_⟩
        cases r3 with
        | Err _ => assumption
        | Ok bRes =>
          intro hbRes
          have hjoinB : ((G2.handles.val bxV).join (G2.handles.val byV)).Refines o :=
            origin_join_refines_cg huBx2 huBy2
          refine ⟨bx, by', ?_, ?_, fun Δ' hcur hal => hcgPost hbRes Δ' hcur (hjoinB Δ' hal)⟩
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals (hp2.trans hp3).ghost.locals hbxEv) Δ' hcur (hjoin1 Δ' hal)
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals hp3.ghost.locals hbyEv) Δ' hcur (hjoin2 Δ' hal)

/-! ### 3. `congruent_step_loop` -/

theorem congruent_step_loop_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    CongruentStepLoopSpec W (Proof.Core.congruent_step_loop (Proof.Core.body fs)) := by
  unfold CongruentStepLoopSpec
  intro G Δ iter en x y budget hx sx hy sy hx1 sx1 hy1 sy1 ax ay len e c s s1 sdm e1 c1
    xVs yVs xs ys o out hinv hle hEndX hEndY hXArgs hYArgs hforX hforY hxB hyB hoA hxU hyU h
  rw [Proof.Core.congruent_step_loop.eq_body] at h
  core_opaque dsimp only [Proof.Core.congruent_step_loop.body] at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_usize_cg hnext with ⟨rfl, hge⟩ | ⟨rfl, hlt, hiter1S, hiter1E⟩
  · cases Result.ok_injective h
    have hEqX : iter.start.val = xs.length := by omega
    have hEqY : iter.start.val = ys.length := by omega
    refine ⟨fun en' b' hc => ?_, fun _ _ _ hc => by cases hc⟩
    cases hc
    exact ⟨G, EnginePost.refl hinv, fun Δ' _ _ => by
      rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
      exact .congArgsNil⟩
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨aV, haIdx, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨bV, hbIdx, h⟩ := bind_eq_ok h
    have hltXVs : iter.start.val < xVs.length := by rw [hforX.length_eq]; omega
    have hltYVs : iter.start.val < yVs.length := by rw [hforY.length_eq]; omega
    have hi1Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi1
      (by rw [hXArgs iter.start.val hlt, List.getElem?_eq_getElem hltXVs])
    have hi2Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
      (by rw [hYArgs iter.start.val hlt, List.getElem?_eq_getElem hltYVs])
    have hltXs : iter.start.val < xs.length := by omega
    have hltYs : iter.start.val < ys.length := by omega
    have haGet := vec_index_usize_cg haIdx
    rw [hi1Val, hXArgs iter.start.val hlt, List.getElem?_eq_getElem hltXVs, Option.some.injEq] at haGet
    have hbGet := vec_index_usize_cg hbIdx
    rw [hi2Val, hYArgs iter.start.val hlt, List.getElem?_eq_getElem hltYVs, Option.some.injEq] at hbGet
    have haR : ReadsVal (EngineRd en) aV (xs[iter.start.val]'hltXs) := by
      rw [← haGet]; exact forall₂_get_cg hforX hltXVs
    have hbR : ReadsVal (EngineRd en) bV (ys[iter.start.val]'hltYs) := by
      rw [← hbGet]; exact forall₂_get_cg hforY hltYVs
    have haMem : aV ∈ xVs := by rw [← haGet]; exact List.getElem_mem hltXVs
    have hbMem : bV ∈ yVs := by rw [← hbGet]; exact List.getElem_mem hltYVs
    obtain ⟨⟨r1, self1, bud1⟩, hcg, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hcgPost⟩ := ih.congruent hinv haR hbR
      (hxB _ (List.getElem_mem hltXs)) (hyB _ (List.getElem_mem hltYs))
      (hxU aV haMem Δ hoA) (hyU bV hbMem Δ hoA) hcg
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    cases r1 with
    | Err err =>
      cases Result.ok_injective hs2
      cases Result.ok_injective h
      exact ⟨(fun _ _ hc => by cases hc),
        (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h), fun _ hf => (by cases hf; assumption)⟩)⟩
    | Ok eqB =>
      cases eqB with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        cases Result.ok_injective h
        exact ⟨(fun _ _ hc => by cases hc),
          (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h; rfl), fun _ hf => (by cases hf)⟩)⟩
      | true =>
        simp only [↓reduceIte] at hs2
        cases Result.ok_injective hs2
        have hXArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[ax.val + j]? = xVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < xVs.length := by rw [hforX.length_eq]; omega
          have hg0 := hXArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hYArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[ay.val + j]? = yVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < yVs.length := by rw [hforY.length_eq]; omega
          have hg0 := hYArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hxU1 : ∀ u ∈ xVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforX hu
          rw [hp1.ghost.valOrigin hru]; exact hxU u hu
        have hyU1 : ∀ u ∈ yVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforY hu
          rw [hp1.ghost.valOrigin hru]; exact hyU u hu
        have hrec := ih.congruent_step_loop hp1.inv (by rw [hiter1S, hiter1E]; omega)
          (hiter1E ▸ hEndX) (hiter1E ▸ hEndY) hXArgs1 hYArgs1
          (hforX.imp (fun _ _ hr => hr.mono hp1.ext))
          (hforY.imp (fun _ _ hr => hr.mono hp1.ext))
          (fun a ha => hp1.sameD.symm ▸ hxB a ha) (fun b hb => hp1.sameD.symm ▸ hyB b hb)
          hoA hxU1 hyU1 h
        refine ⟨fun en' b' hc => ?_, fun r' en' b' hc => ?_⟩
        · obtain ⟨G2, hp2, hEvRest⟩ := hrec.1 en' b' hc
          have hp12 := hp1.trans hp2
          rw [hiter1S] at hEvRest
          rw [drop_cons_cg hltXs, drop_cons_cg hltYs]
          have hJoinRef : ((G.handles.val aV).join (G.handles.val bV)).Refines o :=
            origin_join_refines_cg (hxU aV haMem) (hyU bV hbMem)
          have hCg := CongruenceEvidence.mono_locals hp2.ghost.locals (hcgPost rfl)
          refine ⟨G2, hp12, fun Δ' hcur hal => ?_⟩
          rcases hCg Δ' hcur (hJoinRef Δ' hal) with h1 | h2
          · exact .congArgsCons (dir := true) (fun _ => h1) (fun h => by cases h) (hEvRest Δ' hcur hal)
          · exact .congArgsCons (dir := false) (fun h => by cases h) (fun _ => h2) (hEvRest Δ' hcur hal)
        · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 r' en' b' hc
          exact ⟨G2, hp1.trans hp2, hfalse⟩

/-! ### 4. `congruent_step` -/

private theorem congruence_direction {P Q : Prop} (h : P ∨ Q) :
    ∃ dir : Bool, (dir = true → P) ∧ (dir = false → Q) := by
  cases h with
  | inl hp => exact ⟨true, fun _ => hp, fun h => by cases h⟩
  | inr hq => exact ⟨false, (fun h => by cases h), fun _ => hq⟩

private def congruenceResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (x y : nbe.V) (ax ay : CVal) (r : core.result.Result Bool nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok b =>
      b = true → CongruenceBodyEvidence W G'.locals ((G.handles.val x).join (G.handles.val y)) ax ay

section
variable {W : World} {fs : Proof.Core.Functions} (ih : CoreContract W fs)

include ih in
private theorem congruent_neutral_branch
    {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {budget budget' : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    (hinv : Inv W G Δ en) (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    {hx sx} (slot : (EngineRd en).slotVal x = some (.Neutral hx sx))
    (h : Proof.Core.congruent_step.body fs en x y budget = ok (r, en', budget')) :
    congruenceResult W G Δ en en' x y ax ay r := by
  unfold congruenceResult
  core_opaque dsimp only [Proof.Core.congruent_step.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  have hslot1 : (EngineRd en).slotVal x = some v1 := view_val_slot hvw hv1
  cases Option.some.inj (hslot1.symm.trans slot)
  have hslot2 : (EngineRd en).slotVal y = some v2 := view_val_slot hvw hv2
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  let oJoin := (G.handles.val x).join (G.handles.val y)
  obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
  cases v2 with
  | Neutral hy sy =>
    obtain ⟨chx, xs, rfl⟩ := hxR.neutral_shape hslot1
    obtain ⟨chy, ys, rfl⟩ := hyR.neutral_shape hslot2
    obtain ⟨lenx, hlenx, hs0⟩ := bind_eq_ok hs0
    obtain ⟨leny, hleny, hs0⟩ := bind_eq_ok hs0
    by_cases hneLen : lenx ≠ leny
    · have hneB : (lenx != leny) = true := by simp [hneLen]
      simp only [hneB] at hs0
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    · have hlenEq : lenx = leny := Classical.not_not.mp hneLen
      have hneB : (lenx != leny) = false := by simp [hlenEq]
      simp only [hneB] at hs0
      obtain ⟨s1, hs1, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s2, hs2, hs0⟩ := bind_eq_ok hs0
      -- Analyze s1 + s2: either Proj-Proj congruence or SameHead
      have hs2Spec :
          (∀ self1 bud1, s2 = .inl (self1, bud1) →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧
              (SameHead W chx chy ∨
                ∃ n i rx ry, chx = .proj n i rx ∧ chy = .proj n i ry ∧
                  CongruenceEvidence W G1.locals oJoin rx ry)) ∧
          (∀ r' self1 bud1, s2 = .inr (r', self1, bud1) →
            ∃ G1, EnginePost W G Δ en self1 G1 ∧ (∀ b, r' = .Ok b → b = false) ∧
        (∀ f, r' = .Err f → FailureIn W G1 Δ self1 f)) := by
        have hs1Spec :
            (∀ r' self1 bud1, s1 = .inr (.inl (r', self1, bud1)) →
              ∃ G1, EnginePost W G Δ en self1 G1 ∧ (∀ b, r' = .Ok b → b = false) ∧
        (∀ f, r' = .Err f → FailureIn W G1 Δ self1 f)) ∧
            (∀ self1 bud1, s1 = .inr (.inr (self1, bud1)) →
              ∃ G1, EnginePost W G Δ en self1 G1 ∧
                ∃ n i rx ry, chx = .proj n i rx ∧ chy = .proj n i ry ∧
                  CongruenceEvidence W G1.locals oJoin rx ry) := by
          cases hx with
          | Proj nx ix rxV =>
            obtain ⟨s1', hs1', hs1⟩ := bind_eq_ok hs1
            cases hy with
            | Proj ny iy ryV =>
              by_cases hnx : nx = ny
              · subst hnx
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs1'
                by_cases hix : ix = iy
                · subst hix
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs1'
                  obtain ⟨rx, rfl⟩ : ∃ rx, chx = .proj nx ix.val rx := by
                    cases hxR with | neutral hsv hhd _ =>
                      rw [hslot1] at hsv; cases hsv; cases hhd; exact ⟨_, rfl⟩
                  obtain ⟨ry, rfl⟩ : ∃ ry, chy = .proj nx ix.val ry := by
                    cases hyR with | neutral hsv hhd _ =>
                      rw [hslot2] at hsv; cases hsv; cases hhd; exact ⟨_, rfl⟩
                  obtain ⟨hrxR, hurx, hrxB⟩ := neu_proj_usable_cg hinv hslot1 hxR
                  obtain ⟨hryR, hury, hryB⟩ := neu_proj_usable_cg hinv hslot2 hyR
                  have hurxJ : UsableBy oJoin (G.handles.val rxV) := hurx.trans huX
                  have huryJ : UsableBy oJoin (G.handles.val ryV) := hury.trans huY
                  obtain ⟨⟨rP, self1, bud1⟩, hcgP, hs1'⟩ := bind_eq_ok hs1'
                  obtain ⟨G1, hp1, hcgPPost⟩ := ih.congruent hinv hrxR hryR
                    (hrxB _ haxB).1 (hryB _ hayB).1 (hurxJ Δ hoJoinA) (huryJ Δ hoJoinA) hcgP
                  cases rP with
                  | Err eP =>
                    cases Result.ok_injective hs1'; cases Result.ok_injective hs1
                    exact ⟨
                      (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h), fun _ hf => (by cases hf; assumption)⟩),
                      fun _ _ hc => by cases hc⟩
                  | Ok bP =>
                    cases bP with
                    | false =>
                      simp at hs1'
                      cases hs1'; cases Result.ok_injective hs1
                      exact ⟨
                        (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h; rfl), fun _ hf => (by cases hf)⟩),
                        fun _ _ hc => by cases hc⟩
                    | true =>
                      simp at hs1'
                      cases hs1'; cases Result.ok_injective hs1
                      have hJoinR : ((G.handles.val rxV).join (G.handles.val ryV)).Refines oJoin :=
                        origin_join_refines_cg hurxJ huryJ
                      exact ⟨
                        (fun _ _ _ hc => by cases hc),
                        fun _ _ hc => by
                          cases hc
                          exact ⟨G1, hp1, nx, ix.val, rx, ry, rfl, rfl,
                            fun Δ' hcur hal => hcgPPost rfl Δ' hcur (hJoinR Δ' hal)⟩⟩
                · have hneI : (ix != iy) = true := bne_iff_ne.mpr hix
                  simp only [hneI, ↓reduceIte] at hs1'
                  cases Result.ok_injective hs1'; cases Result.ok_injective hs1
                  exact ⟨
                    (fun _ _ _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv, (fun _ h => by cases h; rfl), (fun _ hf => by cases hf)⟩),
                    fun _ _ hc => by cases hc⟩
              · have hneN : (nx != ny) = true := bne_iff_ne.mpr hnx
                simp only [hneN, ↓reduceIte] at hs1'
                cases Result.ok_injective hs1'; cases Result.ok_injective hs1
                exact ⟨
                  (fun _ _ _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv, (fun _ h => by cases h; rfl), (fun _ hf => by cases hf)⟩),
                  fun _ _ hc => by cases hc⟩
            | _ =>
              cases Result.ok_injective hs1'; cases Result.ok_injective hs1
              exact ⟨(fun _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
          | _ =>
            cases Result.ok_injective hs1
            exact ⟨(fun _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
        cases s1 with
        | inl _ =>
          obtain ⟨⟨bsh, self1⟩, hsh, hs2⟩ := bind_eq_ok hs2
          obtain ⟨hp1, hshSound⟩ := Inv.of_same_head hinv hxR hyR hsh
          cases bsh with
          | true =>
            simp at hs2
            cases hs2
            have ⟨hx0, hy0, xs0, ys0, heq1, heq2, hsh'⟩ := hshSound rfl
            cases heq1; cases heq2
            exact ⟨(fun _ _ hc => by cases hc; exact ⟨G, hp1, .inl hsh'⟩),
              fun _ _ _ hc => by cases hc⟩
          | false =>
            simp at hs2
            cases hs2
            refine ⟨(fun _ _ hc => by cases hc), fun r' _ _ hc => ?_⟩
            cases hc
            exact ⟨G, hp1, (fun b hb => by cases hb; rfl), (fun _ hf => by cases hf)⟩
        | inr s3 =>
          cases s3 with
          | inl t =>
            cases Result.ok_injective hs2
            exact ⟨(fun _ _ hc => by cases hc),
              (fun _ _ _ hc => by cases hc; exact hs1Spec.1 _ _ _ rfl)⟩
          | inr p =>
            cases Result.ok_injective hs2
            obtain ⟨self1, bud1⟩ := p
            obtain ⟨G1, hp1, n, i, rx, ry, hchx, hchy, hcgR⟩ := hs1Spec.2 self1 bud1 rfl
            exact ⟨(fun _ _ hc => by cases hc; exact ⟨G1, hp1, .inr ⟨n, i, rx, ry, hchx, hchy, hcgR⟩⟩),
              fun _ _ _ hc => by cases hc⟩
      cases s2 with
      | inr t =>
        rcases t with ⟨r', self1, bud1⟩
        obtain ⟨G1, hp1, hfalse⟩ := hs2Spec.2 r' self1 bud1 rfl
        cases Result.ok_injective hs0
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨G1, hp1, ?_⟩
        cases r' with
        | Err _ => exact hfalse.2 _ rfl
        | Ok b => intro hb; exact absurd (hfalse.1 b rfl) (by rw [hb]; decide)
      | inl p =>
        rcases p with ⟨self1, bud1⟩
        obtain ⟨G1, hp1, hhead⟩ := hs2Spec.1 self1 bud1 rfl
        by_cases hsxy : sx = sy
        · subst hsxy
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs0
          cases Result.ok_injective hs0
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hxsys : xs = ys := by
            cases hxR with | neutral hsv1 _ hsp1 =>
              cases hyR with | neutral hsv2 _ hsp2 =>
                rw [hslot1] at hsv1; cases hsv1
                rw [hslot2] at hsv2; cases hsv2
                exact hsp1.functional hsp2
          subst hxsys
          refine ⟨G1, hp1, fun _ Δ' hcur hal => ?_⟩
          rcases hhead with hsh | ⟨n, i, rx, ry, rfl, rfl, hcgR⟩
          · exact .inl (.congBodyNeutral hsh (Derives.congArgs_refl _))
          · rcases hcgR Δ' hcur hal with h1 | h2
            · exact .inl (.congBodyProj (dir := true) (fun _ => h1) (fun h => by cases h) (Derives.congArgs_refl _))
            · exact .inl (.congBodyProj (dir := false) (fun h => by cases h) (fun _ => h2) (Derives.congArgs_refl _))
        · have hneB : (sx != sy) = true := bne_iff_ne.mpr hsxy
          simp only [hneB, ↓reduceIte] at hs0
          obtain ⟨ix, hix, hs0⟩ := bind_eq_ok hs0
          obtain ⟨spX, hspX, hs0⟩ := bind_eq_ok hs0
          obtain ⟨axU, haxU, hs0⟩ := bind_eq_ok hs0
          obtain ⟨iy, hiy, hs0⟩ := bind_eq_ok hs0
          obtain ⟨spY, hspY, hs0⟩ := bind_eq_ok hs0
          obtain ⟨ayU, hayU, hs0⟩ := bind_eq_ok hs0
          obtain ⟨ix2, hix2, hs0⟩ := bind_eq_ok hs0
          obtain ⟨spX2, hspX2, hs0⟩ := bind_eq_ok hs0
          obtain ⟨lenU, hlenU, hs0⟩ := bind_eq_ok hs0
          obtain ⟨s6, hs6, hs0⟩ := bind_eq_ok hs0
          obtain ⟨xVs, hxH, hforX, huXVs, hxsBel⟩ := neu_spine_info_cg hinv hslot1 hxR
          obtain ⟨yVs, hyH, hforY, huYVs, hysBel⟩ := neu_spine_info_cg hinv hslot2 hyR
          have hspXGet : self1.s.spines.val[sx.val]? = some spX := by
            have hixV : ix.val = sx.val := by
              simp only [lift] at hix; cases Result.ok_injective hix; exact usize_cast_u32_val_cg sx
            rw [← hixV]; exact vec_index_usize_cg hspX
          have hspYGet : self1.s.spines.val[sy.val]? = some spY := by
            have hiyV : iy.val = sy.val := by
              simp only [lift] at hiy; cases Result.ok_injective hiy; exact usize_cast_u32_val_cg sy
            rw [← hiyV]; exact vec_index_usize_cg hspY
          have hspX2Get : self1.s.spines.val[sx.val]? = some spX2 := by
            have hix2V : ix2.val = sx.val := by
              simp only [lift] at hix2; cases Result.ok_injective hix2; exact usize_cast_u32_val_cg sx
            rw [← hix2V]; exact vec_index_usize_cg hspX2
          have hspXEq : spX2 = spX := Option.some.inj (hspX2Get.symm.trans hspXGet)
          have hxH1 := hxH.mono hp1.ext
          have hyH1 := hyH.mono hp1.ext
          obtain ⟨hxVsLen, hxArgsGet⟩ := spine_handles_get_cg hspXGet hxH1
          obtain ⟨hyVsLen, hyArgsGet⟩ := spine_handles_get_cg hspYGet hyH1
          have haxUVal : axU.val = spX.start.val := by
            simp only [lift] at haxU; cases Result.ok_injective haxU; exact usize_cast_u32_val_cg spX.start
          have hayUVal : ayU.val = spY.start.val := by
            simp only [lift] at hayU; cases Result.ok_injective hayU; exact usize_cast_u32_val_cg spY.start
          have hlenUVal : lenU.val = spX.len.val := by
            simp only [lift] at hlenU; cases Result.ok_injective hlenU
            rw [hspXEq]; exact usize_cast_u32_val_cg spX.len
          have hlenXY : spX.len.val = spY.len.val := by
            have h1 := view_spine_len_spec hvw hxH hlenx
            have h2 := view_spine_len_spec hvw hyH hleny
            rw [← hxVsLen, ← hyVsLen, ← h1, ← h2, hlenEq]
          have hEndX : lenU.val = xs.length := by rw [hlenUVal, ← hxVsLen, hforX.length_eq]
          have hEndY : lenU.val = ys.length := by rw [hlenUVal, hlenXY, ← hyVsLen, hforY.length_eq]
          have hforX1 := hforX.imp (fun _ _ hr => hr.mono hp1.ext)
          have hforY1 := hforY.imp (fun _ _ hr => hr.mono hp1.ext)
          have huXVs1 : ∀ u ∈ xVs, UsableBy oJoin (G1.handles.val u) := fun u hu => by
            obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforX hu
            rw [hp1.ghost.valOrigin hru]; exact (huXVs u hu).trans huX
          have huYVs1 : ∀ u ∈ yVs, UsableBy oJoin (G1.handles.val u) := fun u hu => by
            obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforY hu
            rw [hp1.ghost.valOrigin hru]; exact (huYVs u hu).trans huY
          have hloop := ih.congruent_step_loop hp1.inv (Nat.zero_le _) hEndX hEndY
            (fun j hj => by rw [haxUVal]; exact hxArgsGet j (hlenUVal ▸ hj))
            (fun j hj => by rw [hayUVal]; exact hyArgsGet j (hlenXY ▸ hlenUVal ▸ hj))
            hforX1 hforY1
            (fun a ha => hp1.sameD.symm ▸ hxsBel _ haxB a ha)
            (fun b hb => hp1.sameD.symm ▸ hysBel _ hayB b hb)
            hoJoinA huXVs1 huYVs1 hs6
          cases s6 with
          | inl p1 =>
            rcases p1 with ⟨e2, bud2⟩
            obtain ⟨G2, hp2, hArgsEv⟩ := hloop.1 e2 bud2 rfl
            cases Result.ok_injective hs0
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            refine ⟨G2, hp1.trans hp2, fun _ Δ' hcur hal => ?_⟩
            rcases hhead with hsh | ⟨n, i, rx, ry, rfl, rfl, hcgR⟩
            · exact .inl (.congBodyNeutral hsh (hArgsEv Δ' hcur hal))
            · rcases CongruenceEvidence.mono_locals hp2.ghost.locals hcgR Δ' hcur hal with h1 | h2
              · exact .inl (.congBodyProj (dir := true) (fun _ => h1) (fun h => by cases h) (hArgsEv Δ' hcur hal))
              · exact .inl (.congBodyProj (dir := false) (fun h => by cases h) (fun _ => h2) (hArgsEv Δ' hcur hal))
          | inr t =>
            rcases t with ⟨r', e2, bud2⟩
            obtain ⟨G2, hp2, hfalse⟩ := hloop.2 r' e2 bud2 rfl
            cases Result.ok_injective hs0
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            refine ⟨G2, hp1.trans hp2, ?_⟩
            cases r' with
            | Err _ => exact hfalse.2 _ rfl
            | Ok b => intro hb; exact absurd (hfalse.1 b rfl) (by rw [hb]; decide)
  | _ =>
    cases Result.ok_injective hs0
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

include ih in
private theorem congruent_lam_branch
    {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {budget budget' : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    (hinv : Inv W G Δ en) (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    {d1 env1 b1} (slot : (EngineRd en).slotVal x = some (.Lam d1 env1 b1))
    (h : Proof.Core.congruent_step.body fs en x y budget = ok (r, en', budget')) :
    congruenceResult W G Δ en en' x y ax ay r := by
  unfold congruenceResult
  core_opaque dsimp only [Proof.Core.congruent_step.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  have hslot1 : (EngineRd en).slotVal x = some v1 := view_val_slot hvw hv1
  cases Option.some.inj (hslot1.symm.trans slot)
  have hslot2 : (EngineRd en).slotVal y = some v2 := view_val_slot hvw hv2
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  let oJoin := (G.handles.val x).join (G.handles.val y)
  obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
  cases v2 with
  | Lam d2 env2 b2 =>
    cases Result.ok_injective hs0
    obtain ⟨σ1, rfl⟩ := hxR.lam_shape hslot1
    obtain ⟨σ2, rfl⟩ := hyR.lam_shape hslot2
    obtain ⟨⟨r1, self1⟩, hdom1, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hdom1Post⟩ := ih.lam_domain hinv hxR (.inl ⟨d1, σ1, b1, rfl⟩) haxB hxA hdom1
    cases r1 with
    | Err e1 =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by assumption)⟩
    | Ok dxV =>
      obtain ⟨dx, hdxR, hdxSc, hdxU, hdxEv⟩ := hdom1Post
      have hyA1 : (G1.handles.val y).Allows Δ := by rw [hp1.ghost.valOrigin hyR]; exact hyA
      obtain ⟨⟨r2, self2⟩, hdom2, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hdom2Post⟩ := ih.lam_domain hp1.inv (hyR.mono hp1.ext) (.inl ⟨d2, σ2, b2, rfl⟩)
        (hp1.sameD.symm ▸ hayB) hyA1 hdom2
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err e2 =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by assumption)⟩
      | Ok dyV =>
        obtain ⟨dy, hdyR, hdySc, hdyU, hdyEv⟩ := hdom2Post
        have huDx2 : UsableBy oJoin (G2.handles.val dxV) := by
          rw [hp2.ghost.valOrigin hdxR]; exact hdxU.trans huX
        have huDy2 : UsableBy oJoin (G2.handles.val dyV) := by
          have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
          exact (hG1y ▸ hdyU).trans huY
        have hdxB2 : dx.Below self2.d.val := hp12.sameD.symm ▸ hdxSc en.d.val haxB
        have hdyB2 : dy.Below self2.d.val := hp12.sameD.symm ▸ hdySc en.d.val hayB
        obtain ⟨⟨r3, self3, bud1⟩, hcgD, h⟩ := bind_eq_ok h
        obtain ⟨G3, hp3, hcgDPost⟩ := ih.congruent hp2.inv (hdxR.mono hp2.ext) hdyR
          hdxB2 hdyB2 (huDx2 Δ hoJoinA) (huDy2 Δ hoJoinA) hcgD
        have hp13 := hp12.trans hp3
        cases r3 with
        | Err e3 =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp13, (by assumption)⟩
        | Ok bDom =>
          cases bDom with
          | false =>
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G3, hp13, fun hc => by cases hc⟩
          | true =>
            obtain ⟨vw3, hvw3, h⟩ := bind_eq_ok h
            obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
            have hv4Eq : v4 = .Lam d1 env1 b1 :=
              Option.some.inj ((view_val_slot hvw3 hv4).symm.trans (hp13.ext.vals x _ hslot1))
            subst v4
            obtain ⟨⟨r4, self4, c4⟩, hunder, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have huDx3 : UsableBy oJoin (G3.handles.val dxV) := by
              rw [hp3.ghost.valOrigin (hdxR.mono hp2.ext)]; exact huDx2
            have huX3 : UsableBy oJoin (G3.handles.val x) := by
              rw [hp13.ghost.valOrigin hxR]; exact huX
            have huY3 : UsableBy oJoin (G3.handles.val y) := by
              rw [hp13.ghost.valOrigin hyR]; exact huY
            obtain ⟨G4, hp4, hunderPost⟩ := ih.under_congruent_step hp3.inv
              (hdxR.mono (hp2.ext.trans hp3.ext)) (hxR.mono hp13.ext) (hyR.mono hp13.ext)
              (fun hc => by cases hc)
              (hp3.sameD.symm ▸ hdxB2) (hp13.sameD.symm ▸ haxB) (hp13.sameD.symm ▸ hayB)
              hoJoinA huDx3 huX3 huY3 hunder
            have hp14 := hp13.trans hp4
            refine ⟨G4, hp14, ?_⟩
            cases r4 with
            | Err _ => assumption
            | Ok bBody =>
              intro hbBody
              obtain ⟨bx, by', hbxEv, hbyEv, hcgBody⟩ := hunderPost hbBody
              have hJoinD : ((G2.handles.val dxV).join (G2.handles.val dyV)).Refines oJoin :=
                origin_join_refines_cg huDx2 huDy2
              have hCgD4 := CongruenceEvidence.mono_locals hp4.ghost.locals (hcgDPost rfl)
              have hDomX4 := Evidence.mono_locals (hp2.trans (hp3.trans hp4)).ghost.locals hdxEv
              have hDomY4 := Evidence.mono_locals (hp3.trans hp4).ghost.locals hdyEv
              have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
              have hσ1B : σ1.Below self3.d.val := by
                have := hp13.sameD.symm ▸ haxB; cases this; assumption
              have hσ2B : σ2.Below self3.d.val := by
                have := hp13.sameD.symm ▸ hayB; cases this; assumption
              intro Δ' hcur hal
              have hd1D := hDomX4 Δ' hcur (huX Δ' hal)
              have hd2D := hDomY4 Δ' hcur (hG1y ▸ huY Δ' hal)
              have ha1D := hbxEv Δ' hcur hal
              have ha2D := hbyEv Δ' hcur hal
              obtain ⟨dirD, hd, hd'⟩ := congruence_direction (hCgD4 Δ' hcur (hJoinD Δ' hal))
              obtain ⟨dirB, hb, hb'⟩ := congruence_direction (hcgBody Δ' hcur hal)
              exact .inl (.congBodyLam (dirD := dirD) (dirB := dirB) hd1D hd2D hd hd' hσ1B hσ2B
                (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2) ha1D ha2D hb hb')
  | _ =>
    cases Result.ok_injective hs0
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

include ih in
private theorem congruent_pi_branch
    {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {budget budget' : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    (hinv : Inv W G Δ en) (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    {d1 env1 b1} (slot : (EngineRd en).slotVal x = some (.Pi d1 env1 b1))
    (h : Proof.Core.congruent_step.body fs en x y budget = ok (r, en', budget')) :
    congruenceResult W G Δ en en' x y ax ay r := by
  unfold congruenceResult
  core_opaque dsimp only [Proof.Core.congruent_step.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  have hslot1 : (EngineRd en).slotVal x = some v1 := view_val_slot hvw hv1
  cases Option.some.inj (hslot1.symm.trans slot)
  have hslot2 : (EngineRd en).slotVal y = some v2 := view_val_slot hvw hv2
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  let oJoin := (G.handles.val x).join (G.handles.val y)
  obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
  cases v2 with
  | Pi d2 env2 b2 =>
    cases Result.ok_injective hs0
    obtain ⟨σ1, rfl⟩ := hxR.pi_shape hslot1
    obtain ⟨σ2, rfl⟩ := hyR.pi_shape hslot2
    obtain ⟨⟨r1, self1⟩, hdom1, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hdom1Post⟩ := ih.lam_domain hinv hxR (.inr trivial) haxB hxA hdom1
    cases r1 with
    | Err e1 =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by assumption)⟩
    | Ok dxV =>
      obtain ⟨dx, hdxR, hdxSc, hdxU, hdxEv⟩ := hdom1Post
      have hyA1 : (G1.handles.val y).Allows Δ := by rw [hp1.ghost.valOrigin hyR]; exact hyA
      obtain ⟨⟨r2, self2⟩, hdom2, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hdom2Post⟩ := ih.lam_domain hp1.inv (hyR.mono hp1.ext) (.inr trivial)
        (hp1.sameD.symm ▸ hayB) hyA1 hdom2
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err e2 =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by assumption)⟩
      | Ok dyV =>
        obtain ⟨dy, hdyR, hdySc, hdyU, hdyEv⟩ := hdom2Post
        have huDx2 : UsableBy oJoin (G2.handles.val dxV) := by
          rw [hp2.ghost.valOrigin hdxR]; exact hdxU.trans huX
        have huDy2 : UsableBy oJoin (G2.handles.val dyV) := by
          have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
          exact (hG1y ▸ hdyU).trans huY
        have hdxB2 : dx.Below self2.d.val := hp12.sameD.symm ▸ hdxSc en.d.val haxB
        have hdyB2 : dy.Below self2.d.val := hp12.sameD.symm ▸ hdySc en.d.val hayB
        obtain ⟨⟨r3, self3, bud1⟩, hcgD, h⟩ := bind_eq_ok h
        obtain ⟨G3, hp3, hcgDPost⟩ := ih.congruent hp2.inv (hdxR.mono hp2.ext) hdyR
          hdxB2 hdyB2 (huDx2 Δ hoJoinA) (huDy2 Δ hoJoinA) hcgD
        have hp13 := hp12.trans hp3
        cases r3 with
        | Err e3 =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp13, (by assumption)⟩
        | Ok bDom =>
          cases bDom with
          | false =>
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G3, hp13, fun hc => by cases hc⟩
          | true =>
            obtain ⟨vw3, hvw3, h⟩ := bind_eq_ok h
            obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
            have hv4Eq : v4 = .Pi d1 env1 b1 :=
              Option.some.inj ((view_val_slot hvw3 hv4).symm.trans (hp13.ext.vals x _ hslot1))
            subst v4
            obtain ⟨⟨r4, self4, c4⟩, hunder, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have huDx3 : UsableBy oJoin (G3.handles.val dxV) := by
              rw [hp3.ghost.valOrigin (hdxR.mono hp2.ext)]; exact huDx2
            have huX3 : UsableBy oJoin (G3.handles.val x) := by
              rw [hp13.ghost.valOrigin hxR]; exact huX
            have huY3 : UsableBy oJoin (G3.handles.val y) := by
              rw [hp13.ghost.valOrigin hyR]; exact huY
            obtain ⟨G4, hp4, hunderPost⟩ := ih.under_congruent_step hp3.inv
              (hdxR.mono (hp2.ext.trans hp3.ext)) (hxR.mono hp13.ext) (hyR.mono hp13.ext)
              (fun _ => ⟨trivial, trivial⟩)
              (hp3.sameD.symm ▸ hdxB2) (hp13.sameD.symm ▸ haxB) (hp13.sameD.symm ▸ hayB)
              hoJoinA huDx3 huX3 huY3 hunder
            have hp14 := hp13.trans hp4
            refine ⟨G4, hp14, ?_⟩
            cases r4 with
            | Err _ => assumption
            | Ok bBody =>
              intro hbBody
              obtain ⟨bx, by', hbxEv, hbyEv, hcgBody⟩ := hunderPost hbBody
              have hJoinD : ((G2.handles.val dxV).join (G2.handles.val dyV)).Refines oJoin :=
                origin_join_refines_cg huDx2 huDy2
              have hCgD4 := CongruenceEvidence.mono_locals hp4.ghost.locals (hcgDPost rfl)
              have hDomX4 := Evidence.mono_locals (hp2.trans (hp3.trans hp4)).ghost.locals hdxEv
              have hDomY4 := Evidence.mono_locals (hp3.trans hp4).ghost.locals hdyEv
              have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
              have hσ1B : σ1.Below self3.d.val := by
                have := hp13.sameD.symm ▸ haxB; cases this; assumption
              have hσ2B : σ2.Below self3.d.val := by
                have := hp13.sameD.symm ▸ hayB; cases this; assumption
              intro Δ' hcur hal
              have hd1D := hDomX4 Δ' hcur (huX Δ' hal)
              have hd2D := hDomY4 Δ' hcur (hG1y ▸ huY Δ' hal)
              have ha1D := hbxEv Δ' hcur hal
              have ha2D := hbyEv Δ' hcur hal
              obtain ⟨dirD, hd, hd'⟩ := congruence_direction (hCgD4 Δ' hcur (hJoinD Δ' hal))
              obtain ⟨dirB, hb, hb'⟩ := congruence_direction (hcgBody Δ' hcur hal)
              exact .inl (.congBodyPi (.congPi (dirD := dirD) (dirB := dirB) hd1D hd2D hd hd' hσ1B hσ2B
                (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2) ha1D ha2D hb hb'))
  | _ =>
    cases Result.ok_injective hs0
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

end

theorem congruent_step_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    CongruentBodySpec W (Proof.Core.congruent_step (Proof.Core.body fs)) := by
  unfold CongruentBodySpec
  intro G Δ en en' x y budget budget' ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.congruent_step.eq_body] at h
  core_opaque dsimp only [Proof.Core.congruent_step.body] at h
  have original := h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only [hvw, bind_ok] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  have hslot1 : (EngineRd en).slotVal x = some v1 := view_val_slot hvw hv1
  have hslot2 : (EngineRd en).slotVal y = some v2 := view_val_slot hvw hv2
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  cases v1 with
  | Neutral hx sx =>
    exact congruent_neutral_branch ih hinv hxR hyR haxB hayB hxA hyA hslot1 original
  | Lam d1 env1 b1 =>
    exact congruent_lam_branch ih hinv hxR hyR haxB hayB hxA hyA hslot1 original
  | Pi d1 env1 b1 =>
    exact congruent_pi_branch ih hinv hxR hyR haxB hayB hxA hyA hslot1 original
  | «Sort» la =>
    cases v2 with
    | «Sort» lb =>
      obtain ⟨u, rfl, hu⟩ := hxR.sort_shape hslot1
      obtain ⟨v, rfl, hv⟩ := hyR.sort_shape hslot2
      obtain ⟨⟨b1, self1⟩, hleq, hs0⟩ := bind_eq_ok hs0
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hp1, htrue, _⟩ := Inv.of_level_eq hinv hu hv hleq
      refine ⟨G, hp1, fun hb => ?_⟩
      rw [htrue hb]
      exact fun _ _ _ => .inl .congBodyRefl
    | _ =>
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | Nat na =>
    cases v2 with
    | Nat nb =>
      obtain ⟨ka, rfl, hna⟩ := hxR.nat_shape hslot1
      obtain ⟨kb, rfl, hnb⟩ := hyR.nat_shape hslot2
      obtain ⟨ia, hia, hs0⟩ := bind_eq_ok hs0
      obtain ⟨a1, ha1, hs0⟩ := bind_eq_ok hs0
      obtain ⟨ib, hib, hs0⟩ := bind_eq_ok hs0
      obtain ⟨a2, ha2, hs0⟩ := bind_eq_ok hs0
      obtain ⟨b1, hb1, hs0⟩ := bind_eq_ok hs0
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨G, EnginePost.refl hinv, fun hb => ?_⟩
      subst hb
      have hiaV : ia.val = na.val := by
        simp only [lift] at hia; cases Result.ok_injective hia; exact usize_cast_u32_val_cg na
      have hibV : ib.val = nb.val := by
        simp only [lift] at hib; cases Result.ok_injective hib; exact usize_cast_u32_val_cg nb
      have haGet := vec_index_usize_cg ha1; rw [hiaV] at haGet
      have hbGet := vec_index_usize_cg ha2; rw [hibV] at hbGet
      obtain ⟨na0, hna0, hkaEq⟩ := hna
      obtain ⟨nb0, hnb0, hkbEq⟩ := hnb
      rw [haGet] at hna0; cases hna0
      rw [hbGet] at hnb0; cases hnb0
      unfold alloc.sync.Arc.eq num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint
        num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq at hb1
      have hEqBig : a1.val = a2.val := of_decide_eq_true (Result.ok_injective hb1)
      rw [← hkaEq, ← hkbEq, hEqBig]
      exact fun _ _ _ => .inl .congBodyRefl
    | _ =>
      cases Result.ok_injective hs0
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
  | _ =>
    cases Result.ok_injective hs0
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

/-! ### 5. `congruent_body` -/

theorem congruent_body_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    CongruentBodySpec W (Proof.Core.congruent_body (Proof.Core.body fs)) := by
  unfold CongruentBodySpec
  intro G Δ en en' x y budget budget' ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.congruent_body.eq_body] at h
  core_opaque dsimp only [Proof.Core.congruent_body.body] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hxy : x = y := by
      unfold nbe.V.Insts.CoreCmpPartialEqV.eq at hb
      exact of_decide_eq_true (Result.ok_injective hb)
    subst hxy
    have haEq : ax = ay := hxR.functional hyR
    subst haEq
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl .congBodyRefl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbud0 : budget = 0#u32
    · simp only [hbud0, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    · simp only [hbud0, ↓reduceIte] at h
      obtain ⟨bud1, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, self1⟩, hsc, h⟩ := bind_eq_ok h
      obtain ⟨hpSc, hokSc, hfiSc, hscSound⟩ := Inv.of_same_closure hinv hxR hyR hsc
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, hpSc, hfiSc e1 rfl⟩
      | Ok bSc =>
        have hself1Eq := hokSc bSc rfl
        subst hself1Eq
        cases bSc with
        | true =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl (.congBodyClosure (hscSound rfl))⟩
        | false =>
          exact ih.congruent_step hinv hxR hyR haxB hayB hxA hyA h

/-! ### Twin replay of `congruent_body_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The twin's pure member of `nbe.Engine.congruent_body`. -/
noncomputable abbrev congruentBodyMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_body.member

/-- `congruent_body_step` over the twin's pure member. -/
theorem congruent_body_stepP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hCongruentStep : ∀ q, AllReplies (LegalReply c own) q →
      CongruentBodySpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step.index) q (x1, x2, x3, x4)))
    (hSameClosure : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {x y : nbe.V} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en x y).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en x y).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.Engine.same_closure en x y = ok out) :
    ∀ q, AllReplies (LegalReply c own) q →
      CongruentBodySpec W (fun en x y budget =>
        atCursor (fun x => (congruentBodyMember x).evalWith cc (congruentBodyMember x).entry) q (en, x, y, budget)) := by
  unfold CongruentBodySpec
  intro q hleg G Δ en en' x y budget budget' ax ay r hinv hxR hyR haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [congruentBodyMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_body.member.eq_body] at h
  obtain ⟨b, hb, h⟩ := bind_lift_ok h
  cases b with
  | true =>
    rw [dite_eq_left rfl] at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hxy : x = y := by
      unfold nbe.V.Insts.CoreCmpPartialEqV.eq at hb
      exact of_decide_eq_true (Result.ok_injective hb)
    subst hxy
    have haEq : ax = ay := hxR.functional hyR
    subst haEq
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl .congBodyRefl⟩
  | false =>
    rw [dite_eq_right Bool.false_ne_true] at h
    by_cases hbud0 : budget = 0#u32
    · rw [dite_eq_left hbud0] at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    · rw [dite_eq_right hbud0] at h
      obtain ⟨bud1, hb1, h⟩ := bind_lift_ok h
      obtain ⟨⟨r1, self1⟩, q2, hscT, h⟩ := bind_body_ok h
      have hsc : nbe.Engine.same_closure en x y = ok (r1, self1) := hSameClosure hinv hscT hleg
      have hleg2 : AllReplies (LegalReply c own) q2 := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hscT; exact allReplies_suffix hleg
      obtain ⟨hpSc, hokSc, hfiSc, hscSound⟩ := Inv.of_same_closure hinv hxR hyR hsc
      dsimp only at h
      cases r1 with
      | Err e1 =>
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, hpSc, hfiSc e1 rfl⟩
      | Ok bSc =>
        have hself1Eq := hokSc bSc rfl
        subst hself1Eq
        dsimp only at h
        cases bSc with
        | true =>
          dsimp only at h
          replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl (.congBodyClosure (hscSound rfl))⟩
        | false =>
          dsimp only at h
          replace h := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h
          exact (hCongruentStep q2 hleg2) hinv hxR hyR haxB hayB hxA hyA
            (atCursor_of (MBody.evalWith_call_ok h))

/-! ### 6. `congruent` -/

theorem congruent_fn_step {W : World} {fs : Proof.Core.Functions}
    (ih : CoreContract W fs) :
    CongruentSpec W (Proof.Core.congruent (Proof.Core.body fs)) := by
  unfold CongruentSpec
  intro G Δ en en' x y budget budget' ax ay r hinv hxR hyR haxB hayB hxA hyA h
  rw [Proof.Core.congruent.eq_body] at h
  core_opaque dsimp only [Proof.Core.congruent.body] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hxy : x = y := by
      unfold nbe.V.Insts.CoreCmpPartialEqV.eq at hb
      exact of_decide_eq_true (Result.ok_injective hb)
    subst hxy
    have haEq : ax = ay := hxR.functional hyR
    subst haEq
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl .congRefl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbud0 : budget = 0#u32
    · simp only [hbud0, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    · simp only [hbud0, ↓reduceIte] at h
      obtain ⟨bud1, _, h⟩ := bind_eq_ok h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      obtain ⟨eager, heager, h⟩ := bind_eq_ok h
      obtain ⟨tEq, htEq, h⟩ := bind_eq_ok h
      obtain ⟨oEq, hoEq, h⟩ := bind_eq_ok h
      have hKeyOrd := pack_ordered_spec hb1 hkey
      cases oEq with
      | some _ =>
        simp only [core.option.Option.is_some] at h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨G, EnginePost.refl hinv, fun _ Δ' hcur hal => ?_⟩
        rcases hKeyOrd with ⟨_, hxyK⟩ | ⟨_, hyxK⟩
        · have hConv := array_equal_get_spec hinv htEq hoEq hxyK hxR hyR
          rcases hConv Δ' hcur hal with h1 | h2
          · exact .inl (.congConv (dir := true) (fun _ => h1) (fun h => by cases h))
          · exact .inl (.congConv (dir := false) (fun h => by cases h) (fun _ => h2))
        · have hConv := conv_evidence_comm hyA hxA (array_equal_get_spec hinv htEq hoEq hyxK hyR hxR)
          rcases hConv Δ' hcur hal with h1 | h2
          · exact .inl (.congConv (dir := true) (fun _ => h1) (fun h => by cases h))
          · exact .inl (.congConv (dir := false) (fun h => by cases h) (fun _ => h2))
      | none =>
        simp only [core.option.Option.is_some] at h
        obtain ⟨⟨r1, self1⟩, hsc, h⟩ := bind_eq_ok h
        obtain ⟨hpSc, hokSc, hfiSc, hscSound⟩ := Inv.of_same_closure hinv hxR hyR hsc
        cases r1 with
        | Err e1 =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, hpSc, hfiSc e1 rfl⟩
        | Ok bSc =>
          have hself1Eq := hokSc bSc rfl
          subst hself1Eq
          cases bSc with
          | true =>
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl (.congClosure (hscSound rfl))⟩
          | false =>
            obtain ⟨tInc, _, h⟩ := bind_eq_ok h
            obtain ⟨oInc, _, h⟩ := bind_eq_ok h
            cases oInc with
            | some _ =>
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
            | none =>
              obtain ⟨⟨r2, self2, bud2⟩, hstep, h⟩ := bind_eq_ok h
              obtain ⟨G2, hp2, hstepPost⟩ := ih.congruent_step hinv hxR hyR haxB hayB hxA hyA hstep
              cases r2 with
              | Err e2 =>
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G2, hp2, (by assumption)⟩
              | Ok val1 =>
                obtain ⟨s', hs', h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                have live : key ≠ core.num.U64.MAX := by
                  rcases hKeyOrd with ⟨_, hxy⟩ | ⟨_, hyx⟩
                  · exact table_key_pair_live hxy (.inl (val_read_lt_max hinv.clearable hxR))
                  · exact table_key_pair_live hyx (.inl (val_read_lt_max hinv.clearable hyR))
                have hrec := record_congruence_spec hp2.inv live hs' (fun hval => by
                  have hBody := hstepPost hval
                  have hConvXY : ConversionEvidence W G2.locals ((G2.handles.val x).join (G2.handles.val y)) ax ay := by
                    rw [hp2.ghost.valOrigin hxR, hp2.ghost.valOrigin hyR]
                    intro Δ' hcur hal
                    rcases hBody Δ' hcur hal with h1 | h2
                    · exact .inl (.convCong (.congOfBody h1))
                    · exact .inr (.convCong (.congOfBody h2))
                  rcases hKeyOrd with ⟨_, hxyK⟩ | ⟨_, hyxK⟩
                  · exact ⟨x, y, ax, ay, hxyK, hxR.mono hp2.ext, hyR.mono hp2.ext, hConvXY⟩
                  · exact ⟨y, x, ay, ax, hyxK, hyR.mono hp2.ext, hxR.mono hp2.ext,
                      conv_evidence_comm (by rw [hp2.ghost.valOrigin hxR]; exact hxA)
                        (by rw [hp2.ghost.valOrigin hyR]; exact hyA) hConvXY⟩)
                refine ⟨G2, hp2.trans hrec, fun hval Δ' hcur hal => ?_⟩
                rcases hstepPost hval Δ' hcur hal with h1 | h2
                · exact .inl (.congOfBody h1)
                · exact .inr (.congOfBody h2)

/-! ### Twin replay of `congruent_fn_step` over the pure member -/

/-- The twin's pure member of `nbe.Engine.congruent`. -/
noncomputable abbrev congruentMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent.member

/-- `congruent_fn_step` over the twin's pure member. -/
theorem congruent_fn_stepP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hCongruentStep : ∀ q, AllReplies (LegalReply c own) q →
      CongruentBodySpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step.index) q (x1, x2, x3, x4)))
    (hSameClosure : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {x y : nbe.V} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en x y).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_closure en x y).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.Engine.same_closure en x y = ok out) :
    ∀ q, AllReplies (LegalReply c own) q →
      CongruentSpec W (fun en x y budget =>
        atCursor (fun x => (congruentMember x).evalWith cc (congruentMember x).entry) q (en, x, y, budget)) := by
  unfold CongruentSpec
  intro q hleg G Δ en en' x y budget budget' ax ay r hinv hxR hyR haxB hayB hxA hyA h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [congruentMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent.member.eq_body] at h
  obtain ⟨b, hb, h⟩ := bind_lift_ok h
  cases b with
  | true =>
    rw [dite_eq_left rfl] at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hxy : x = y := by
      unfold nbe.V.Insts.CoreCmpPartialEqV.eq at hb
      exact of_decide_eq_true (Result.ok_injective hb)
    subst hxy
    have haEq : ax = ay := hxR.functional hyR
    subst haEq
    exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl .congRefl⟩
  | false =>
    rw [dite_eq_right Bool.false_ne_true] at h
    by_cases hbud0 : budget = 0#u32
    · rw [dite_eq_left hbud0] at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    · rw [dite_eq_right hbud0] at h
      obtain ⟨bud1, hwsub, h⟩ := bind_lift_ok h
      obtain ⟨b1, hb1, h⟩ := bind_lift_ok h
      obtain ⟨key, hkey, h⟩ := bind_lift_ok h
      obtain ⟨eager, heager, h⟩ := bind_lift_ok h
      obtain ⟨tEq, htEq, h⟩ := bind_lift_ok h
      obtain ⟨oEq, hoEq, h⟩ := bind_lift_ok h
      have hKeyOrd := pack_ordered_spec hb1 hkey
      cases oEq with
      | some _ =>
        dsimp only at h
        replace h := (evalWith_dite_pos (p := (core.option.Option.is_some (some _) = true)) (by rfl)).symm.trans h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨G, EnginePost.refl hinv, fun _ Δ' hcur hal => ?_⟩
        rcases hKeyOrd with ⟨_, hxyK⟩ | ⟨_, hyxK⟩
        · have hConv := array_equal_get_spec hinv htEq hoEq hxyK hxR hyR
          rcases hConv Δ' hcur hal with h1 | h2
          · exact .inl (.congConv (dir := true) (fun _ => h1) (fun h => by cases h))
          · exact .inl (.congConv (dir := false) (fun h => by cases h) (fun _ => h2))
        · have hConv := conv_evidence_comm hyA hxA (array_equal_get_spec hinv htEq hoEq hyxK hyR hxR)
          rcases hConv Δ' hcur hal with h1 | h2
          · exact .inl (.congConv (dir := true) (fun _ => h1) (fun h => by cases h))
          · exact .inl (.congConv (dir := false) (fun h => by cases h) (fun _ => h2))
      | none =>
        dsimp only at h
        replace h := (evalWith_dite_neg (p := (core.option.Option.is_some (none : Option Unit) = true)) (by simp)).symm.trans h
        obtain ⟨⟨r1, self1⟩, q2, hscT, h⟩ := bind_body_ok h
        have hleg2 : AllReplies (LegalReply c own) q2 := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hscT; exact allReplies_suffix hleg
        have hsc : nbe.Engine.same_closure en x y = ok (r1, self1) := hSameClosure hinv hscT hleg
        obtain ⟨hpSc, hokSc, hfiSc, hscSound⟩ := Inv.of_same_closure hinv hxR hyR hsc
        dsimp only at h
        cases r1 with
        | Err e1 =>
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, hpSc, hfiSc e1 rfl⟩
        | Ok bSc =>
          have hself1Eq := hokSc bSc rfl
          subst hself1Eq
          cases bSc with
          | true =>
            dsimp only at h
            replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, fun _ _ _ _ => .inl (.congClosure (hscSound rfl))⟩
          | false =>
            dsimp only at h
            replace h := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h
            obtain ⟨tInc, hinc, h⟩ := bind_lift_ok h
            obtain ⟨oInc, hoInc, h⟩ := bind_lift_ok h
            cases oInc with
            | some _ =>
              replace h := (evalWith_dite_pos (p := (core.option.Option.is_some (some _) = true)) (by rfl)).symm.trans h
              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
            | none =>
              replace h := (evalWith_dite_neg (p := (core.option.Option.is_some (none : Option Unit) = true)) (by simp)).symm.trans h
              obtain ⟨⟨r2, self2, bud2⟩, q3, hstepT, h⟩ := bind_call_ok h
              have hleg3 : AllReplies (LegalReply c own) q3 := by
                obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hstepT; exact allReplies_suffix hleg2
              obtain ⟨G2, hp2, hstepPost⟩ := (hCongruentStep q2 hleg2) hinv hxR hyR haxB hayB hxA hyA
                (atCursor_of hstepT)
              cases r2 with
              | Err e2 =>
                obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨G2, hp2, (by assumption)⟩
              | Ok val1 =>
                obtain ⟨hv, -⟩ := MBody.evalWith_lift_ok h
                obtain ⟨s', hs', hv⟩ := bind_eq_ok hv
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hv)
                have live : key ≠ core.num.U64.MAX := by
                  rcases hKeyOrd with ⟨_, hxy⟩ | ⟨_, hyx⟩
                  · exact table_key_pair_live hxy (.inl (val_read_lt_max hinv.clearable hxR))
                  · exact table_key_pair_live hyx (.inl (val_read_lt_max hinv.clearable hyR))
                have hrec := record_congruence_spec hp2.inv live hs' (fun hval => by
                  have hBody := hstepPost hval
                  have hConvXY : ConversionEvidence W G2.locals ((G2.handles.val x).join (G2.handles.val y)) ax ay := by
                    rw [hp2.ghost.valOrigin hxR, hp2.ghost.valOrigin hyR]
                    intro Δ' hcur hal
                    rcases hBody Δ' hcur hal with h1 | h2
                    · exact .inl (.convCong (.congOfBody h1))
                    · exact .inr (.convCong (.congOfBody h2))
                  rcases hKeyOrd with ⟨_, hxyK⟩ | ⟨_, hyxK⟩
                  · exact ⟨x, y, ax, ay, hxyK, hxR.mono hp2.ext, hyR.mono hp2.ext, hConvXY⟩
                  · exact ⟨y, x, ay, ax, hyxK, hyR.mono hp2.ext, hxR.mono hp2.ext,
                      conv_evidence_comm (by rw [hp2.ghost.valOrigin hxR]; exact hxA)
                        (by rw [hp2.ghost.valOrigin hyR]; exact hyA) hConvXY⟩)
                refine ⟨G2, hp2.trans hrec, fun hval Δ' hcur hal => ?_⟩
                rcases hstepPost hval Δ' hcur hal with h1 | h2
                · exact .inl (.congOfBody h1)
                · exact .inr (.congOfBody h2)

private noncomputable abbrev congruentStepMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step.member

section
variable {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hCongruent : ∀ q, AllReplies (LegalReply cl own) q →
      CongruentSpec W (fun en x y budget =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent.index) q (en, x, y, budget)))
    (hDomain : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hUnder : ∀ q, AllReplies (LegalReply cl own) q →
      UnderCongruentStepSpec W (fun en dom args =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.under01Boolcongruent_stepclosure.index) q
          (en, dom, args.1, args.2.1, args.2.2.1, args.2.2.2)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      CongruentStepLoopSpec W
        (fun iter en x y budget hx sx hy sy hx1 sx1 hy1 sy1 ax ay len ev ctx pack extra declMeta ev1 ctx1 =>
          atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step_loop.index) q
            (iter, en, x, y, budget, hx, sx, hy, sy, hx1, sx1, hy1, sy1, ax, ay, len,
              ev, ctx, pack, extra, declMeta, ev1, ctx1)))
    (hSameHead : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {x y : nbe.V} {out} {q rest : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = ok (out, rest) →
      AllReplies (LegalReply cl own) q → nbe.Engine.same_head en x y = ok out)
    (hLevelEq : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {a b : U32} {out} {q rest : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).entry q = ok (out, rest) →
      AllReplies (LegalReply cl own) q → nbe.Engine.level_eq en a b = ok out)

private abbrev CongruentRun := MBody pureSignature (Fin 150)
  Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
  Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out

private abbrev CongruentOutput := core.result.Result Bool nbe.Fail × nbe.Engine × U32

private theorem congruent_false {G Δ} {en en' : nbe.Engine} {budget budget' : U32}
    {x y : nbe.V} {ax ay : CVal} {r : core.result.Result Bool nbe.Fail}
    {q mid rest : Cursor pureSignature} {s : Unit ⊕ CongruentOutput}
    {tail : Unit → CongruentRun CongruentOutput}
    (hinv : Inv W G Δ en)
    (sel : let body : CongruentRun (Unit ⊕ CongruentOutput) := MBody.lift (ok (.inr (.Ok false, en, budget)))
           body.evalWith cc body.entry q = ok (s, mid))
    (fin : let body : CongruentRun CongruentOutput := Sum.casesOn s tail (fun v => MBody.lift (ok v))
           body.evalWith cc body.entry mid = ok ((r, en', budget'), rest)) :
    congruenceResult W G Δ en en' x y ax ay r := by
  obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok sel
  cases Result.ok_injective eq
  obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok fin
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
  exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩

private abbrev ProjectionResult := Unit ⊕ (CongruentOutput ⊕ (nbe.Engine × U32))

private noncomputable def projection_match (en : nbe.Engine) (budget : U32) (hx hy : nbe.Head) :
    CongruentRun ProjectionResult :=
  nbe.Head.casesOn hx
    (fun _ _ => MBody.lift (ok (.inl ()))) (fun _ => MBody.lift (ok (.inl ())))
    (fun nx ix rx => MBody.bind (α := ProjectionResult) (nbe.Head.casesOn hy
      (fun _ _ => MBody.lift (ok (.inl ()))) (fun _ => MBody.lift (ok (.inl ())))
      (fun ny iy ry =>
        if _ : (nx != ny) = true then MBody.lift (ok (.inr (.inl (.Ok false, en, budget))))
        else if _ : (ix != iy) = true then MBody.lift (ok (.inr (.inl (.Ok false, en, budget))))
        else MBody.bind (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent.index
          (en, rx, ry, budget)) fun a => MBody.lift
            (let (r, self1, budget1) := a
             match r with
             | .Ok b => if b = true then ok (.inr (.inr (self1, budget1)))
                        else ok (.inr (.inl (r, self1, budget1)))
             | .Err _ => ok (.inr (.inl (r, self1, budget1))))
      ) (fun _ _ _ => MBody.lift (ok (.inl ())))) fun a => MBody.lift
        (match a with
         | .inl _ => ok (.inl ())
         | .inr _ => ok a))
    (fun _ _ _ => MBody.lift (ok (.inl ())))

include hCongruent in
private theorem projection_match_spec
    {G Δ en x y chx chy xs ys hx hy sx sy budget q q1 s1}
    (hinv : Inv W G Δ en)
    (hxR : ReadsVal (EngineRd en) x (.neutral chx xs)) (hyR : ReadsVal (EngineRd en) y (.neutral chy ys))
    (haxB : (CVal.neutral chx xs).Below en.d.val) (hayB : (CVal.neutral chy ys).Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hslot1 : (EngineRd en).slotVal x = some (.Neutral hx sx))
    (hslot2 : (EngineRd en).slotVal y = some (.Neutral hy sy))
    (hq : AllReplies (LegalReply cl own) q)
    (hs1 : (projection_match en budget hx hy).evalWith cc (projection_match en budget hx hy).entry q =
      ok (s1, q1)) :
        (∀ r' self1 bud1, s1 = .inr (.inl (r', self1, bud1)) →
          ∃ G1, EnginePost W G Δ en self1 G1 ∧ (∀ b, r' = .Ok b → b = false) ∧
    (∀ f, r' = .Err f → FailureIn W G1 Δ self1 f)) ∧
        (∀ self1 bud1, s1 = .inr (.inr (self1, bud1)) →
          ∃ G1, EnginePost W G Δ en self1 G1 ∧
            ∃ n i rx ry, chx = .proj n i rx ∧ chy = .proj n i ry ∧
              CongruenceEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) rx ry) := by
  let oJoin := (G.handles.val x).join (G.handles.val y)
  obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
  cases hx with
  | Proj nx ix rxV =>
    obtain ⟨s1', qProj, hs1', hs1⟩ := MBody.evalWith_bind_ok hs1
    cases hy with
    | Proj ny iy ryV =>
      by_cases hnx : nx = ny
      · subst ny
        have sameN : ¬ (nx != nx) = true := by simp
        replace hs1' := (evalWith_dite_neg sameN).symm.trans hs1'
        by_cases hix : ix = iy
        · subst iy
          have sameI : ¬ (ix != ix) = true := by simp
          replace hs1' := (evalWith_dite_neg sameI).symm.trans hs1'
          obtain ⟨rx, rfl⟩ : ∃ rx, chx = .proj nx ix.val rx := by
            cases hxR with | neutral hsv hhd _ =>
              rw [hslot1] at hsv; cases hsv; cases hhd; exact ⟨_, rfl⟩
          obtain ⟨ry, rfl⟩ : ∃ ry, chy = .proj nx ix.val ry := by
            cases hyR with | neutral hsv hhd _ =>
              rw [hslot2] at hsv; cases hsv; cases hhd; exact ⟨_, rfl⟩
          obtain ⟨hrxR, hurx, hrxB⟩ := neu_proj_usable_cg hinv hslot1 hxR
          obtain ⟨hryR, hury, hryB⟩ := neu_proj_usable_cg hinv hslot2 hyR
          have hurxJ : UsableBy oJoin (G.handles.val rxV) := hurx.trans huX
          have huryJ : UsableBy oJoin (G.handles.val ryV) := hury.trans huY
          obtain ⟨⟨rP, self1, bud1⟩, _, hcgP, mapProj⟩ := bind_call_ok hs1'
          obtain ⟨G1, hp1, hcgPPost⟩ := hCongruent q hq hinv hrxR hryR
            (hrxB _ haxB).1 (hryB _ hayB).1 (hurxJ Δ hoJoinA) (huryJ Δ hoJoinA) (atCursor_of hcgP)
          cases rP with
          | Err eP =>
            obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok mapProj
            cases Result.ok_injective eq
            obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1
            cases Result.ok_injective eq
            exact ⟨
              (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h), fun _ hf => (by cases hf; assumption)⟩),
              fun _ _ hc => by cases hc⟩
          | Ok bP =>
            cases bP with
            | false =>
              obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok mapProj
              cases Result.ok_injective eq
              obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1
              cases Result.ok_injective eq
              exact ⟨
                (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h; rfl), fun _ hf => (by cases hf)⟩),
                fun _ _ hc => by cases hc⟩
            | true =>
              obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok mapProj
              cases Result.ok_injective eq
              obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1
              cases Result.ok_injective eq
              have hJoinR : ((G.handles.val rxV).join (G.handles.val ryV)).Refines oJoin :=
                origin_join_refines_cg hurxJ huryJ
              exact ⟨
                (fun _ _ _ hc => by cases hc),
                fun _ _ hc => by
                  cases hc
                  exact ⟨G1, hp1, nx, ix.val, rx, ry, rfl, rfl,
                    fun Δ' hcur hal => hcgPPost rfl Δ' hcur (hJoinR Δ' hal)⟩⟩
        · have hneI : (ix != iy) = true := bne_iff_ne.mpr hix
          replace hs1' := (evalWith_dite_pos hneI).symm.trans hs1'
          obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1'
          cases Result.ok_injective eq
          obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1
          cases Result.ok_injective eq
          exact ⟨
            (fun _ _ _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv, (fun _ h => by cases h; rfl), (fun _ hf => by cases hf)⟩),
            fun _ _ hc => by cases hc⟩
      · have hneN : (nx != ny) = true := bne_iff_ne.mpr hnx
        replace hs1' := (evalWith_dite_pos hneN).symm.trans hs1'
        obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1'
        cases Result.ok_injective eq
        obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective eq
        exact ⟨
          (fun _ _ _ hc => by cases hc; exact ⟨G, EnginePost.refl hinv, (fun _ h => by cases h; rfl), (fun _ hf => by cases hf)⟩),
          fun _ _ hc => by cases hc⟩
    | _ =>
      obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1'
      cases Result.ok_injective eq
      obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1
      cases Result.ok_injective eq
      exact ⟨(fun _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  | _ =>
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1
    cases Result.ok_injective eq
    exact ⟨(fun _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩

private noncomputable def compare_heads (en : nbe.Engine) (x y : nbe.V) (budget : U32)
    (s1 : ProjectionResult) : CongruentRun ((nbe.Engine × U32) ⊕ CongruentOutput) :=
  Sum.casesOn s1
    (fun _ => MBody.bind (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y))
      fun a => MBody.lift (let (b, self1) := a
                           if b = true then ok (.inl (self1, budget))
                           else ok (.inr (.Ok false, self1, budget))))
    (fun v => MBody.lift (match v with
      | .inl t => ok (.inr t)
      | .inr p => ok (.inl p)))

include hCongruent hSameHead in
private theorem neutral_head_spec
    {G Δ en x y chx chy xs ys hx hy sx sy budget q q1 s1 q2 s2}
    (hinv : Inv W G Δ en)
    (hxR : ReadsVal (EngineRd en) x (.neutral chx xs)) (hyR : ReadsVal (EngineRd en) y (.neutral chy ys))
    (haxB : (CVal.neutral chx xs).Below en.d.val) (hayB : (CVal.neutral chy ys).Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hslot1 : (EngineRd en).slotVal x = some (.Neutral hx sx))
    (hslot2 : (EngineRd en).slotVal y = some (.Neutral hy sy))
    (hq : AllReplies (LegalReply cl own) q)
    (hs1 : (projection_match en budget hx hy).evalWith cc (projection_match en budget hx hy).entry q =
      ok (s1, q1))
    (legal₁ : AllReplies (LegalReply cl own) q1)
    (hs2 : (compare_heads en x y budget s1).evalWith cc (compare_heads en x y budget s1).entry q1 =
      ok (s2, q2)) :
    (∀ self1 bud1, s2 = .inl (self1, bud1) →
      ∃ G1, EnginePost W G Δ en self1 G1 ∧
        (SameHead W chx chy ∨
          ∃ n i rx ry, chx = .proj n i rx ∧ chy = .proj n i ry ∧
            CongruenceEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) rx ry)) ∧
    (∀ r' self1 bud1, s2 = .inr (r', self1, bud1) →
      ∃ G1, EnginePost W G Δ en self1 G1 ∧ (∀ b, r' = .Ok b → b = false) ∧
  (∀ f, r' = .Err f → FailureIn W G1 Δ self1 f)) := by
  have hs1Spec := projection_match_spec hCongruent hinv hxR hyR haxB hayB hxA hyA
    hslot1 hslot2 hq (budget := budget) hs1
  cases s1 with
  | inl _ =>
    obtain ⟨⟨bsh, self1⟩, _, headRun, hs2⟩ := bind_body_ok hs2
    have hsh := hSameHead hinv headRun legal₁
    obtain ⟨hs2, _⟩ := MBody.evalWith_lift_ok hs2
    obtain ⟨hp1, hshSound⟩ := Inv.of_same_head hinv hxR hyR hsh
    cases bsh with
    | true =>
      simp at hs2
      cases hs2
      have ⟨hx0, hy0, xs0, ys0, heq1, heq2, hsh'⟩ := hshSound rfl
      cases heq1; cases heq2
      exact ⟨(fun _ _ hc => by cases hc; exact ⟨G, hp1, .inl hsh'⟩),
        fun _ _ _ hc => by cases hc⟩
    | false =>
      simp at hs2
      cases hs2
      refine ⟨(fun _ _ hc => by cases hc), fun r' _ _ hc => ?_⟩
      cases hc
      exact ⟨G, hp1, (fun b hb => by cases hb; rfl), (fun _ hf => by cases hf)⟩
  | inr s3 =>
    cases s3 with
    | inl t =>
      obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs2
      cases Result.ok_injective eq
      exact ⟨(fun _ _ hc => by cases hc),
        (fun _ _ _ hc => by cases hc; exact hs1Spec.1 _ _ _ rfl)⟩
    | inr p =>
      obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs2
      cases Result.ok_injective eq
      obtain ⟨self1, bud1⟩ := p
      obtain ⟨G1, hp1, n, i, rx, ry, hchx, hchy, hcgR⟩ := hs1Spec.2 self1 bud1 rfl
      exact ⟨(fun _ _ hc => by cases hc; exact ⟨G1, hp1, .inr ⟨n, i, rx, ry, hchx, hchy, hcgR⟩⟩),
        fun _ _ _ hc => by cases hc⟩

private noncomputable def compare_spines (en self1 : nbe.Engine) (x y : nbe.V) (bud1 : U32)
    (hx : nbe.Head) (sx : U32) (hy : nbe.Head) (sy : U32) :
    CongruentRun (Unit ⊕ CongruentOutput) :=
  MBody.bind (MBody.lift (lift (UScalar.cast .Usize sx))) fun ix =>
  MBody.bind (MBody.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Spine)
    self1.s.spines ix)) fun spX =>
  MBody.bind (MBody.lift (lift (UScalar.cast .Usize spX.start))) fun ax =>
  MBody.bind (MBody.lift (lift (UScalar.cast .Usize sy))) fun iy =>
  MBody.bind (MBody.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Spine)
    self1.s.spines iy)) fun spY =>
  MBody.bind (MBody.lift (lift (UScalar.cast .Usize spY.start))) fun ay =>
  MBody.bind (MBody.lift (lift (UScalar.cast .Usize sx))) fun ix2 =>
  MBody.bind (MBody.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Spine)
    self1.s.spines ix2)) fun spX2 =>
  MBody.bind (MBody.lift (lift (UScalar.cast .Usize spX2.len))) fun len =>
  MBody.bind (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step_loop.index
    (⟨0#usize, len⟩, self1, x, y, bud1, hx, sx, hy, sy, hx, sx, hy, sy, ax, ay, len,
      en.env, en.context, self1.packed, self1.extra, self1.decl_meta, self1.env, self1.context)) fun a =>
  MBody.lift (match a with
    | .inl p => let (e, b) := p; ok (.inr (.Ok true, e, b))
    | .inr t => ok (.inr t))

include hLoop in
private theorem compare_spines_spec
    {G Δ en x y chx chy xs ys hx hy sx sy G1 self1 bud1 q2 mid rest s0 en' r budget' wx wy lenx leny}
    {tail : Unit → CongruentRun CongruentOutput}
    (hinv : Inv W G Δ en)
    (hxR : ReadsVal (EngineRd en) x (.neutral chx xs)) (hyR : ReadsVal (EngineRd en) y (.neutral chy ys))
    (haxB : (CVal.neutral chx xs).Below en.d.val) (hayB : (CVal.neutral chy ys).Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    (hslot1 : (EngineRd en).slotVal x = some (.Neutral hx sx))
    (hslot2 : (EngineRd en).slotVal y = some (.Neutral hy sy))
    (hwx : en.view = ok wx) (hwy : en.view = ok wy)
    (hlenx : wx.spine_len sx = ok lenx) (hleny : wy.spine_len sy = ok leny)
    (hlenEq : lenx = leny)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hhead : SameHead W chx chy ∨ ∃ n i rx ry, chx = .proj n i rx ∧ chy = .proj n i ry ∧
      CongruenceEvidence W G1.locals ((G.handles.val x).join (G.handles.val y)) rx ry)
    (legal₂ : AllReplies (LegalReply cl own) q2)
    (hs0 : let body := compare_spines en self1 x y bud1 hx sx hy sy
           body.evalWith cc body.entry q2 = ok (s0, mid))
    (finish : let body : CongruentRun CongruentOutput := Sum.casesOn s0 tail (fun v => MBody.lift (ok v))
              body.evalWith cc body.entry mid = ok ((r, en', budget'), rest)) :
    congruenceResult W G Δ en en' x y (.neutral chx xs) (.neutral chy ys) r := by
  unfold congruenceResult
  let oJoin := (G.handles.val x).join (G.handles.val y)
  obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
  obtain ⟨ix, hix, hs0⟩ := bind_lift_ok hs0
  obtain ⟨spX, hspX, hs0⟩ := bind_lift_ok hs0
  obtain ⟨axU, haxU, hs0⟩ := bind_lift_ok hs0
  obtain ⟨iy, hiy, hs0⟩ := bind_lift_ok hs0
  obtain ⟨spY, hspY, hs0⟩ := bind_lift_ok hs0
  obtain ⟨ayU, hayU, hs0⟩ := bind_lift_ok hs0
  obtain ⟨ix2, hix2, hs0⟩ := bind_lift_ok hs0
  obtain ⟨spX2, hspX2, hs0⟩ := bind_lift_ok hs0
  obtain ⟨lenU, hlenU, hs0⟩ := bind_lift_ok hs0
  obtain ⟨s6, _, hs6, hs0⟩ := bind_call_ok hs0
  obtain ⟨xVs, hxH, hforX, huXVs, hxsBel⟩ := neu_spine_info_cg hinv hslot1 hxR
  obtain ⟨yVs, hyH, hforY, huYVs, hysBel⟩ := neu_spine_info_cg hinv hslot2 hyR
  have hspXGet : self1.s.spines.val[sx.val]? = some spX := by
    have hixV : ix.val = sx.val := by
      simp only [lift] at hix; cases Result.ok_injective hix; exact usize_cast_u32_val_cg sx
    rw [← hixV]; exact vec_index_usize_cg hspX
  have hspYGet : self1.s.spines.val[sy.val]? = some spY := by
    have hiyV : iy.val = sy.val := by
      simp only [lift] at hiy; cases Result.ok_injective hiy; exact usize_cast_u32_val_cg sy
    rw [← hiyV]; exact vec_index_usize_cg hspY
  have hspX2Get : self1.s.spines.val[sx.val]? = some spX2 := by
    have hix2V : ix2.val = sx.val := by
      simp only [lift] at hix2; cases Result.ok_injective hix2; exact usize_cast_u32_val_cg sx
    rw [← hix2V]; exact vec_index_usize_cg hspX2
  have hspXEq : spX2 = spX := Option.some.inj (hspX2Get.symm.trans hspXGet)
  have hxH1 := hxH.mono hp1.ext
  have hyH1 := hyH.mono hp1.ext
  obtain ⟨hxVsLen, hxArgsGet⟩ := spine_handles_get_cg hspXGet hxH1
  obtain ⟨hyVsLen, hyArgsGet⟩ := spine_handles_get_cg hspYGet hyH1
  have haxUVal : axU.val = spX.start.val := by
    simp only [lift] at haxU; cases Result.ok_injective haxU; exact usize_cast_u32_val_cg spX.start
  have hayUVal : ayU.val = spY.start.val := by
    simp only [lift] at hayU; cases Result.ok_injective hayU; exact usize_cast_u32_val_cg spY.start
  have hlenUVal : lenU.val = spX.len.val := by
    simp only [lift] at hlenU; cases Result.ok_injective hlenU
    rw [hspXEq]; exact usize_cast_u32_val_cg spX.len
  have hlenXY : spX.len.val = spY.len.val := by
    have h1 := view_spine_len_spec hwx hxH hlenx
    have h2 := view_spine_len_spec hwy hyH hleny
    rw [← hxVsLen, ← hyVsLen, ← h1, ← h2, hlenEq]
  have hEndX : lenU.val = xs.length := by rw [hlenUVal, ← hxVsLen, hforX.length_eq]
  have hEndY : lenU.val = ys.length := by rw [hlenUVal, hlenXY, ← hyVsLen, hforY.length_eq]
  have hforX1 := hforX.imp (fun _ _ hr => hr.mono hp1.ext)
  have hforY1 := hforY.imp (fun _ _ hr => hr.mono hp1.ext)
  have huXVs1 : ∀ u ∈ xVs, UsableBy oJoin (G1.handles.val u) := fun u hu => by
    obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforX hu
    rw [hp1.ghost.valOrigin hru]; exact (huXVs u hu).trans huX
  have huYVs1 : ∀ u ∈ yVs, UsableBy oJoin (G1.handles.val u) := fun u hu => by
    obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforY hu
    rw [hp1.ghost.valOrigin hru]; exact (huYVs u hu).trans huY
  have hloop := hLoop q2 legal₂ hp1.inv (Nat.zero_le _) hEndX hEndY
    (fun j hj => by rw [haxUVal]; exact hxArgsGet j (hlenUVal ▸ hj))
    (fun j hj => by rw [hayUVal]; exact hyArgsGet j (hlenXY ▸ hlenUVal ▸ hj))
    hforX1 hforY1
    (fun a ha => hp1.sameD.symm ▸ hxsBel _ haxB a ha)
    (fun b hb => hp1.sameD.symm ▸ hysBel _ hayB b hb)
    hoJoinA huXVs1 huYVs1 (atCursor_of hs6)
  cases s6 with
  | inl p1 =>
    rcases p1 with ⟨e2, bud2⟩
    obtain ⟨G2, hp2, hArgsEv⟩ := hloop.1 e2 bud2 rfl
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs0
    cases Result.ok_injective eq
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok finish
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
    refine ⟨G2, hp1.trans hp2, fun _ Δ' hcur hal => ?_⟩
    rcases hhead with hsh | ⟨n, i, rx, ry, rfl, rfl, hcgR⟩
    · exact .inl (.congBodyNeutral hsh (hArgsEv Δ' hcur hal))
    · rcases CongruenceEvidence.mono_locals hp2.ghost.locals hcgR Δ' hcur hal with h1 | h2
      · exact .inl (.congBodyProj (dir := true) (fun _ => h1) (fun h => by cases h) (hArgsEv Δ' hcur hal))
      · exact .inl (.congBodyProj (dir := false) (fun h => by cases h) (fun _ => h2) (hArgsEv Δ' hcur hal))
  | inr t =>
    rcases t with ⟨r', e2, bud2⟩
    obtain ⟨G2, hp2, hfalse⟩ := hloop.2 r' e2 bud2 rfl
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs0
    cases Result.ok_injective eq
    obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok finish
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
    refine ⟨G2, hp1.trans hp2, ?_⟩
    cases r' with
    | Err _ => exact hfalse.2 _ rfl
    | Ok b => intro hb; exact absurd (hfalse.1 b rfl) (by rw [hb]; decide)

include hpre hCongruent hLoop hSameHead in
private theorem congruent_neutralP_branch
    {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {budget budget' : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    (hinv : Inv W G Δ en) (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    {hx sx} (slot : (EngineRd en).slotVal x = some (.Neutral hx sx))
    {q : Cursor pureSignature} (hq : AllReplies (LegalReply cl own) q)
    (run : atCursor (fun arg => (congruentStepMember arg).evalWith cc (congruentStepMember arg).entry)
      q (en, x, y, budget) = ok (r, en', budget')) :
    congruenceResult W G Δ en en' x y ax ay r := by
  unfold congruenceResult
  obtain ⟨rest, run⟩ := of_atCursor run
  dsimp only [congruentStepMember] at run
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step.member.eq_body] at run
  obtain ⟨vwx, hvwx, run⟩ := bind_lift_ok run
  obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
  obtain ⟨vwy, hvwy, run⟩ := bind_lift_ok run
  obtain ⟨v2, hv2, run⟩ := bind_lift_ok run
  have hslot1 : (EngineRd en).slotVal x = some v1 := view_val_slot hvwx hv1
  cases Option.some.inj (hslot1.symm.trans slot)
  have hslot2 : (EngineRd en).slotVal y = some v2 := view_val_slot hvwy hv2
  obtain ⟨s0, qc0, selectRun, finish⟩ := MBody.evalWith_bind_ok run
  cases v2 with
  | Neutral hy sy =>
    obtain ⟨chx, xs, rfl⟩ := hxR.neutral_shape hslot1
    obtain ⟨chy, ys, rfl⟩ := hyR.neutral_shape hslot2
    obtain ⟨wx, hwx, selectRun⟩ := bind_lift_ok selectRun
    obtain ⟨lenx, hlenx, selectRun⟩ := bind_lift_ok selectRun
    obtain ⟨wy, hwy, selectRun⟩ := bind_lift_ok selectRun
    obtain ⟨leny, hleny, selectRun⟩ := bind_lift_ok selectRun
    by_cases hneLen : lenx ≠ leny
    · have hneB : (lenx != leny) = true := by simp [hneLen]
      replace selectRun := (evalWith_dite_pos hneB).symm.trans selectRun
      obtain ⟨out, _⟩ := MBody.evalWith_lift_ok selectRun
      cases Result.ok_injective out
      obtain ⟨out, _⟩ := MBody.evalWith_lift_ok finish
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
      exact ⟨G, EnginePost.refl hinv, fun hc => by cases hc⟩
    · have hlenEq : lenx = leny := Classical.not_not.mp hneLen
      have hneB : ¬ (lenx != leny) = true := by simp [hlenEq]
      replace selectRun := (evalWith_dite_neg hneB).symm.trans selectRun
      obtain ⟨s1, q1, hs1, selectRun⟩ := MBody.evalWith_bind_ok selectRun
      have legal₁ : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨front, rfl⟩ := member_prefix hpre _ _ hs1
        exact allReplies_suffix hq
      obtain ⟨s2, q2, hs2, hs0⟩ := MBody.evalWith_bind_ok selectRun
      have legal₂ : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨front, rfl⟩ := member_prefix hpre _ _ hs2
        exact allReplies_suffix legal₁
      have hs2Spec := neutral_head_spec hCongruent hSameHead hinv hxR hyR haxB hayB hxA hyA
        hslot1 hslot2 hq (budget := budget) hs1 legal₁ hs2
      cases s2 with
      | inr t =>
        rcases t with ⟨r', self1, bud1⟩
        obtain ⟨G1, hp1, hfalse⟩ := hs2Spec.2 r' self1 bud1 rfl
        obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs0
        cases Result.ok_injective eq
        obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok finish
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
        refine ⟨G1, hp1, ?_⟩
        cases r' with
        | Err _ => exact hfalse.2 _ rfl
        | Ok b => intro hb; exact absurd (hfalse.1 b rfl) (by rw [hb]; decide)
      | inl p =>
        rcases p with ⟨self1, bud1⟩
        obtain ⟨G1, hp1, hhead⟩ := hs2Spec.1 self1 bud1 rfl
        by_cases hsxy : sx = sy
        · subst sy
          have hsame : ¬ (sx != sx) = true := by simp
          replace hs0 := (evalWith_dite_neg hsame).symm.trans hs0
          obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs0
          cases Result.ok_injective eq
          obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok finish
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
          have hxsys : xs = ys := by
            cases hxR with | neutral hsv1 _ hsp1 =>
              cases hyR with | neutral hsv2 _ hsp2 =>
                rw [hslot1] at hsv1; cases hsv1
                rw [hslot2] at hsv2; cases hsv2
                exact hsp1.functional hsp2
          subst hxsys
          refine ⟨G1, hp1, fun _ Δ' hcur hal => ?_⟩
          rcases hhead with hsh | ⟨n, i, rx, ry, rfl, rfl, hcgR⟩
          · exact .inl (.congBodyNeutral hsh (Derives.congArgs_refl _))
          · rcases hcgR Δ' hcur hal with h1 | h2
            · exact .inl (.congBodyProj (dir := true) (fun _ => h1) (fun h => by cases h) (Derives.congArgs_refl _))
            · exact .inl (.congBodyProj (dir := false) (fun h => by cases h) (fun _ => h2) (Derives.congArgs_refl _))
        · have hneB : (sx != sy) = true := bne_iff_ne.mpr hsxy
          replace hs0 := (evalWith_dite_pos hneB).symm.trans hs0
          exact compare_spines_spec hLoop (bud1 := bud1) hinv hxR hyR haxB hayB hxA hyA
            hslot1 hslot2 hwx hwy hlenx hleny hlenEq hp1 hhead legal₂ hs0 finish
  | _ =>
    exact congruent_false (budget := budget) hinv selectRun finish

include hpre hCongruent hDomain hUnder in
private theorem congruent_lamP_branch
    {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {budget budget' : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    (hinv : Inv W G Δ en) (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    {d1 env1 b1} (slot : (EngineRd en).slotVal x = some (.Lam d1 env1 b1))
    {q : Cursor pureSignature} (hq : AllReplies (LegalReply cl own) q)
    (run : atCursor (fun arg => (congruentStepMember arg).evalWith cc (congruentStepMember arg).entry)
      q (en, x, y, budget) = ok (r, en', budget')) :
    congruenceResult W G Δ en en' x y ax ay r := by
  unfold congruenceResult
  obtain ⟨rest, run⟩ := of_atCursor run
  dsimp only [congruentStepMember] at run
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step.member.eq_body] at run
  obtain ⟨vwx, hvwx, run⟩ := bind_lift_ok run
  obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
  obtain ⟨vwy, hvwy, run⟩ := bind_lift_ok run
  obtain ⟨v2, hv2, run⟩ := bind_lift_ok run
  have hslot1 : (EngineRd en).slotVal x = some v1 := view_val_slot hvwx hv1
  cases Option.some.inj (hslot1.symm.trans slot)
  have hslot2 : (EngineRd en).slotVal y = some v2 := view_val_slot hvwy hv2
  obtain ⟨s0, qc0, selectRun, finish⟩ := MBody.evalWith_bind_ok run
  let oJoin := (G.handles.val x).join (G.handles.val y)
  obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
  cases v2 with
  | Lam d2 env2 b2 =>
    obtain ⟨eq, hq0⟩ := MBody.evalWith_lift_ok selectRun
    subst qc0
    cases Result.ok_injective eq
    obtain ⟨σ1, rfl⟩ := hxR.lam_shape hslot1
    obtain ⟨σ2, rfl⟩ := hyR.lam_shape hslot2
    obtain ⟨⟨r1, self1⟩, q1, hdom1, h⟩ := bind_call_ok finish
    have legal₁ : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨front, rfl⟩ := hpre _ _ _ _ _ hdom1
      exact allReplies_suffix hq
    obtain ⟨G1, hp1, hdom1Post⟩ := hDomain q hq (r := r1) hinv hxR (.inl ⟨d1, σ1, b1, rfl⟩) haxB hxA (atCursor_of hdom1)
    cases r1 with
    | Err e1 =>
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by assumption)⟩
    | Ok dxV =>
      obtain ⟨dx, hdxR, hdxSc, hdxU, hdxEv⟩ := hdom1Post
      have hyA1 : (G1.handles.val y).Allows Δ := by rw [hp1.ghost.valOrigin hyR]; exact hyA
      obtain ⟨⟨r2, self2⟩, q2, hdom2, h⟩ := bind_call_ok h
      have legal₂ : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨front, rfl⟩ := hpre _ _ _ _ _ hdom2
        exact allReplies_suffix legal₁
      obtain ⟨G2, hp2, hdom2Post⟩ := hDomain q1 legal₁ hp1.inv (hyR.mono hp1.ext) (.inl ⟨d2, σ2, b2, rfl⟩)
        (hp1.sameD.symm ▸ hayB) hyA1 (atCursor_of hdom2)
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err e2 =>
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by assumption)⟩
      | Ok dyV =>
        obtain ⟨dy, hdyR, hdySc, hdyU, hdyEv⟩ := hdom2Post
        have huDx2 : UsableBy oJoin (G2.handles.val dxV) := by
          rw [hp2.ghost.valOrigin hdxR]; exact hdxU.trans huX
        have huDy2 : UsableBy oJoin (G2.handles.val dyV) := by
          have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
          exact (hG1y ▸ hdyU).trans huY
        have hdxB2 : dx.Below self2.d.val := hp12.sameD.symm ▸ hdxSc en.d.val haxB
        have hdyB2 : dy.Below self2.d.val := hp12.sameD.symm ▸ hdySc en.d.val hayB
        obtain ⟨⟨r3, self3, bud1⟩, q3, hcgD, h⟩ := bind_call_ok h
        have legal₃ : AllReplies (LegalReply cl own) q3 := by
          obtain ⟨front, rfl⟩ := hpre _ _ _ _ _ hcgD
          exact allReplies_suffix legal₂
        obtain ⟨G3, hp3, hcgDPost⟩ := hCongruent q2 legal₂ hp2.inv (hdxR.mono hp2.ext) hdyR
          hdxB2 hdyB2 (huDx2 Δ hoJoinA) (huDy2 Δ hoJoinA) (atCursor_of hcgD)
        have hp13 := hp12.trans hp3
        cases r3 with
        | Err e3 =>
          obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp13, (by assumption)⟩
        | Ok bDom =>
          cases bDom with
          | false =>
            replace h := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h
            obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G3, hp13, fun hc => by cases hc⟩
          | true =>
            replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
            obtain ⟨vw3, hvw3, h⟩ := bind_lift_ok h
            obtain ⟨v4, hv4, h⟩ := bind_lift_ok h
            have hv4Eq : v4 = .Lam d1 env1 b1 :=
              Option.some.inj ((view_val_slot hvw3 hv4).symm.trans (hp13.ext.vals x _ hslot1))
            subst v4
            obtain ⟨⟨r4, self4, c4⟩, _, hunder, h⟩ := bind_call_ok h
            obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have huDx3 : UsableBy oJoin (G3.handles.val dxV) := by
              rw [hp3.ghost.valOrigin (hdxR.mono hp2.ext)]; exact huDx2
            have huX3 : UsableBy oJoin (G3.handles.val x) := by
              rw [hp13.ghost.valOrigin hxR]; exact huX
            have huY3 : UsableBy oJoin (G3.handles.val y) := by
              rw [hp13.ghost.valOrigin hyR]; exact huY
            obtain ⟨G4, hp4, hunderPost⟩ := hUnder q3 legal₃ (isLam := true) (budget := bud1) hp3.inv
              (hdxR.mono (hp2.ext.trans hp3.ext)) (hxR.mono hp13.ext) (hyR.mono hp13.ext)
              (fun hc => by cases hc)
              (hp3.sameD.symm ▸ hdxB2) (hp13.sameD.symm ▸ haxB) (hp13.sameD.symm ▸ hayB)
              hoJoinA huDx3 huX3 huY3 (atCursor_of hunder)
            have hp14 := hp13.trans hp4
            refine ⟨G4, hp14, ?_⟩
            cases r4 with
            | Err _ => assumption
            | Ok bBody =>
              intro hbBody
              obtain ⟨bx, by', hbxEv, hbyEv, hcgBody⟩ := hunderPost hbBody
              have hJoinD : ((G2.handles.val dxV).join (G2.handles.val dyV)).Refines oJoin :=
                origin_join_refines_cg huDx2 huDy2
              have hCgD4 := CongruenceEvidence.mono_locals hp4.ghost.locals (hcgDPost rfl)
              have hDomX4 := Evidence.mono_locals (hp2.trans (hp3.trans hp4)).ghost.locals hdxEv
              have hDomY4 := Evidence.mono_locals (hp3.trans hp4).ghost.locals hdyEv
              have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
              have hσ1B : σ1.Below self3.d.val := by
                have := hp13.sameD.symm ▸ haxB; cases this; assumption
              have hσ2B : σ2.Below self3.d.val := by
                have := hp13.sameD.symm ▸ hayB; cases this; assumption
              intro Δ' hcur hal
              have hd1D := hDomX4 Δ' hcur (huX Δ' hal)
              have hd2D := hDomY4 Δ' hcur (hG1y ▸ huY Δ' hal)
              have ha1D := hbxEv Δ' hcur hal
              have ha2D := hbyEv Δ' hcur hal
              obtain ⟨dirD, hd, hd'⟩ := congruence_direction (hCgD4 Δ' hcur (hJoinD Δ' hal))
              obtain ⟨dirB, hb, hb'⟩ := congruence_direction (hcgBody Δ' hcur hal)
              exact .inl (.congBodyLam (dirD := dirD) (dirB := dirB) hd1D hd2D hd hd' hσ1B hσ2B
                (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2) ha1D ha2D hb hb')
  | _ =>
    exact congruent_false (budget := budget) hinv selectRun finish

include hpre hCongruent hDomain hUnder in
private theorem congruent_piP_branch
    {G Δ} {en en' : nbe.Engine} {x y : nbe.V} {budget budget' : U32} {ax ay : CVal}
    {r : core.result.Result Bool nbe.Fail}
    (hinv : Inv W G Δ en) (hxR : ReadsVal (EngineRd en) x ax) (hyR : ReadsVal (EngineRd en) y ay)
    (haxB : ax.Below en.d.val) (hayB : ay.Below en.d.val)
    (hxA : (G.handles.val x).Allows Δ) (hyA : (G.handles.val y).Allows Δ)
    {d1 env1 b1} (slot : (EngineRd en).slotVal x = some (.Pi d1 env1 b1))
    {q : Cursor pureSignature} (hq : AllReplies (LegalReply cl own) q)
    (run : atCursor (fun arg => (congruentStepMember arg).evalWith cc (congruentStepMember arg).entry)
      q (en, x, y, budget) = ok (r, en', budget')) :
    congruenceResult W G Δ en en' x y ax ay r := by
  unfold congruenceResult
  obtain ⟨rest, run⟩ := of_atCursor run
  dsimp only [congruentStepMember] at run
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step.member.eq_body] at run
  obtain ⟨vwx, hvwx, run⟩ := bind_lift_ok run
  obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
  obtain ⟨vwy, hvwy, run⟩ := bind_lift_ok run
  obtain ⟨v2, hv2, run⟩ := bind_lift_ok run
  have hslot1 : (EngineRd en).slotVal x = some v1 := view_val_slot hvwx hv1
  cases Option.some.inj (hslot1.symm.trans slot)
  have hslot2 : (EngineRd en).slotVal y = some v2 := view_val_slot hvwy hv2
  obtain ⟨s0, qc0, selectRun, finish⟩ := MBody.evalWith_bind_ok run
  let oJoin := (G.handles.val x).join (G.handles.val y)
  obtain ⟨hoJoinA, huX, huY⟩ := LocalOrigin.join_allows_refines hxA hyA
  cases v2 with
  | Pi d2 env2 b2 =>
    obtain ⟨eq, hq0⟩ := MBody.evalWith_lift_ok selectRun
    subst qc0
    cases Result.ok_injective eq
    obtain ⟨σ1, rfl⟩ := hxR.pi_shape hslot1
    obtain ⟨σ2, rfl⟩ := hyR.pi_shape hslot2
    obtain ⟨⟨r1, self1⟩, q1, hdom1, h⟩ := bind_call_ok finish
    have legal₁ : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨front, rfl⟩ := hpre _ _ _ _ _ hdom1
      exact allReplies_suffix hq
    obtain ⟨G1, hp1, hdom1Post⟩ := hDomain q hq (r := r1) hinv hxR (.inr trivial) haxB hxA (atCursor_of hdom1)
    cases r1 with
    | Err e1 =>
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by assumption)⟩
    | Ok dxV =>
      obtain ⟨dx, hdxR, hdxSc, hdxU, hdxEv⟩ := hdom1Post
      have hyA1 : (G1.handles.val y).Allows Δ := by rw [hp1.ghost.valOrigin hyR]; exact hyA
      obtain ⟨⟨r2, self2⟩, q2, hdom2, h⟩ := bind_call_ok h
      have legal₂ : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨front, rfl⟩ := hpre _ _ _ _ _ hdom2
        exact allReplies_suffix legal₁
      obtain ⟨G2, hp2, hdom2Post⟩ := hDomain q1 legal₁ hp1.inv (hyR.mono hp1.ext) (.inr trivial)
        (hp1.sameD.symm ▸ hayB) hyA1 (atCursor_of hdom2)
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err e2 =>
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by assumption)⟩
      | Ok dyV =>
        obtain ⟨dy, hdyR, hdySc, hdyU, hdyEv⟩ := hdom2Post
        have huDx2 : UsableBy oJoin (G2.handles.val dxV) := by
          rw [hp2.ghost.valOrigin hdxR]; exact hdxU.trans huX
        have huDy2 : UsableBy oJoin (G2.handles.val dyV) := by
          have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
          exact (hG1y ▸ hdyU).trans huY
        have hdxB2 : dx.Below self2.d.val := hp12.sameD.symm ▸ hdxSc en.d.val haxB
        have hdyB2 : dy.Below self2.d.val := hp12.sameD.symm ▸ hdySc en.d.val hayB
        obtain ⟨⟨r3, self3, bud1⟩, q3, hcgD, h⟩ := bind_call_ok h
        have legal₃ : AllReplies (LegalReply cl own) q3 := by
          obtain ⟨front, rfl⟩ := hpre _ _ _ _ _ hcgD
          exact allReplies_suffix legal₂
        obtain ⟨G3, hp3, hcgDPost⟩ := hCongruent q2 legal₂ hp2.inv (hdxR.mono hp2.ext) hdyR
          hdxB2 hdyB2 (huDx2 Δ hoJoinA) (huDy2 Δ hoJoinA) (atCursor_of hcgD)
        have hp13 := hp12.trans hp3
        cases r3 with
        | Err e3 =>
          obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G3, hp13, (by assumption)⟩
        | Ok bDom =>
          cases bDom with
          | false =>
            replace h := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h
            obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G3, hp13, fun hc => by cases hc⟩
          | true =>
            replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
            obtain ⟨vw3, hvw3, h⟩ := bind_lift_ok h
            obtain ⟨v4, hv4, h⟩ := bind_lift_ok h
            have hv4Eq : v4 = .Pi d1 env1 b1 :=
              Option.some.inj ((view_val_slot hvw3 hv4).symm.trans (hp13.ext.vals x _ hslot1))
            subst v4
            obtain ⟨⟨r4, self4, c4⟩, _, hunder, h⟩ := bind_call_ok h
            obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have huDx3 : UsableBy oJoin (G3.handles.val dxV) := by
              rw [hp3.ghost.valOrigin (hdxR.mono hp2.ext)]; exact huDx2
            have huX3 : UsableBy oJoin (G3.handles.val x) := by
              rw [hp13.ghost.valOrigin hxR]; exact huX
            have huY3 : UsableBy oJoin (G3.handles.val y) := by
              rw [hp13.ghost.valOrigin hyR]; exact huY
            obtain ⟨G4, hp4, hunderPost⟩ := hUnder q3 legal₃ (isLam := false) (budget := bud1) hp3.inv
              (hdxR.mono (hp2.ext.trans hp3.ext)) (hxR.mono hp13.ext) (hyR.mono hp13.ext)
              (fun _ => ⟨trivial, trivial⟩)
              (hp3.sameD.symm ▸ hdxB2) (hp13.sameD.symm ▸ haxB) (hp13.sameD.symm ▸ hayB)
              hoJoinA huDx3 huX3 huY3 (atCursor_of hunder)
            have hp14 := hp13.trans hp4
            refine ⟨G4, hp14, ?_⟩
            cases r4 with
            | Err _ => assumption
            | Ok bBody =>
              intro hbBody
              obtain ⟨bx, by', hbxEv, hbyEv, hcgBody⟩ := hunderPost hbBody
              have hJoinD : ((G2.handles.val dxV).join (G2.handles.val dyV)).Refines oJoin :=
                origin_join_refines_cg huDx2 huDy2
              have hCgD4 := CongruenceEvidence.mono_locals hp4.ghost.locals (hcgDPost rfl)
              have hDomX4 := Evidence.mono_locals (hp2.trans (hp3.trans hp4)).ghost.locals hdxEv
              have hDomY4 := Evidence.mono_locals (hp3.trans hp4).ghost.locals hdyEv
              have hG1y : G1.handles.val y = G.handles.val y := hp1.ghost.valOrigin hyR
              have hσ1B : σ1.Below self3.d.val := by
                have := hp13.sameD.symm ▸ haxB; cases this; assumption
              have hσ2B : σ2.Below self3.d.val := by
                have := hp13.sameD.symm ▸ hayB; cases this; assumption
              intro Δ' hcur hal
              have hd1D := hDomX4 Δ' hcur (huX Δ' hal)
              have hd2D := hDomY4 Δ' hcur (hG1y ▸ huY Δ' hal)
              have ha1D := hbxEv Δ' hcur hal
              have ha2D := hbyEv Δ' hcur hal
              obtain ⟨dirD, hd, hd'⟩ := congruence_direction (hCgD4 Δ' hcur (hJoinD Δ' hal))
              obtain ⟨dirB, hb, hb'⟩ := congruence_direction (hcgBody Δ' hcur hal)
              exact .inl (.congBodyPi (.congPi (dirD := dirD) (dirB := dirB) hd1D hd2D hd hd' hσ1B hσ2B
                (hp3.sameD.symm ▸ hdxB2) (hp3.sameD.symm ▸ hdyB2) ha1D ha2D hb hb'))
  | _ =>
    exact congruent_false (budget := budget) hinv selectRun finish

end

/-- Replay the congruence step with group contracts and poll-free transfers. -/
theorem congruent_step_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hCongruent : ∀ q, AllReplies (LegalReply cl own) q →
      CongruentSpec W (fun en x y budget =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent.index) q (en, x, y, budget)))
    (hDomain : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hUnder : ∀ q, AllReplies (LegalReply cl own) q →
      UnderCongruentStepSpec W (fun en dom args =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.under01Boolcongruent_stepclosure.index) q
          (en, dom, args.1, args.2.1, args.2.2.1, args.2.2.2)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      CongruentStepLoopSpec W
        (fun iter en x y budget hx sx hy sy hx1 sx1 hy1 sy1 ax ay len ev ctx pack extra declMeta ev1 ctx1 =>
          atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step_loop.index) q
            (iter, en, x, y, budget, hx, sx, hy, sy, hx1, sx1, hy1, sy1, ax, ay, len,
              ev, ctx, pack, extra, declMeta, ev1, ctx1)))
    (hSameHead : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {x y : nbe.V} {out} {q rest : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en x y).entry q = ok (out, rest) →
      AllReplies (LegalReply cl own) q → nbe.Engine.same_head en x y = ok out)
    (hLevelEq : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {a b : U32} {out} {q rest : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).eval
        (Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq en a b).entry q = ok (out, rest) →
      AllReplies (LegalReply cl own) q → nbe.Engine.level_eq en a b = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      CongruentBodySpec W (fun en x y budget =>
        atCursor (fun arg => (congruentStepMember arg).evalWith cc (congruentStepMember arg).entry)
          q (en, x, y, budget)) := by
  intro q hq G Δ en en' x y budget budget' ax ay r hinv hxR hyR haxB hayB hxA hyA run
  have original := run
  obtain ⟨rest, run⟩ := of_atCursor run
  dsimp only [congruentStepMember] at run
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step.member.eq_body] at run
  obtain ⟨vwx, hvwx, run⟩ := bind_lift_ok run
  obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
  obtain ⟨vwy, hvwy, run⟩ := bind_lift_ok run
  obtain ⟨v2, hv2, run⟩ := bind_lift_ok run
  have hslot1 : (EngineRd en).slotVal x = some v1 := view_val_slot hvwx hv1
  have hslot2 : (EngineRd en).slotVal y = some v2 := view_val_slot hvwy hv2
  obtain ⟨s0, qc0, selectRun, finish⟩ := MBody.evalWith_bind_ok run
  cases v1 with
  | Neutral hx sx =>
    exact congruent_neutralP_branch hpre hCongruent hLoop hSameHead hinv hxR hyR haxB hayB hxA hyA hslot1 hq original
  | Lam d1 env1 b1 =>
    exact congruent_lamP_branch hpre hCongruent hDomain hUnder hinv hxR hyR haxB hayB hxA hyA hslot1 hq original
  | Pi d1 env1 b1 =>
    exact congruent_piP_branch hpre hCongruent hDomain hUnder hinv hxR hyR haxB hayB hxA hyA hslot1 hq original
  | «Sort» la =>
    cases v2 with
    | «Sort» lb =>
      obtain ⟨u, rfl, hu⟩ := hxR.sort_shape hslot1
      obtain ⟨v, rfl, hv⟩ := hyR.sort_shape hslot2
      obtain ⟨⟨b1, self1⟩, _, levelRun, hs0⟩ := bind_body_ok selectRun
      have hleq := hLevelEq hinv levelRun hq
      obtain ⟨hs0, _⟩ := MBody.evalWith_lift_ok hs0
      cases Result.ok_injective hs0
      obtain ⟨out, _⟩ := MBody.evalWith_lift_ok finish
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
      obtain ⟨hp1, htrue, _⟩ := Inv.of_level_eq hinv hu hv hleq
      refine ⟨G, hp1, fun hb => ?_⟩
      rw [htrue hb]
      exact fun _ _ _ => .inl .congBodyRefl
    | _ =>
      exact congruent_false (budget := budget) hinv selectRun finish
  | Nat na =>
    cases v2 with
    | Nat nb =>
      obtain ⟨ka, rfl, hna⟩ := hxR.nat_shape hslot1
      obtain ⟨kb, rfl, hnb⟩ := hyR.nat_shape hslot2
      obtain ⟨hs0, _⟩ := MBody.evalWith_lift_ok selectRun
      obtain ⟨ia, hia, hs0⟩ := bind_eq_ok hs0
      obtain ⟨a1, ha1, hs0⟩ := bind_eq_ok hs0
      obtain ⟨ib, hib, hs0⟩ := bind_eq_ok hs0
      obtain ⟨a2, ha2, hs0⟩ := bind_eq_ok hs0
      obtain ⟨b1, hb1, hs0⟩ := bind_eq_ok hs0
      cases Result.ok_injective hs0
      obtain ⟨out, _⟩ := MBody.evalWith_lift_ok finish
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
      refine ⟨G, EnginePost.refl hinv, fun hb => ?_⟩
      subst hb
      have hiaV : ia.val = na.val := by
        simp only [lift] at hia; cases Result.ok_injective hia; exact usize_cast_u32_val_cg na
      have hibV : ib.val = nb.val := by
        simp only [lift] at hib; cases Result.ok_injective hib; exact usize_cast_u32_val_cg nb
      have haGet := vec_index_usize_cg ha1; rw [hiaV] at haGet
      have hbGet := vec_index_usize_cg ha2; rw [hibV] at hbGet
      obtain ⟨na0, hna0, hkaEq⟩ := hna
      obtain ⟨nb0, hnb0, hkbEq⟩ := hnb
      rw [haGet] at hna0; cases hna0
      rw [hbGet] at hnb0; cases hnb0
      unfold alloc.sync.Arc.eq num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint
        num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq at hb1
      have hEqBig : a1.val = a2.val := of_decide_eq_true (Result.ok_injective hb1)
      rw [← hkaEq, ← hkbEq, hEqBig]
      exact fun _ _ _ => .inl .congBodyRefl
    | _ =>
      exact congruent_false (budget := budget) hinv selectRun finish
  | _ =>
    exact congruent_false (budget := budget) hinv selectRun finish

/-! ### Twin replay of `under01Boolcongruent_stepclosure`, `congruent_step.closure`, and `congruent_step_loop` -/

private noncomputable abbrev underCongruentStepMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.under01Boolcongruent_stepclosure.member

/-- `under01Boolcongruent_stepclosure_step` over the twin's pure member. -/
theorem under01Boolcongruent_stepclosure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hClosure : ∀ q, AllReplies (LegalReply cl own) q →
      CongruentStepClosureSpec W (fun args en =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.index)
          q (args, en))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      UnderCongruentStepSpec W (fun en dom args =>
        atCursor (fun x => (underCongruentStepMember x).evalWith cc (underCongruentStepMember x).entry)
          q (en, dom, args.1, args.2.1, args.2.2.1, args.2.2.2)) := by
  intro q hleg
  unfold UnderCongruentStepSpec
  intro G Δ en en' dom x y isLam budget c' D ax ay o r
    hinv hDR hxR hyR hpi hDB haxB hayB hoA huD huX huY h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [underCongruentStepMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.under01Boolcongruent_stepclosure.member.eq_body] at h
  have hdomV : ValAt G Δ (EngineRd en) en.d dom := ⟨D, hDR, hDB, huD Δ hoA⟩
  obtain ⟨⟨xv, self1⟩, hfresh, h⟩ := bind_lift_ok h
  obtain ⟨G1, hp1, hxvR, hG1xv⟩ := Inv.of_fresh hinv hDR hfresh
  obtain ⟨d1, hd1, h⟩ := bind_lift_ok h
  have hd1Val : d1.val = en.d.val + 1 := by
    rw [← Result.ok_injective hd1]
    change (self1.d.wrapping_add 1#u32).val = _
    rw [hp1.sameD]
    exact Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits hfresh)
  have hinv1d : Inv W G1 Δ { self1 with d := d1 } := Inv.withD hp1.inv d1
  have huX1 : UsableBy o (G1.handles.val x) := by rw [hp1.ghost.valOrigin hxR]; exact huX
  have huY1 : UsableBy o (G1.handles.val y) := by rw [hp1.ghost.valOrigin hyR]; exact huY
  have huXv1 : UsableBy o (G1.handles.val xv) := by rw [hG1xv]; exact huD
  have haxB1 : ax.Below d1.val := hd1Val ▸ CVal.Below.mono (Nat.le_succ _) haxB
  have hayB1 : ay.Below d1.val := hd1Val ▸ CVal.Below.mono (Nat.le_succ _) hayB
  have hxvB1 : (CVal.rigidVar en.d.val D).Below d1.val := by
    rw [hd1Val]; exact rigidVar_below_succ_cg hDB
  obtain ⟨⟨r1, self2, c1⟩, q1, hcall, h⟩ := bind_call_ok h
  obtain ⟨G2, hp2, hcallPost⟩ := hClosure q hleg hinv1d
    (hxR.mono hp1.ext) (hyR.mono hp1.ext) (hp1.sameD ▸ hxvR) hpi
    haxB1 hayB1 hxvB1 hoA huX1 huY1 huXv1 (atCursor_of hcall)
  obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
  obtain ⟨d2, hd2, h⟩ := bind_eq_ok h
  have hd2Eq : d2 = en.d := by
    have hge : (1#u32 : U32).val ≤ self2.d.val := by
      change 1 ≤ self2.d.val
      rw [hp2.sameD, hd1Val]
      omega
    rw [← Result.ok_injective hd2]
    apply UScalar.eq_of_val_eq
    change (self2.d.wrapping_sub 1#u32).val = en.d.val
    have hsub := Leap.Refinement.Models.uscalar_wrapping_sub_val self2.d 1#u32 hge
    calc
      _ = self2.d.val - 1 := hsub
      _ = en.d.val := by rw [hp2.sameD, hd1Val]; omega
  have hp2d : EnginePost W G1 Δ self1 { self2 with d := d2 } G2 :=
    { inv := Inv.withD hp2.inv d2
      ext := hp2.ext
      ghost := hp2.ghost
      sameEnv := hp2.sameEnv
      sameT := hp2.sameT
      samePacked := hp2.samePacked
      sameExtra := hp2.sameExtra
      sameDeclMeta := hp2.sameDeclMeta
      sameKnown := hp2.sameKnown
      sameLocalsVec := hp2.sameLocalsVec
      sameContext := hp2.sameContext
      sameGeneration := hp2.sameGeneration
      sameParams := hp2.sameParams
      sameScope := hp2.sameScope
      sameUnsafe := hp2.sameUnsafe
      sameSynContext := hp2.sameSynContext
      sameD := hd2Eq.trans hp1.sameD.symm
      sameNative := hp2.sameNative
      sameVerdictKnown := hp2.sameVerdictKnown }
  have hp12 := hp1.trans hp2d
  obtain ⟨bErr, hbErr, h⟩ := bind_eq_ok h
  cases r1 with
  | Ok b =>
    unfold core.result.Result.is_err at hbErr
    cases Result.ok_injective hbErr
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G2, hp12, hcallPost⟩
  | Err failure =>
    unfold core.result.Result.is_err at hbErr
    cases Result.ok_injective hbErr
    simp only [↓reduceIte] at h
    obtain ⟨⟨f1, en3⟩, hbf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G2, hp12.trans (EnginePost.of_binder_failure hp12.inv hbf),
      binder_failure_failureOK (en := { self2 with d := d2 }) hcallPost (ValAt.post hp12 hdomV) hbf⟩

private noncomputable abbrev congruentStepClosureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member

/-- `congruent_step_closure_step` over the twin's pure member. -/
theorem congruent_step_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hApply : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpec W (fun en f arg =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (en, f, arg)))
    (hCongruentBody : ∀ q, AllReplies (LegalReply cl own) q →
      CongruentBodySpec W (fun en x y budget =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_body.index) q (en, x, y, budget)))
    (hInstantiate : ∀ q, AllReplies (LegalReply cl own) q →
      InstantiateSpec W (fun en f arg =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.instantiate.index) q (en, f, arg)))
    (hCongruent : ∀ q, AllReplies (LegalReply cl own) q →
      CongruentSpec W (fun en x y budget =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent.index) q (en, x, y, budget))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      CongruentStepClosureSpec W (fun args en =>
        atCursor (fun x => (congruentStepClosureMember x).evalWith cc (congruentStepClosureMember x).entry)
          q (args, en)) := by
  intro q hleg
  unfold CongruentStepClosureSpec
  intro G Δ isLam x y xv budget en en' c' ax ay vx o r
    hinv hxR hyR hxvR hpi haxB hayB hvxB hoA huX huY huXv h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [congruentStepClosureMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFail.call_once.member.eq_body] at h
  cases isLam with
  | true =>
    obtain ⟨s0, q0, hs0, h⟩ := MBody.evalWith_bind_ok h
    rw [evalWith_dite_pos (p := (true = true)) rfl] at hs0
    obtain ⟨⟨r1, en1⟩, q1, happ1, hs0⟩ := bind_call_ok hs0
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happ1; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, happ1Post⟩ := hApply q hleg hinv hxR hxvR haxB hvxB (huX Δ hoA) (huXv Δ hoA) (atCursor_of happ1)
    cases r1 with
    | Err e1 =>
      obtain ⟨hs0, _⟩ := MBody.evalWith_lift_ok hs0
      cases Result.ok_injective hs0
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by assumption)⟩
    | Ok bxV =>
      obtain ⟨bx, hbxR, hbxSc, hbxU, hbxEv⟩ := happ1Post
      have huY1 : UsableBy o (G1.handles.val y) := by rw [hp1.ghost.valOrigin hyR]; exact huY
      have huXv1 : UsableBy o (G1.handles.val xv) := by rw [hp1.ghost.valOrigin hxvR]; exact huXv
      obtain ⟨⟨r2, en2⟩, q2, happ2, hs0⟩ := bind_call_ok hs0
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happ2; exact allReplies_suffix hq1
      obtain ⟨G2, hp2, happ2Post⟩ := hApply q1 hq1 hp1.inv (hyR.mono hp1.ext) (hxvR.mono hp1.ext)
        (hp1.sameD.symm ▸ hayB) (hp1.sameD.symm ▸ hvxB) (huY1 Δ hoA) (huXv1 Δ hoA) (atCursor_of happ2)
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err e2 =>
        obtain ⟨hs0, _⟩ := MBody.evalWith_lift_ok hs0
        cases Result.ok_injective hs0
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by assumption)⟩
      | Ok byV =>
        obtain ⟨hs0', hq0Eq⟩ := MBody.evalWith_lift_ok hs0
        subst hq0Eq
        cases Result.ok_injective hs0'
        rw [evalWith_dite_pos (p := (true = true)) rfl] at h
        obtain ⟨by', hbyR, hbySc, hbyU, hbyEv⟩ := happ2Post
        have hjoin1 : ((G.handles.val x).join (G.handles.val xv)).Refines o :=
          origin_join_refines_cg huX huXv
        have hjoin2 : ((G1.handles.val y).join (G1.handles.val xv)).Refines o :=
          origin_join_refines_cg huY1 huXv1
        have huBx2 : UsableBy o (G2.handles.val bxV) := by
          rw [hp2.ghost.valOrigin hbxR]; exact hbxU.trans hjoin1
        have huBy2 : UsableBy o (G2.handles.val byV) := hbyU.trans hjoin2
        have hbxB2 : bx.Below en2.d.val := hp12.sameD.symm ▸ hbxSc en.d.val ⟨haxB, hvxB⟩
        have hbyB2 : by'.Below en2.d.val := hp2.sameD.symm ▸ hbySc en1.d.val
          ⟨hp1.sameD.symm ▸ hayB, hp1.sameD.symm ▸ hvxB⟩
        obtain ⟨⟨r3, en3, bud3⟩, q3, hcb, h⟩ := bind_call_ok h
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G3, hp3, hcbPost⟩ := hCongruentBody q0 hq2 hp2.inv (hbxR.mono hp2.ext) hbyR
          hbxB2 hbyB2 (huBx2 Δ hoA) (huBy2 Δ hoA) (atCursor_of hcb)
        have hp13 := hp12.trans hp3
        refine ⟨G3, hp13, ?_⟩
        cases r3 with
        | Err _ => assumption
        | Ok bRes =>
          intro hbRes
          have hjoinB : ((G2.handles.val bxV).join (G2.handles.val byV)).Refines o :=
            origin_join_refines_cg huBx2 huBy2
          refine ⟨bx, by', ?_, ?_, fun Δ' hcur hal => hcbPost hbRes Δ' hcur (hjoinB Δ' hal)⟩
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals (hp2.trans hp3).ghost.locals hbxEv) Δ' hcur (hjoin1 Δ' hal)
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals hp3.ghost.locals hbyEv) Δ' hcur (hjoin2 Δ' hal)
  | false =>
    obtain ⟨hpiX, hpiY⟩ := hpi rfl
    obtain ⟨s0, q0, hs0, h⟩ := MBody.evalWith_bind_ok h
    rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs0
    obtain ⟨⟨r1, en1⟩, q1, hinst1, hs0⟩ := bind_call_ok hs0
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinst1; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hinst1Post⟩ := hInstantiate q hleg hinv hxR hpiX hxvR haxB hvxB
      (huX Δ hoA) (huXv Δ hoA) (atCursor_of hinst1)
    cases r1 with
    | Err e1 =>
      obtain ⟨hs0, _⟩ := MBody.evalWith_lift_ok hs0
      cases Result.ok_injective hs0
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by assumption)⟩
    | Ok bxV =>
      obtain ⟨bx, hbxR, hbxSc, hbxU, hbxEv⟩ := hinst1Post
      have huY1 : UsableBy o (G1.handles.val y) := by rw [hp1.ghost.valOrigin hyR]; exact huY
      have huXv1 : UsableBy o (G1.handles.val xv) := by rw [hp1.ghost.valOrigin hxvR]; exact huXv
      obtain ⟨⟨r2, en2⟩, q2, hinst2, hs0⟩ := bind_call_ok hs0
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hinst2; exact allReplies_suffix hq1
      obtain ⟨G2, hp2, hinst2Post⟩ := hInstantiate q1 hq1 hp1.inv (hyR.mono hp1.ext) hpiY (hxvR.mono hp1.ext)
        (hp1.sameD.symm ▸ hayB) (hp1.sameD.symm ▸ hvxB) (huY1 Δ hoA) (huXv1 Δ hoA) (atCursor_of hinst2)
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err e2 =>
        obtain ⟨hs0, _⟩ := MBody.evalWith_lift_ok hs0
        cases Result.ok_injective hs0
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, (by assumption)⟩
      | Ok byV =>
        obtain ⟨hs0', hq0Eq⟩ := MBody.evalWith_lift_ok hs0
        subst hq0Eq
        cases Result.ok_injective hs0'
        rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h
        obtain ⟨by', hbyR, hbySc, hbyU, hbyEv⟩ := hinst2Post
        have hjoin1 : ((G.handles.val x).join (G.handles.val xv)).Refines o :=
          origin_join_refines_cg huX huXv
        have hjoin2 : ((G1.handles.val y).join (G1.handles.val xv)).Refines o :=
          origin_join_refines_cg huY1 huXv1
        have huBx2 : UsableBy o (G2.handles.val bxV) := by
          rw [hp2.ghost.valOrigin hbxR]; exact hbxU.trans hjoin1
        have huBy2 : UsableBy o (G2.handles.val byV) := hbyU.trans hjoin2
        have hbxB2 : bx.Below en2.d.val := hp12.sameD.symm ▸ hbxSc en.d.val ⟨haxB, hvxB⟩
        have hbyB2 : by'.Below en2.d.val := hp2.sameD.symm ▸ hbySc en1.d.val
          ⟨hp1.sameD.symm ▸ hayB, hp1.sameD.symm ▸ hvxB⟩
        obtain ⟨⟨r3, en3, bud3⟩, q3, hcg, h⟩ := bind_call_ok h
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G3, hp3, hcgPost⟩ := hCongruent q0 hq2 hp2.inv (hbxR.mono hp2.ext) hbyR
          hbxB2 hbyB2 (huBx2 Δ hoA) (huBy2 Δ hoA) (atCursor_of hcg)
        have hp13 := hp12.trans hp3
        refine ⟨G3, hp13, ?_⟩
        cases r3 with
        | Err _ => assumption
        | Ok bRes =>
          intro hbRes
          have hjoinB : ((G2.handles.val bxV).join (G2.handles.val byV)).Refines o :=
            origin_join_refines_cg huBx2 huBy2
          refine ⟨bx, by', ?_, ?_, fun Δ' hcur hal => hcgPost hbRes Δ' hcur (hjoinB Δ' hal)⟩
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals (hp2.trans hp3).ghost.locals hbxEv) Δ' hcur (hjoin1 Δ' hal)
          · exact fun Δ' hcur hal =>
              (Evidence.mono_locals hp3.ghost.locals hbyEv) Δ' hcur (hjoin2 Δ' hal)

private noncomputable abbrev congruentStepLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step_loop.member

/-- `congruent_step_loop_step` over the twin's pure member. -/
theorem congruent_step_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hCongruent : ∀ q, AllReplies (LegalReply cl own) q →
      CongruentSpec W (fun en x y budget =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent.index) q (en, x, y, budget)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      CongruentStepLoopSpec W
        (fun iter en x y budget hx sx hy sy hx1 sx1 hy1 sy1 ax ay len ev ctx pack extra declMeta ev1 ctx1 =>
          atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step_loop.index) q
            (iter, en, x, y, budget, hx, sx, hy, sy, hx1, sx1, hy1, sy1, ax, ay, len,
              ev, ctx, pack, extra, declMeta, ev1, ctx1))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      CongruentStepLoopSpec W
        (fun iter en x y budget hx sx hy sy hx1 sx1 hy1 sy1 ax ay len ev ctx pack extra declMeta ev1 ctx1 =>
          atCursor (fun arg => (congruentStepLoopMember arg).evalWith cc (congruentStepLoopMember arg).entry) q
            (iter, en, x, y, budget, hx, sx, hy, sy, hx1, sx1, hy1, sy1, ax, ay, len,
              ev, ctx, pack, extra, declMeta, ev1, ctx1)) := by
  intro q hleg
  unfold CongruentStepLoopSpec
  intro G Δ iter en x y budget hx sx hy sy hx1 sx1 hy1 sy1 ax ay len e c s s1 sdm e1 c1
    xVs yVs xs ys o out hinv hle hEndX hEndY hXArgs hYArgs hforX hforY hxB hyB hoA hxU hyU h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [congruentStepLoopMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_step_loop.member.eq_body] at h
  dsimp only at h
  obtain ⟨⟨opt, iter1⟩, hnext, h⟩ := bind_lift_ok h
  rcases range_next_usize_cg hnext with ⟨rfl, hge⟩ | ⟨rfl, hlt, hiter1S, hiter1E⟩
  · obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    cases Result.ok_injective h
    have hEqX : iter.start.val = xs.length := by omega
    have hEqY : iter.start.val = ys.length := by omega
    refine ⟨fun en' b' hc => ?_, fun _ _ _ hc => by cases hc⟩
    cases hc
    exact ⟨G, EnginePost.refl hinv, fun Δ' _ _ => by
      rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
      exact .congArgsNil⟩
  · obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
    obtain ⟨aV, haIdx, h⟩ := bind_lift_ok h
    obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
    obtain ⟨bV, hbIdx, h⟩ := bind_lift_ok h
    have hltXVs : iter.start.val < xVs.length := by rw [hforX.length_eq]; omega
    have hltYVs : iter.start.val < yVs.length := by rw [hforY.length_eq]; omega
    have hi1Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi1
      (by rw [hXArgs iter.start.val hlt, List.getElem?_eq_getElem hltXVs])
    have hi2Val := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
      (by rw [hYArgs iter.start.val hlt, List.getElem?_eq_getElem hltYVs])
    have hltXs : iter.start.val < xs.length := by omega
    have hltYs : iter.start.val < ys.length := by omega
    have haGet := vec_index_usize_cg haIdx
    rw [hi1Val, hXArgs iter.start.val hlt, List.getElem?_eq_getElem hltXVs, Option.some.injEq] at haGet
    have hbGet := vec_index_usize_cg hbIdx
    rw [hi2Val, hYArgs iter.start.val hlt, List.getElem?_eq_getElem hltYVs, Option.some.injEq] at hbGet
    have haR : ReadsVal (EngineRd en) aV (xs[iter.start.val]'hltXs) := by
      rw [← haGet]; exact forall₂_get_cg hforX hltXVs
    have hbR : ReadsVal (EngineRd en) bV (ys[iter.start.val]'hltYs) := by
      rw [← hbGet]; exact forall₂_get_cg hforY hltYVs
    have haMem : aV ∈ xVs := by rw [← haGet]; exact List.getElem_mem hltXVs
    have hbMem : bV ∈ yVs := by rw [← hbGet]; exact List.getElem_mem hltYVs
    obtain ⟨⟨r1, self1, bud1⟩, q1, hcg, h⟩ := bind_call_ok h
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcg; exact allReplies_suffix hleg
    obtain ⟨G1, hp1, hcgPost⟩ := hCongruent q hleg hinv haR hbR
      (hxB _ (List.getElem_mem hltXs)) (hyB _ (List.getElem_mem hltYs))
      (hxU aV haMem Δ hoA) (hyU bV hbMem Δ hoA) (atCursor_of hcg)
    obtain ⟨s2, hs2, h⟩ := bind_lift_ok h
    cases r1 with
    | Err err =>
      cases Result.ok_injective hs2
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      cases Result.ok_injective h
      exact ⟨(fun _ _ hc => by cases hc),
        (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h), fun _ hf => (by cases hf; assumption)⟩)⟩
    | Ok eqB =>
      cases eqB with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        cases Result.ok_injective h
        exact ⟨(fun _ _ hc => by cases hc),
          (fun _ _ _ hc => by cases hc; exact ⟨G1, hp1, fun _ h => (by cases h; rfl), fun _ hf => (by cases hf)⟩)⟩
      | true =>
        simp only [↓reduceIte] at hs2
        cases Result.ok_injective hs2
        have hXArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[ax.val + j]? = xVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < xVs.length := by rw [hforX.length_eq]; omega
          have hg0 := hXArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hYArgs1 : ∀ j < iter1.«end».val, self1.s.spine_args.val[ay.val + j]? = yVs[j]? := by
          intro j hj
          have hj' : j < iter.«end».val := hiter1E ▸ hj
          have hltJ : j < yVs.length := by rw [hforY.length_eq]; omega
          have hg0 := hYArgs j hj'
          rw [List.getElem?_eq_getElem hltJ] at hg0 ⊢
          exact hp1.ext.spine_args _ _ hg0
        have hxU1 : ∀ u ∈ xVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforX hu
          rw [hp1.ghost.valOrigin hru]; exact hxU u hu
        have hyU1 : ∀ u ∈ yVs, UsableBy o (G1.handles.val u) := fun u hu => by
          obtain ⟨_, hru⟩ := forall₂_mem_reads_cg hforY hu
          rw [hp1.ghost.valOrigin hru]; exact hyU u hu
        have hrec := hLoop q1 hq1 hp1.inv (by rw [hiter1S, hiter1E]; omega)
          (hiter1E ▸ hEndX) (hiter1E ▸ hEndY) hXArgs1 hYArgs1
          (hforX.imp (fun _ _ hr => hr.mono hp1.ext))
          (hforY.imp (fun _ _ hr => hr.mono hp1.ext))
          (fun a ha => hp1.sameD.symm ▸ hxB a ha) (fun b hb => hp1.sameD.symm ▸ hyB b hb)
          hoA hxU1 hyU1 (atCursor_of (MBody.evalWith_call_ok h))
        refine ⟨fun en' b' hc => ?_, fun r' en' b' hc => ?_⟩
        · obtain ⟨G2, hp2, hEvRest⟩ := hrec.1 en' b' hc
          have hp12 := hp1.trans hp2
          rw [hiter1S] at hEvRest
          rw [drop_cons_cg hltXs, drop_cons_cg hltYs]
          have hJoinRef : ((G.handles.val aV).join (G.handles.val bV)).Refines o :=
            origin_join_refines_cg (hxU aV haMem) (hyU bV hbMem)
          have hCg := CongruenceEvidence.mono_locals hp2.ghost.locals (hcgPost rfl)
          refine ⟨G2, hp12, fun Δ' hcur hal => ?_⟩
          rcases hCg Δ' hcur (hJoinRef Δ' hal) with h1 | h2
          · exact .congArgsCons (dir := true) (fun _ => h1) (fun h => by cases h) (hEvRest Δ' hcur hal)
          · exact .congArgsCons (dir := false) (fun h => by cases h) (fun _ => h2) (hEvRest Δ' hcur hal)
        · obtain ⟨G2, hp2, hfalse⟩ := hrec.2 r' en' b' hc
          exact ⟨G2, hp1.trans hp2, hfalse⟩

end Layered.Nbe.Physical
